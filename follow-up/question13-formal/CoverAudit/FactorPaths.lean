import CoverAudit.CentralizerTransport
import CoverAudit.PrimeTrials

/-! Deterministic quotient labels propagate along actual atom paths. In
an irreducible cycle-consistent parent a connected expansion with a
nonconstant such label must have globally subdirect solutions. -/
namespace Question13.Geometry
open Coh Descent Paths Relational TreeReduction AbsorbingTrace
open scoped BigOperators
noncomputable section
variable {X Y : Type} {D : X → Type} {s p : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def DeterministicLabels {K : X → Type} (P : Instance X D) (label : (x : X) → D x → K x) : Prop :=
  ∀ (c : P.C) (i j : P.scope c), ∃ f : K i.1 → K j.1,
    ∀ t ∈ P.rel c, f (label i.1 (t i)) = label j.1 (t j)

theorem labelsOnPattern {K : X → Type} {label : (x : X) → D x → K x}
    (det : DeterministicLabels P label) {x y : X} (q : Pattern P x y) :
    ∃ f : K x → K y, ∀ a b, Paths.Realizes q a b → f (label x a) = label y b := by
  induction q with
  | nil => exact ⟨id,fun _ _ e => e ▸ rfl⟩
  | @snoc y z pre c hy hz ih =>
    obtain ⟨f,reads⟩ := ih
    obtain ⟨g,edge⟩ := det c ⟨y,hy⟩ ⟨z,hz⟩
    refine ⟨g ∘ f,?_⟩
    rintro a b ⟨t,ht,h,rfl⟩
    exact (congrArg g (reads a _ h)).trans (edge t ht)

theorem subdirectOfLabelPaths [Finite X] [DecidableEq X] [DecidableEq Y]
    {parent : Y → X} {J : Instance Y (D ∘ parent)} (exp : ExpandedAtoms P parent J)
    (inh : ∀ x, Nonempty (D x)) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (connected : ∀ x y, Path J x y) {K : Y → Type} {label : (y : Y) → D (parent y) → K y}
    (det : DeterministicLabels J label) (nonconstant : ∃ y a b, label y a ≠ label y b) : SolutionSubdirect J := by
  classical
  intro y v
  by_contra miss
  obtain ⟨x,a,b,unequal⟩ := nonconstant
  obtain ⟨q,off⟩ := exp.linkedOfMissing inh cc irr connected y v
    (fun t ht e => miss ⟨t,ht,e⟩) x a b
  obtain ⟨f,reads⟩ := labelsOnPattern det q
  exact unequal ((reads a a (exp.cycles inh cc _ a q)).symm.trans (reads a b off))

theorem centralizerLabelsOnAtoms {θ : (x : X) → Congruence (w x)}
    (mono : ∀ x, Monolith (θ x)) (closed : Preserves P w) (sd : SubdirectAtoms P)
    (ess : ∀ c, EssentialTuple (P.rel c))
    (m : (c : P.C) → MalcevOnRelation (P.rel c))
    (stable : ∀ (c : P.C) (i : P.scope c), RespectsTernary ((m c).op i) (θ i.1).toSetoid)
    (zero : ∀ (c : P.C) (i : P.scope c) a b, Fork (P.rel c) i a b → a = b) :
    DeterministicLabels P (fun x => (termCentralizer (θ x)).label) := by
  intro c i j
  by_cases same : i = j
  · subst j; exact ⟨id,fun _ _ => rfl⟩
  · obtain ⟨e,row,_⟩ := centralizerQuotientIso (w := fun i : P.scope c => w i.1)
      (m c) (closed c) (ess c) i j same (sd c) (θ i.1) (θ j.1) (mono i.1) (mono j.1)
      (stable c i) (stable c j) (zero c i) (zero c j)
    exact ⟨e,row⟩

theorem nonconstantCentralizer [Finite X] [∀ x, Finite (D x)] (θ : (x : X) → Congruence (w x))
    (nc : ∃ z, ¬ CentralMod (w z) (θ z).toSetoid ⊥) :
    ∃ z a b, (termCentralizer (θ z)).label a ≠ (termCentralizer (θ z)).label b := by
  classical
  obtain ⟨z,h⟩ := nc
  refine ⟨z,?_⟩
  by_contra! all
  apply (termCentralizer_proper (θ z) h).ne
  exact top_unique (fun a b _ => Quotient.exact (all a b))

/-- A genuine instance of the subdirect child alternative, determined
by its primitive rows. One noncentral sort suffices. -/
theorem subdirectOfZeroForks [Finite X] [DecidableEq X] [Finite Y] [DecidableEq Y] [∀ x, Finite (D x)]
    {parent : Y → X} {J : Instance Y (D ∘ parent)} (exp : ExpandedAtoms P parent J)
    (inh : ∀ x, Nonempty (D x)) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (connected : ∀ x y, Path J x y) (stableJ : Preserves J (fun y => w (parent y)))
    (sd : SubdirectAtoms P) (ess : ∀ c, EssentialTuple (J.rel c))
    (θ : (y : Y) → Congruence (w (parent y))) (mono : ∀ y, Monolith (θ y))
    (m : (c : J.C) → MalcevOnRelation (J.rel c))
    (stable : ∀ (c : J.C) (i : J.scope c), RespectsTernary ((m c).op i) (θ i.1).toSetoid)
    (zero : ∀ (c : J.C) (i : J.scope c) a b, Fork (J.rel c) i a b → a = b)
    (nc : ∃ z, ¬ CentralMod (w (parent z)) (θ z).toSetoid ⊥) : SolutionSubdirect J := by
  let fin (y : Y) : Finite ((D ∘ parent) y) := inferInstanceAs (Finite (D (parent y)))
  exact subdirectOfLabelPaths exp inh cc irr connected
    (centralizerLabelsOnAtoms (w := fun y => w (parent y)) mono stableJ (exp.subdirect inh sd) ess m stable zero)
    (nonconstantCentralizer (w := fun y => w (parent y)) θ nc)

/-- The private-class induction can use a connected deterministic
quotient directly. Its global solution-subdirectness is proved above. -/
theorem missingCoverOfPrimePathChildren [Finite X] [DecidableEq X] [∀ x, Finite (D x)] [Fact p.Prime]
    (z : X) (label : D z → ZMod p) (arity : (s : ZMod p) = 1)
    (linear : ∀ u, label (w z u) = ∑ n, label (u n))
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P)
    (child : ∀ (F : Instance X D), Paths.Weaker P id F → Preserves F w → ∀ b,
      let U := Hull P (rootFiber z label b)
      (∀ x, (U x).Nonempty) → ¬ TrialSol F U → (∀ c, CriticalIn F w c U) →
      Nonempty (MissingCover F w) ∨ ((∀ x y, Path F x y) ∧ ∃ (K : X → Type) (q : (x : X) → D x → K x),
        DeterministicLabels F q ∧ ∃ y a b, q y a ≠ q y b)) : Nonempty (MissingCover P w) := by
  apply missingCoverOfPrimeChildren z label arity linear inh hw poly cr sd cc irr rect
  intro F weak hp b U nonempty dead essential
  rcases child F weak hp b nonempty dead essential with cover | ⟨connected,K,q,det,distinct⟩
  · exact Or.inl cover
  · exact Or.inr (subdirectOfLabelPaths (parent := id) (P := P) (J := F) (fun c => Or.inr (weak c))
      inh cc irr connected det distinct)

end
end Question13.Geometry
