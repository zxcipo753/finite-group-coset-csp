import CoverAudit.ForkComponents
import CoverAudit.ComponentAssembly

/-! The remaining full-domain alternatives. For rectangular inputs the
retained obstruction consists only of genuine, globally subdirect row
components and a minimal failed synchronization on the ambient variables. -/
namespace Question13.Geometry.ForkComponents
open Coh Descent Relational AbsorbingTrace TreeReduction
noncomputable section
variable {X : Type} {D : X → Type} {s p : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

abbrev Pieces (δ : (i : Node P) → Congruence (w i.1)) :=
  {S : Set P.C // ∃ c, piece δ c = S}

private theorem containsRow {δ : (i : Node P) → Congruence (w i.1)} {S : Pieces δ} {c : P.C}
    (inS : c ∈ S.1) : S.1 = piece δ c := by
  obtain ⟨seed,e⟩ := S.2
  exact e.symm.trans (samePiece (e.symm ▸ inS))

variable [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

def ComponentConflict (P : Instance X D) (w : Operation D (Fin s)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (rect : RectangularAtoms P) : Prop := by
  classical
  let δ := relativeFork P w poly sd rect
  exact (∀ S : Pieces δ, SolutionSubdirect (subsystem P S.1)) ∧
    Nonempty (ComponentAssembly.MinimalConflict P (fun S : Pieces δ => S.1))

theorem expansionOrConflict (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w)
    (cr : Crucial P w) (ne : ∀ c, (P.rel c).Nonempty) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P) :
    Nonempty (CrucialExpansion P w) ∨ ComponentConflict P w poly sd rect := by
  classical
  rcases fullOrMissing inh poly cr sd cc irr rect with expansion | full
  · exact Or.inl expansion
  right
  let δ := relativeFork P w poly sd rect
  have sdC (S : Pieces δ) : SolutionSubdirect (subsystem P S.1) := by
    obtain ⟨c,e⟩ := S.2
    exact e ▸ full c
  have cover (c : P.C) : ∃ S : Pieces δ, c ∈ S.1 :=
    ⟨⟨piece δ c,c,rfl⟩,Relation.ReflTransGen.refl⟩
  exact ⟨sdC,ComponentAssembly.minimalConflict inh cover sdC cr.2.1 (nonemptySortOfUnsat ne cr.2.1)⟩

omit [∀ x, Finite (D x)] in
open scoped Classical in
/-- Every boundary variable in a minimal conflict supports two actual
primitive rows, separated by a pair of values on that same sort. -/
theorem boundaryForkDifference (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (cr : Crucial P w) (M : ComponentAssembly.MinimalConflict P
      (fun S : Pieces (relativeFork P w poly sd rect) => S.1)) (x : X)
    (marked : x ∈ M.boundary) :
    ∃ (c d : P.C) (hc : x ∈ P.scope c) (hd : x ∈ P.scope d) (a b : D x),
      ¬ (Fork (P.rel c) ⟨x,hc⟩ a b ↔ Fork (P.rel d) ⟨x,hd⟩ a b) := by
  classical
  obtain ⟨S,_,T,_,apart,⟨c,hc,atC⟩,⟨d,hd,atD⟩⟩ := M.variableDegree x marked
  have no : piece (relativeFork P w poly sd rect) c ≠ piece (relativeFork P w poly sd rect) d :=
    fun eq => apart (Subtype.ext ((containsRow hc).trans (eq.trans (containsRow hd).symm)))
  obtain ⟨a,b,diff⟩ := distinguishForks poly sd rect x atC atD (crucialTuple P w poly cr c) no
  exact ⟨c,d,atC,atD,a,b,diff⟩

/-- The prime-root induction calls its unresolved child case only if a
primitive row is nonrectangular or two forks at a shared sort differ. -/
theorem primeChildrenWithDifferentForks [Fact p.Prime] (z : X) (label : D z → ZMod p)
    (arity : (s : ZMod p) = 1) (linear : ∀ u, label (w z u) = ∑ n, label (u n))
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (poly : Preserves P w)
    (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P)
    (other : ∀ (F : Instance X D), Paths.Weaker P id F → Preserves F w → ∀ b,
      let U := Hull P (rootFiber z label b)
      (∀ x, (U x).Nonempty) → ¬ TrialSol F U → (∀ c, CriticalIn F w c U) →
      ¬ (RectangularAtoms F ∧ UniformForks F) → Nonempty (MissingCover F w) ∨ SolutionSubdirect F) :
    Nonempty (MissingCover P w) := by
  apply missingCoverOfPrimeChildren z label arity linear inh hw poly cr sd cc irr rect
  intro F weak hp b U nonempty dead each
  by_cases aligned : RectangularAtoms F ∧ UniformForks F
  · have exp : ExpandedAtoms P id F := fun c => Or.inr (weak c)
    exact relativeUniformAlternative (P := F) inh hp (exp.subdirect inh sd) (exp.cycles inh cc)
      (exp.irreducible inh cc irr) aligned.1 aligned.2 dead each
  · exact other F weak hp b nonempty dead each aligned

def RemainingComponentCases : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ (poly : Preserves P w), Crucial P w → (∀ c, (P.rel c).Nonempty) →
    ∀ (sd : SubdirectAtoms P), ClosedPaths P → ¬ Nonempty (ProjectedFailure P) → ¬ IdentityCandidate P w →
    (¬ RectangularAtoms P ∨ (¬ Nonempty (PrimeRootObstruction P w) ∧
      ∃ rect : RectangularAtoms P, ComponentConflict P w poly sd rect)) → Nonempty (CrucialExpansion P w)

theorem remainingCover41_iff_componentCases : RemainingCover41 ↔ RemainingComponentCases := by
  classical
  constructor
  · intro cover X _ _ D _ s P w inh hw sp poly cr ne sd cc irr idc _
    exact cover P w inh hw sp poly cr ne sd cc irr idc
  · intro cases X _ _ D _ s P w inh hw sp poly cr ne sd cc irr idc
    have rest := cases P w inh hw sp poly cr ne sd cc irr idc
    by_cases rect : RectangularAtoms P
    · by_cases prime : Nonempty (PrimeRootObstruction P w)
      · exact prime.some.expansion inh hw poly cr sd cc irr rect
      rcases expansionOrConflict inh poly cr ne sd cc irr rect with yes | conflict
      · exact yes
      · exact rest (Or.inr ⟨prime,rect,conflict⟩)
    · exact rest (Or.inl rect)

theorem question13General_of_componentCases (cases : RemainingComponentCases) : Question13General :=
  question13General_of_remainingCover41 (remainingCover41_iff_componentCases.mpr cases)

end
end Question13.Geometry.ForkComponents
