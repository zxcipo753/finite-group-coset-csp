import CoverAudit.DivisorRootFamilies

/-! A direct sufficient condition for Question 13. A missing cover
found at any smaller weak instance already gives one at its parent;
the dividing-root alternatives can therefore be presented as finite
families of actual solution-subdirect weak instances. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents ClassGluing
open scoped BigOperators
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D}

def ObstructedRootDivisors (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D) : Prop :=
  ∀ z (δ : Congruence (w z)), Divides (w z) (U z) δ →
    (∃ u ∈ U z, ∃ v ∈ U z, ¬ δ.r u v) → SubdirectRootFamily P w U z δ

def FullPrimeDivisor (w : Operation D (Fin s)) (U : Restriction D) : Prop :=
  U = (fun _ => Set.univ) ∧ ∃ (z : X) (δ : Congruence (w z)), Divides (w z) (U z) δ ∧
    (∃ u ∈ U z, ∃ v ∈ U z, ¬ δ.r u v) ∧ ∃ p : ℕ, p.Prime ∧ ∃ label : D z → ZMod p,
      Function.Surjective label ∧ (s : ZMod p) = 1 ∧ (∀ u, label (w z u) = ∑ n, label (u n)) ∧
      ∀ a b, δ.r a b ↔ label a = label b

theorem missingCoverOfFullPrimeFamily (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (T : CoverTrial P w U) (rect : RectangularAtoms P) (families : ObstructedRootDivisors P w U)
    (prime : FullPrimeDivisor w U) : Nonempty (MissingCover P w) := by
  classical
  obtain ⟨rfl,z,δ,div,split,p,pp,label,onto,arity,lin,ker⟩ := prime
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨I,fin,F,props,dead,_⟩ := families z δ div split
  have same (a : D z) :
      inClass z δ.toSetoid (fun _ => Set.univ) a = rootFiber z label (label a) := by
    funext x; ext v
    by_cases eq : x = z
    · subst x
      exact ⟨fun h _ => ((ker a v).mp (h.2 rfl)).symm,
        fun h => ⟨trivial,fun _ => (ker a v).mpr (h rfl).symm⟩⟩
    · exact ⟨fun _ e => (eq e).elim,fun _ => ⟨trivial,fun e => (eq e).elim⟩⟩
  obtain ⟨O⟩ := primeRootOfTrials z label arity lin T.poly T.subdirect F (fun i => (props i).1)
    (fun i => (props i).2.1) (fun i => (props i).2.2.1) (fun q => by
      obtain ⟨a,rfl⟩ := onto q
      obtain ⟨i,no⟩ := dead a
      exact ⟨i,(same a) ▸ no⟩)
  have nc : Nonempty P.C := by
    by_contra empty
    apply T.blocked
    exact ⟨fun x => Classical.choice (inh x),fun c => (empty ⟨c⟩).elim,fun _ => trivial⟩
  obtain ⟨E⟩ := O.expansion inh hw T.poly (fullTrialCrucial nc T.blocked T.rows) T.subdirect T.cycles T.irreducible rect
  exact E.missingCover inh T.subdirect T.cycles T.irreducible

/-- Construct a missing cover in the residual rectangular case, given
a concrete obstructing family for every dividing root that splits its
domain. The full-domain prime-field case is resolved above. -/
def RemainingRootGluing : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, (∀ x, Free (w x) (U x)) → (∃ x, ¬ (U x).Subsingleton) →
    ∀ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
      ¬ (SolutionSubdirect P ∧ LinearOccurrence P w) → ObstructedRootDivisors P w U →
      ¬ FullPrimeDivisor w U → Nonempty (MissingCover P w)

theorem outcomeOrMissingOfRootGluing (h : RemainingRootGluing) (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) :
    Nonempty (MissingCover P w) ∨ TrialOutcome P w U := by
  classical
  have go (n : ℕ) : ∀ (I : Instance X D) (W : Restriction D), domainSize W = n → CoverTrial I w W →
      ¬ Nonempty (MissingCover I w) → TrialOutcome I w W := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro I W size trial absent
      have small (J : Instance X D) (V : Restriction D) (lt : domainSize V < domainSize W) (weak : Paths.Weaker I id J)
          (t : CoverTrial J w V) : TrialOutcome J w V := by
        apply prev _ (size ▸ lt) J V rfl t
        rintro ⟨M⟩
        exact absent ⟨M.overExpansion (p := id) (fun c => Or.inr (weak c))⟩
      by_cases cut : ∃ V, Admissible I w W V
      · obtain ⟨V,ad⟩ := cut
        exact trial.atAdmissible inh hw sp ad (fun J => small J V ad.1)
      have free := freeTerminalDomains hw sp trial.poly trial.subdirect trial.cycles trial.strong trial.live trial.one
        (fun V ad => cut ⟨V,ad⟩)
      have nontriv := nonsingletonTrial trial.atoms trial.live trial.one trial.blocked
      have rect : RectangularAtoms I := by
        intro c i
        by_contra bad
        obtain ⟨a,J,lt,weak,t,d,j,_,failed⟩ := smallerNonrectangularTrial inh hw sp trial free nontriv i bad
        exact failed ((small J _ lt weak t).1 d j)
      by_cases yes : SolutionSubdirect I ∧ LinearOccurrence I w
      · exact ⟨rect,Or.inl yes⟩
      rcases terminalGeometry inh hw sp trial.poly trial.atoms trial.subdirect trial.cycles trial.irreducible
        trial.blocked trial.rows with done | bad | ⟨_,pieces,_⟩
      · exact done
      · exact (bad rect).elim
      · have all := subdirectRootFamilyOfSmaller inh hw sp trial free absent small
        by_cases prime : FullPrimeDivisor w W
        · exact (absent (missingCoverOfFullPrimeFamily inh hw trial rect all prime)).elim
        · exact (absent (h w I W inh hw sp trial free nontriv rect pieces yes all prime)).elim
  by_cases missing : Nonempty (MissingCover P w)
  · exact Or.inl missing
  · exact Or.inr (go _ P U rfl T missing)

theorem crucialCoverOfRootGluing (h : RemainingRootGluing) : CrucialCoverExistence := by
  intro X _ _ D _ s P w inh hw sp poly cr rows sd cc irr
  classical
  let _ := Fintype.ofFinite X
  let U : Restriction D := fun _ => Set.univ
  have one : OneConsistent P U := by
    intro c i b _
    obtain ⟨r,hr,eq⟩ := sd c i b
    exact ⟨r,hr,eq,fun _ => trivial⟩
  have T : CoverTrial P w U := ⟨poly,rows,sd,cc,irr,fun _ => .refl,fun x => ⟨Classical.choice (inh x),trivial⟩,
    one,fun ⟨a,ha,_⟩ => cr.2.1 ⟨a,ha⟩,fun c => fullCriticalRow cr c⟩
  rcases outcomeOrMissingOfRootGluing h inh hw sp T with missing | outcome
  · exact missing
  rcases outcome.2 with ⟨full,_⟩ | cover
  · obtain ⟨x⟩ := nonemptySortOfUnsat rows cr.2.1
    obtain ⟨a,sol,_⟩ := full x (Classical.choice (inh x))
    exact (cr.2.1 ⟨a,sol⟩).elim
  · exact cover.some.missingCoverAtParent inh sd cc irr

theorem question13OfRootGluing (h : RemainingRootGluing) : Question13General :=
  question13_iff_withoutIdempotence.mp (question13_of_crucialCover (crucialCoverOfRootGluing h))

end
end Question13.Geometry.LinearDescent.Fibres
