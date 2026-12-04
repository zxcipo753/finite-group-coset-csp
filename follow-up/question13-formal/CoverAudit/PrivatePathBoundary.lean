import CoverAudit.PrimitiveClassFailure

/-! The residual class-propagation case of the cover induction. Each
splitting root comes with connected private members. At each such
root at least one class loses support across a different variable of
an original row already in its first one-consistency test. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D}

def RemainingPrivateClassPropagation : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → ∀ hw : ∀ x, WNU (w x), (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, U ≠ (fun _ => Set.univ) → (∀ x, Free (w x) (U x)) →
    (∃ x, ¬ (U x).Subsingleton) → ∀ rect : RectangularAtoms P,
    (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
    ¬ SolutionSubdirect P →
    (∀ (c : P.C) (i : P.scope c), ∃ L : DifferenceLayer (w i.val),
      L.lower = forkCongruence P w T.poly T.subdirect c i (rect c i) ∧ ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b) →
    (∃ (c : P.C) (i : P.scope c) (α : Congruence (w i.val)),
      let γ := forkCongruence P w T.poly T.subdirect c i (rect c i)
      γ.toSetoid < α.toSetoid ∧ Divides (w i.val) (U i.val) α ∧
        (∃ a ∈ U i.val, ∃ b ∈ U i.val, ¬ α.r a b) ∧
        ∃ a ∈ U i.val, ∃ b ∈ U i.val, ∃ R : AnchorRelation γ, ¬ R.rel a b) →
    (∀ z (δ : Congruence (w z)), Divides (w z) (U z) δ → (∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) →
      LinearRootWitnesses T hw rect z δ ∧ ConnectedRootFamily P w U z δ ∧ BlockedClassPort P U z δ) → Nonempty (MissingCover P w)

theorem outcomeOrMissingOfPrivateClassPropagation (h : RemainingPrivateClassPropagation) (inh : ∀ x, Nonempty (D x))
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
      · have fam (z : X) (δ : Congruence (w z)) (dv : Divides (w z) (W z) δ)
            (off : ∃ a ∈ W z, ∃ b ∈ W z, ¬ δ.r a b) : ConnectedRootFamily I w W z δ :=
            connectedRootFamilyOfSmaller inh hw sp trial free yes absent small dv off
        obtain ⟨z,ns⟩ := nontriv
        obtain ⟨δ,d,a,ha,b,hb,split⟩ := divisorOnFreeDomain (hw z) (sp z) (trial.strong z) (free z) ns
        have apart : ∃ a ∈ W z, ∃ b ∈ W z, ¬ δ.r a b := ⟨a,ha,b,hb,split⟩
        have base := (fam z δ d apart).subdirect
        have missing := parentMissesValue hw sp trial d yes base rect
        have proper : W ≠ (fun _ => Set.univ) := by
          rintro rfl
          apply absent
          apply missingCoverOfFullPrimeFamily inh hw trial rect (fun y θ dt diff => (fam y θ dt diff).subdirect)
          exact fullPrimeOfBlockCentral (hw z) (sp z) d ⟨a,b,split⟩ (centralOfBlockwiseFamily hw sp trial d yes base)
        apply False.elim
        apply absent
        apply h w I W inh hw sp trial proper free ⟨z,ns⟩ rect pieces missing
          (linearAtEveryParentFork hw sp trial d yes base rect) (largerDivisorAtFailedPort hw sp trial free rect pieces missing)
        intro y α dv split
        have strong := fam y α dv split
        have basic := strong.subdirect
        have cen : BlockCentral (w y) (W y) ((trial.strong y).closed (hw y)) α := centralOfBlockwiseFamily hw sp trial dv yes basic
        have torn := incompatibleForksOfMissing trial rect pieces missing dv
        refine ⟨⟨cen,basic,indexedOfBlockwiseFamily trial hw (sp y) yes basic cen,
          rootDifferenceOfBlockwiseFamily hw sp trial dv yes basic,
          fun c i => parentForkBridge hw sp trial dv yes basic c i (rect c i),torn⟩,
          strong,blockedPortOfIncompatible inh hw sp trial dv rect strong torn⟩
  by_cases missing : Nonempty (MissingCover P w)
  · exact Or.inl missing
  · exact Or.inr (go _ P U rfl T missing)

theorem crucialCoverOfPrivateClassPropagation (h : RemainingPrivateClassPropagation) : CrucialCoverExistence := by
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
  rcases outcomeOrMissingOfPrivateClassPropagation h inh hw sp T with missing | outcome
  · exact missing
  rcases outcome.2 with ⟨full,_⟩ | cover
  · obtain ⟨x⟩ := nonemptySortOfUnsat rows cr.2.1
    obtain ⟨a,sol,_⟩ := full x (Classical.choice (inh x))
    exact (cr.2.1 ⟨a,sol⟩).elim
  · exact cover.some.missingCoverAtParent inh sd cc irr

theorem question13OfPrivateClassPropagation (h : RemainingPrivateClassPropagation) : Question13General :=
  question13_iff_withoutIdempotence.mp (question13_of_crucialCover (crucialCoverOfPrivateClassPropagation h))


end
end Question13.Geometry.LinearDescent.Fibres
