import CoverAudit.ComponentPinAmalgamation

/-! The covering obligation after blockwise bridge transport. Each
remaining parent already has linear forks at every incidence and
omits a global value, while each fork-connected component remains
solution-subdirect. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}

def LinearRootWitnesses (T : CoverTrial P w U) (hw : ∀ x, WNU (w x)) (rect : RectangularAtoms P)
    (z : X) (δ : Congruence (w z)) : Prop :=
  let θ := relativeFork P w T.poly T.subdirect rect
  BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ ∧ SubdirectRootFamily P w U z δ ∧
    IndexedMarginalTrials P w U z δ ∧
    (∃ L : DifferenceLayer (w z), L.lower = δ ∧ ∃ a b, L.upper.r a b ∧ ¬ δ.r a b) ∧
    (∀ (c : P.C) (i : P.scope c), ∃ B : Bridge δ (θ (node P c i)), BridgeEndpoints B ∧
      ∀ g ∈ P.Sol, B.trace (g z) (g i.val)) ∧ IncompatibleForks P w θ z δ

/-- A cover on proper nested domains suffices here. A successful
covering construction must account for the joint root value at a
shared variable across linear components. -/
def RemainingForkSynchronization : Prop :=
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
      LinearRootWitnesses T hw rect z δ) → Nonempty (MissingCover P w)

theorem forkSynchronizationIff : RemainingForkSynchronization ↔ RemainingRootConflicts := by
  constructor
  · intro h X _ _ D _ s w P U inh hw sp T free nontriv rect pieces bad root
    obtain ⟨z,ns⟩ := nontriv
    obtain ⟨δ,d,a,ha,b,hb,off⟩ := divisorOnFreeDomain (hw z) (sp z) (T.strong z) (free z) ns
    have split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b := ⟨a,ha,b,hb,off⟩
    have data := root z δ d split
    have central : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ := centralOfBlockwiseFamily hw sp T d bad data.1
    have proper := (data.2.resolve_right (fun nc => nc.1 central)).2.1
    have missing := parentMissesValue hw sp T d bad data.1 rect
    apply h w P U inh hw sp T proper free ⟨z,ns⟩ rect pieces missing
      (linearAtEveryParentFork hw sp T d bad data.1 rect)
      (largerDivisorAtFailedPort hw sp T free rect pieces missing)
    intro y α div apart
    have fam := (root y α div apart).1
    have cen : BlockCentral (w y) (U y) ((T.strong y).closed (hw y)) α := centralOfBlockwiseFamily hw sp T div bad fam
    exact ⟨cen,fam,indexedOfBlockwiseFamily T hw (sp y) bad fam cen,
      rootDifferenceOfBlockwiseFamily hw sp T div bad fam,
      fun c i => parentForkBridge hw sp T div bad fam c i (rect c i),
      incompatibleForksOfMissing T rect pieces missing div⟩
  · intro h X _ _ D _ s w P U inh hw sp T proper free nontriv rect pieces miss linear larger roots
    have bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w) := fun q => miss q.1
    apply h w P U inh hw sp T free nontriv rect pieces bad
    intro z δ d apart
    obtain ⟨cen,fam,_⟩ := roots z δ d apart
    refine ⟨fam,Or.inl ⟨cen,proper,fun c => ?_⟩⟩
    obtain ⟨A⟩ := rootRowTrial T bad z δ fam c
    exact ⟨A,characterRowOfCentral hw sp (fun x => (T.strong x).closed (hw x)) cen A⟩

theorem question13OfForkSynchronization (sync : RemainingForkSynchronization) : Question13General :=
  question13OfRootConflicts (forkSynchronizationIff.mp sync)

end
end Question13.Geometry.LinearDescent.Fibres
