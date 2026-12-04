import CoverAudit.BoundedMarginalTrials
import CoverAudit.RootConflictGluing

/-! Retain the blockwise linear outcome in the covering induction.
For a central root, its ordinary weak family already supplies bounded
marginal trials. For a noncentral root the private weak members that
block a live class have a linear layer and lack a global prime port. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)}

private theorem marginalMemberAtClass {F : Instance X D} (T : CoverTrial P w U)
    (weak : Paths.Weaker P id F) (hp : Preserves F w) (full : SolutionSubdirect F)
    (large : TrialSol F U) (b : D z) (dead : ¬ TrialSol F (Hull P (inClass z δ.toSetoid U b))) :
    ∃ A : MarginalTrial P w U, ¬ TrialSol A.J (fun y => inClass z δ.toSetoid U b (A.parent y)) := by
  classical
  obtain ⟨trees,fin,exp,test⟩ := attachUniversalTrees P id F (fun c => Or.inr (weak c))
  let Q (x : X) := Query.compile (trees x)
  obtain ⟨g,yes,prior⟩ := large
  obtain ⟨v,sol,_,bounded⟩ := (test U g).mp ⟨yes,fun x => le_hull_of_consistent le_rfl T.one x (prior x)⟩
  let A : MarginalTrial P w U := {
    Y := Attachment.Vertex Q
    parent := Attachment.parent Q
    J := Attachment.instanceOf Q F
    expansion := exp
    poly := Attachment.preserves Q F w T.poly hp
    full := Attachment.subdirect Q F full (fun x => Query.fullTreeVertex T.subdirect (trees x))
    live := ⟨v,sol,bounded⟩
    distinct := Attachment.distinctParents Q F (fun _ _ _ _ h => Subtype.ext h) }
  refine ⟨A,?_⟩
  rintro ⟨f,hf,small⟩
  let a (x : X) := f (Attachment.base Q x)
  have h := (test (inClass z δ.toSetoid U b) a).mpr ⟨f,hf,fun _ => rfl,small⟩
  exact dead ⟨a,h.1,h.2⟩

theorem indexedOfBlockwiseFamily (T : CoverTrial P w U) (hw : ∀ x, WNU (w x)) (sp : Special.IsSpecial (w z))
    (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (fam : SubdirectRootFamily P w U z δ)
    (cen : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ) : IndexedMarginalTrials P w U z δ := by
  classical
  obtain ⟨I,_,F,data,kill,privateClass⟩ := fam
  have member (b : D z) : ∃ A : MarginalTrial P w U,
      ¬ TrialSol A.J (fun y => inClass z δ.toSetoid U b (A.parent y)) := by
    obtain ⟨i,dead⟩ := kill b
    obtain ⟨weak,hp,full,lin⟩ := data i
    obtain ⟨_,_,critical,_⟩ := privateClass i
    exact marginalMemberAtClass T weak hp full
      (privateMemberSolvesPredecessor T.rows T.live residual weak hp critical full lin) b dead
  choose A blocked using member
  exact indexMarginalTrials T hw sp cen A (fun b => ⟨b,blocked b⟩)

def BlockwiseOnlyChild (P : Instance X D) (w : Operation D (Fin s)) (U H : Restriction D) : Prop :=
  ∃ F : Instance X D, Paths.Weaker P id F ∧ Preserves F w ∧ SolutionSubdirect F ∧
    LinearOccurrence F w ∧ ¬ PrimeLabelledPort F w ∧ TrialSol F U ∧ ¬ TrialSol F H

theorem noncentralHasBlockwiseOnlyChild (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w))
    (fam : SubdirectRootFamily P w U z δ) (d : Divides (w z) (U z) δ)
    (nc : ¬ BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ) (b : D z) (hb : b ∈ U z) :
    BlockwiseOnlyChild P w U (Hull P (inClass z δ.toSetoid U b)) := by
  classical
  let H := Hull P (inClass z δ.toSetoid U b)
  have live (x : X) : (H x).Nonempty := noncentralClassHullLive hw sp T.poly T.subdirect T.cycles
    T.one T.strong T.live δ d nc b hb x
  obtain ⟨I,_,F,data,kill,privateClass⟩ := fam
  obtain ⟨i,dead⟩ := kill b
  obtain ⟨weak,hp,full,lin⟩ := data i
  obtain ⟨a,blocked,critical,_⟩ := privateClass i
  have large := privateMemberSolvesPredecessor T.rows T.live residual weak hp critical full lin
  have row : Nonempty (F i).C := by
    by_contra empty
    exact dead ⟨fun x => (live x).choose,fun c => (empty ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  exact ⟨F i,weak,hp,full,lin row,fun port => blocked
    (primeTrialInNoncentralHull hw sp T.poly T.subdirect T.one T.strong d nc a hp full port critical large),large,dead⟩

def BlockwiseRootData (T : CoverTrial P w U) (hw : ∀ x, WNU (w x)) (z : X) (δ : Congruence (w z)) : Prop :=
  ClassifiedRoot T hw z δ ∧
    ((BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ ∧ IndexedMarginalTrials P w U z δ) ∨
      (¬ BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ ∧
        ∀ b ∈ U z, BlockwiseOnlyChild P w U (Hull P (inClass z δ.toSetoid U b))))

theorem blockwiseRootDataOfClassified (T : CoverTrial P w U) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w))
    (d : Divides (w z) (U z) δ) (h : ClassifiedRoot T hw z δ) : BlockwiseRootData T hw z δ := by
  refine ⟨h,?_⟩
  by_cases cen : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ
  · exact Or.inl ⟨cen,indexedOfBlockwiseFamily T hw (sp z) residual h.1 cen⟩
  · exact Or.inr ⟨cen,noncentralHasBlockwiseOnlyChild hw sp T residual h.1 d cen⟩

/-- The original induction with the verified data available at each
root. The equivalence below preserves its blockwise success alternative. -/
def RemainingBlockwiseRootCases : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → ∀ hw : ∀ x, WNU (w x), (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, (∀ x, Free (w x) (U x)) → (∃ x, ¬ (U x).Subsingleton) →
    ∀ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
      ¬ (SolutionSubdirect P ∧ LinearOccurrence P w) →
      (∀ z (δ : Congruence (w z)), Divides (w z) (U z) δ →
        (∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) → BlockwiseRootData T hw z δ) → Nonempty (MissingCover P w)

theorem blockwiseRootCasesIff : RemainingBlockwiseRootCases ↔ RemainingRootConflicts := by
  constructor
  · intro h X f e D fd s w P U inh hw sp T free nontriv rect comp bad roots
    exact h w P U inh hw sp T free nontriv rect comp bad (fun z δ d split =>
      blockwiseRootDataOfClassified T hw sp bad d (roots z δ d split))
  · intro h X f e D fd s w P U inh hw sp T free nontriv rect comp bad roots
    exact h w P U inh hw sp T free nontriv rect comp bad (fun z δ d split => (roots z δ d split).1)

theorem question13OfBlockwiseRootCases (h : RemainingBlockwiseRootCases) : Question13General :=
  question13OfRootConflicts (blockwiseRootCasesIff.mp h)

end
end Question13.Geometry.LinearDescent.Fibres
