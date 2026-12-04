import CoverAudit.TreeObstructionDifference
import CoverAudit.ParentForkBridges

/-! At a residual root every marked parent fork has a proper blockwise
difference layer. A failed class tree supplies the layer even when its
private weak member has no constraints. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}
  {z : X} {δ : Congruence (w z)}

theorem rootDifferenceOfBlockwiseFamily (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ) :
    ∃ M : DifferenceLayer (w z), M.lower = δ ∧ ∃ a b, M.upper.r a b ∧ ¬ δ.r a b := by
  classical
  obtain ⟨b,hb⟩ := T.live z
  let V := inClass z δ.toSetoid U b
  by_cases live : ∀ x, (Hull P V x).Nonempty
  · obtain ⟨I,_,F,data,kills,privateClass⟩ := family
    obtain ⟨i,dead⟩ := kills b
    have row : Nonempty (F i).C := by
      by_contra empty
      exact dead ⟨fun x => (live x).choose,fun c => (empty ⟨c⟩).elim,fun x => (live x).choose_spec⟩
    obtain ⟨wk,poly,full,linear⟩ := data i
    obtain ⟨a,blocked,critical,_⟩ := privateClass i
    exact (privateLinearRootData hw sp T div poly full (linear row)
      (privateMemberSolvesPredecessor T.rows T.live bad wk poly critical full linear) a blocked critical).2
  · obtain ⟨y,empty⟩ := Classical.not_forall.mp live
    obtain ⟨tree,test⟩ := treeForAllDomains P y
    exact differenceOfFailedTree hw sp T div b hb tree (fun a fit => empty ⟨a,((test V).1 a).mp fit⟩)

theorem linearAtEveryParentFork (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (rect : RectangularAtoms P) (c : P.C) (i : P.scope c) :
    ∃ L : DifferenceLayer (w i.val), L.lower = forkCongruence P w T.poly T.subdirect c i (rect c i) ∧
      ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b := by
  obtain ⟨M,eq,apart⟩ := rootDifferenceOfBlockwiseFamily hw sp T div bad family
  exact parentLinearAtPort hw sp T div bad family M eq apart c i (rect c i)

omit [Fintype X] [∀ x, Finite (D x)] in
private theorem occupiedPort (T : CoverTrial P w U) : ∃ c : P.C, Nonempty (P.scope c) := by
  classical
  by_contra none
  let g (x) := (T.live x).choose
  apply T.blocked
  refine ⟨g,fun c => ?_,fun x => (T.live x).choose_spec⟩
  obtain ⟨r,row⟩ := T.atoms c
  have equal : proj _ g = r := funext (fun j => (none ⟨c,⟨j⟩⟩).elim)
  exact equal.symm ▸ row

theorem parentMissesValue (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (rect : RectangularAtoms P) : ¬ SolutionSubdirect P := by
  intro full
  obtain ⟨c,⟨i⟩⟩ := occupiedPort T
  obtain ⟨L,eq,off⟩ := linearAtEveryParentFork hw sp T div bad family rect c i
  exact bad ⟨full,c,i,L,rect c i,fun a b => eq ▸ Iff.rfl,off⟩

/-- For every choice of bridges from the common root there is a missing
diagonal on some shared variable. The pair of rows is fixed first. Each component separately still
covers every unary value. -/
def IncompatibleForks (P : Instance X D) (w : Operation D (Fin s)) (θ : (i : Node P) → Congruence (w i.1))
    (z : X) (δ : Congruence (w z)) : Prop :=
  ∃ (c d : P.C) (x : X) (hc : x ∈ P.scope c) (hd : x ∈ P.scope d),
    ∀ (L : Bridge δ (θ (node P c ⟨x,hc⟩))) (R : Bridge δ (θ (node P d ⟨x,hd⟩))),
      ∃ a : D x, ∀ b : D z, ¬ (L.trace b a ∧ R.trace b a)

omit [Fintype X] [∀ x, Finite (D x)] in
theorem incompatibleForksOfMissing (T : CoverTrial P w U) (rect : RectangularAtoms P)
    (pieces : ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c)))
    (miss : ¬ SolutionSubdirect P) (div : Divides (w z) (U z) δ) :
    IncompatibleForks P w (relativeFork P w T.poly T.subdirect rect) z δ := by
  classical
  let θ := relativeFork P w T.poly T.subdirect rect
  have torn : ∃ c d : P.C, RowMeeting P c d ∧ ¬ Adjacent θ c d := by
    by_contra! glued
    obtain ⟨c,_⟩ := occupiedPort T
    have all (d : P.C) : d ∈ piece θ c := by
      have path := relativeRowsConnected T.blocked T.rows c d
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ edge ih => exact Relation.ReflTransGen.tail ih (glued _ _ edge)
    apply miss
    intro x a
    obtain ⟨g,ok,eq⟩ := pieces c x a
    exact ⟨g,fun d => ok ⟨d,all d⟩,eq⟩
  obtain ⟨c,d,⟨x,hc,hd⟩,apart⟩ := torn
  refine ⟨c,d,x,hc,hd,fun L R => ?_⟩
  by_contra! common
  refine apart ⟨x,hc,hd,L.flip.comp R div.irreducible,fun a => ?_⟩
  obtain ⟨b,left,right⟩ := common a
  exact L.flip.joinTrace R div.irreducible left right

end
end Question13.Geometry.LinearDescent.Fibres
