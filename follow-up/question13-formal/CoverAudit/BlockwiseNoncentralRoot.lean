import CoverAudit.MultiplePinForkBridge
import CoverAudit.TreeMarkedFork
import CoverAudit.BlockwiseRootDescent
import CoverAudit.EndpointDifferenceTransport

/-! A private weak member that is linear only within its blocks already
forces centrality of a splitting root. The split stays at the marked
base constraint when restriction trees are attached. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P F : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}
  {z : X} {δ : Congruence (w z)}

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem noncentralCopy {x : X} (e : x=z) (cl : ∀ x, Closed (w x) (U x))
    (nc : ¬ BlockCentral (w z) (U z) (cl z) δ) :
    ¬ BlockCentral (w x) (U x) (cl x) (copyDivisor e δ) := by
  cases e
  exact nc

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem layerAtRoot {x : X} (e : x=z)
    (h : ∃ L : DifferenceLayer (w x), L.lower = copyDivisor e δ ∧
      ∃ a b, L.upper.r a b ∧ ¬ (copyDivisor e δ).r a b) :
    ∃ L : DifferenceLayer (w z), L.lower = δ ∧ ∃ a b, L.upper.r a b ∧ ¬ δ.r a b := by
  cases e; exact h

theorem privateLinearRootData (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (poly : Preserves F w) (full : SolutionSubdirect F) (linear : LinearOccurrence F w)
    (large : TrialSol F U) (b : D z)
    (dead : ¬ TrialSol F (Hull P (inClass z δ.toSetoid U b)))
    (crucial : ∀ c, CriticalIn F w c (Hull P (inClass z δ.toSetoid U b))) :
    BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ ∧
      ∃ M : DifferenceLayer (w z), M.lower = δ ∧ ∃ a b, M.upper.r a b ∧ ¬ δ.r a b := by
  classical
  let V := inClass z δ.toSetoid U b
  choose trees test using fun x => treeForAllDomains P x
  let Q (x : X) := Query.compile (trees x)
  let p := Attachment.parent (p := id) Q
  let A := Attachment.instanceOf (p := id) Q F
  let ops (y : Attachment.Vertex (p := id) Q) := w (p y)
  have reads (S : Restriction D) (x : X) (a : D x) :
      (Q x).acceptsRoot S a ↔ a ∈ Hull P S x :=
    (Query.accepts_compile (trees x) S a).trans ((test x S).1 a)
  have polyA : Preserves A ops := Attachment.preserves (p := id) Q F w T.poly poly
  have subA : SolutionSubdirect A := Attachment.subdirect (p := id) Q F full
    (fun x => Query.fullTreeVertex T.subdirect (trees x))
  obtain ⟨g,sol,inside⟩ := large
  obtain ⟨v,hv,_,vU⟩ := (Attachment.lifts (p := id) Q F U g).mp
    ⟨sol,fun x => (reads U x (g x)).mpr (le_hull_of_consistent le_rfl T.one x (inside x))⟩
  have blocked : ¬ TrialSol A (fun y => V (p y)) := by
    rintro ⟨a,ha,aw⟩
    let f (x : X) := a (Attachment.base (p := id) Q x)
    obtain ⟨row,ok⟩ := (Attachment.lifts (p := id) Q F V f).mpr ⟨a,ha,fun _ => rfl,aw⟩
    exact dead ⟨f,row,fun x => (reads V x (f x)).mp (ok x)⟩
  obtain ⟨K⟩ := minimalRootPins (p := p) (δ := δ) (U := U) (J := A) b ⟨v,hv,vU⟩ blocked
  obtain ⟨j,hj⟩ := K.nonempty
  let k : K.sites := ⟨j,hj⟩
  obtain ⟨c,i,L,rect,kernel,split⟩ := linear
  have atom : SubdirectAtoms F := fun c i a => by
    obtain ⟨f,ok,atI⟩ := full i.val a
    exact ⟨proj _ f,ok c,atI⟩
  let γ := forkCongruence F w poly atom c i rect
  have irr : IrreducibleFork γ := irreducibleOfOutside poly atom c i rect (outsideOfCriticalIn (crucial c))
  let row := Attachment.markedRow Q F c
  let port := Attachment.markedPort Q F c i
  have heals {f t} (h : SplitAt (P := A) row port f t) (eq : γ.r (f port.val) t) : f ∈ A.Sol :=
    Attachment.healsAfterAttachment Q F c i γ (fun h eq => closeSplit c i L rect
      (fun a b m => (kernel a b).mpr m) h ((kernel _ _).mp eq)) h eq
  obtain ⟨f,t,bounds,others,patched,anchor⟩ := commonCriticalSplit (δ := γ) c i poly (atom c i)
    (fun _ _ => Iff.rfl) (crucial c)
  obtain ⟨l,lV,base,changed⟩ := Attachment.liftSplit Q F c i V f t ⟨others,patched⟩
    (fun x => (reads V x (f x)).mpr (bounds x))
  obtain ⟨h,hsame,hit⟩ := subA port.val t
  have seed : SplitProfiles.realizes (w := ops) row port γ (fun _ => Set.univ) (fun y => V (p y)) := by
    have anchor' : commonAnchor γ (l port.val) t := (base i.val).symm ▸ anchor
    refine ⟨SplitProfiles.pack h l t,⟨hsame,changed,anchor',hit ▸ γ.refl _⟩,?_⟩
    rintro (x | x)
    · trivial
    · cases x with
      | none => trivial
      | some x => exact lV x
  obtain ⟨B,ends,trace⟩ := K.toMarkedFork k hw sp T.strong div polyA subA row port γ (fun h => heals h) seed
  refine ⟨?_,layerAtRoot (K.owned k) (differenceAcrossEndpoints (hw _) (sp _)
    (copyDivides (K.owned k) div).irreducible irr B ends L (fun a b => (kernel a b).symm) split)⟩
  by_contra nc
  exact noDifferenceEndpoint ((T.strong _).closed (hw _)) (copyDivides (K.owned k) div)
    (noncentralCopy (K.owned k) (fun x => (T.strong x).closed (hw x)) nc) irr B ends L
    (fun a b => (kernel a b).symm) split

/-- The weak children of a noncentral root cannot all have blockwise
linear success. This uses a private child with a live test, so an empty
weak instance can never supply the marked row. -/
theorem centralOfBlockwiseFamily (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ)
    (bad : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ) :
    BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ := by
  classical
  by_contra nc
  obtain ⟨I,_,F,data,kills,privateClass⟩ := family
  obtain ⟨b,hb⟩ := T.live z
  obtain ⟨i,dead⟩ := kills b
  have live := noncentralClassHullLive hw sp T.poly T.subdirect T.cycles T.one T.strong T.live δ div nc b hb
  have someRow : Nonempty (F i).C := by
    by_contra none
    exact dead ⟨fun x => (live x).choose,fun c => (none ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  obtain ⟨wk,hp,sd,lin⟩ := data i
  obtain ⟨a,unhappy,critical,_⟩ := privateClass i
  exact nc (privateLinearRootData hw sp T div hp sd (lin someRow)
    (privateMemberSolvesPredecessor T.rows T.live bad wk hp critical sd lin) a unhappy critical).1

end
end Question13.Geometry.LinearDescent.Fibres
