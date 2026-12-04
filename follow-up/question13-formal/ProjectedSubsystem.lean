import ReduciblePaths
import OuterInduction
import Splitting

/-! A stable family on the input induces one on any subsystem of projected
atoms. The old witness only has to extend to one original primitive scope
at a time. A reducible subsystem yields an actual smaller WNU obstruction. -/
namespace Question13.Paths
open Coh Relational Induction
noncomputable section

variable {X Y : Type} {D : X → Type} (P : Instance X D) (p : Y → X)
variable (Q : Instance Y (fun y => D (p y)))
def Weaker : Prop := ∀ d : Q.C, ∃ c : P.C, ∃ inc : ∀ i : Q.scope d, p i.1 ∈ P.scope c,
  ∀ t ∈ P.rel c, (fun i : Q.scope d => t ⟨p i.1,inc i⟩) ∈ Q.rel d

def family [DecidableEq X] {k : ℕ} (weak : Weaker P p Q) (visible : P.Arity k)
    (F : Family P k) : Family Q k :=
  F.copies Q p (fun _ a => a) (by
    intro U u hu d sub
    obtain ⟨c,inc,takes⟩ := weak d
    let W := (Q.scope d).image p
    have hW : W ⊆ P.scope c := by
      rintro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact inc ⟨y,hy⟩
    let T : Ctx X k := ⟨W,(Finset.card_le_card hW).trans (visible c)⟩
    have parent : W ⊆ (owners p U).1 := Finset.image_subset_image sub
    obtain ⟨v,hv,eq⟩ := F.up T ⟨P.scope c,visible c⟩ hW (res parent u) (F.down T _ parent u hu)
    have same : (fun i : Q.scope d => v ⟨p i.1,inc i⟩) =
        res sub (copy p (fun _ a => a) U u) := funext fun i =>
      congrFun eq ⟨p i.1,Finset.mem_image_of_mem _ i.2⟩
    exact same ▸ takes v (F.legal _ _ hv c (by rfl)))

theorem familyFull [DecidableEq X] {k : ℕ} (weak : Weaker P p Q) (visible : P.Arity k)
    (F : Family P k) (one : 1 ≤ k) (full : ∀ x a, Alive F one x a) :
    ∀ y a, Alive (family P p Q weak visible F) one y a := by
  classical
  intro y a
  obtain ⟨v,hv,ev⟩ := full (p y) a
  let U : Ctx Y k := ⟨{y},by simpa using one⟩
  have inc : {p y} ⊆ (owners p U).1 := by simp [owners,U]
  obtain ⟨t,ht,eq⟩ := F.up ⟨{p y},by simpa using one⟩ (owners p U) inc v hv
  exact ⟨copy p (fun _ a => a) U t,⟨t,ht,rfl⟩,
    (congrFun eq ⟨p y,Finset.mem_singleton_self _⟩).trans ev⟩

theorem restrictedWNU {k s : ℕ} [∀ x, Finite (D x)] (hl : 1 ≤ k)
    (w : Operation D (Fin s)) (hw : ∀ x, WNU (w x)) (poly : Preserves P w) (x : X) :
    WNU (Normalize.restrictOp hl w poly x) := by
  refine ⟨(hw x).1,fun a => Subtype.ext ((hw x).2.1 a.1),?_⟩
  intro a b i j
  apply Subtype.ext
  have update (i : Fin s) :
      (fun z => ((Function.update (fun _ : Fin s => a) i b) z).1) =
        Function.update (fun _ => a.1) i b.1 := by
    funext z
    by_cases eq : z = i <;> simp [Function.update_apply,eq]
  change w x _ = w x _
  rw [update,update]
  exact (hw x).2.2 a.1 b.1 i j

theorem smallerObstruction {Y : Type} {D : Y → Type} [Finite Y] [DecidableEq Y] [∀ y, Finite (D y)]
    {n s r k l : ℕ} (Q : Instance Y D) (w : Operation D (Fin s)) (hw : ∀ y, WNU (w y))
    (poly : Preserves Q w) (size : ∀ y, Nat.card (D y) ≤ n+1)
    (hr : 1 ≤ r) (rl : r ≤ l) (vis : Q.Arity r) (budget : 1+l ≤ k)
    (F : Family Q k) (full : ∀ y a, Alive F (by omega) y a)
    (connected : ∀ y z, Path Q y z) (θ : Setoid (Sigma D)) (same : SameComponent Q θ)
    (unlinked : ∃ (y : Y) (a b : D y), ¬ θ.r ⟨y,a⟩ ⟨y,b⟩)
    (x : Y) (a : D x) (missing : ∀ t ∈ Q.Sol, t x ≠ a) : Nonempty (Obstruction n s r l) := by
  classical
  let hl := hr.trans rl
  obtain ⟨z,G,no,strict⟩ := reducibleSlice Q hl budget (fun d => (vis d).trans rl) F full
    connected θ same unlinked x a missing
  let T := Q.pin {x} z
  have ta : T.Arity r := Retraction.pinArity vis hr _ _
  have tl : T.Arity l := fun c => (ta c).trans rl
  have wp := preservesPin Q w hw poly {x} z
  let N := Normalize.instanceOf (P := T) hl tl
  exact ⟨⟨Y,Normalize.Dom (P := T) hl,N,Normalize.restrictOp hl w wp,
    fun y => Nat.lt_succ_iff.mp ((strict y).trans_le (size y)),
    restrictedWNU T hl w hw wp,Normalize.compatible hl tl w wp,ta,Normalize.family G hl tl,
    fun h => h.elim (fun t ht => no ⟨_,Normalize.decode G hl tl t ht⟩)⟩⟩
end
end Question13.Paths
