import CoverAudit.FiniteCharacterSeparation
import CoverAudit.RootPinSelection

/-! An actual critical expansion on a nested central root has a single
scalar equation on its predecessor solutions. Each indispensable root
copy can carry the entire nonzero right-hand side by itself. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)} {c : P.C}

def rootEntry {x : X} (e : x = z) {a : D x} (h : a ∈ U x) : U z :=
  e ▸ (⟨a,h⟩ : U x)

private theorem entryMix {x : X} (e : x = z) (cl : ∀ t, Closed (w t) (U t))
    (v : Fin s → D x) (h : ∀ n, v n ∈ U x) :
    rootEntry e (cl x v h) = blockOp (U z) (cl z) (fun n => rootEntry e (h n)) := by cases e; rfl

private theorem entryRel {x : X} (e : x = z) {v : D x} (h : v ∈ U x) (a : D z) :
    (copyDivisor e δ).r v (e.symm ▸ a) ↔ δ.r (rootEntry e h).val a := by cases e; rfl

structure RootCharacterRow (A : RootRowTrial P w U z δ c) (cl : Closed (w z) (U z)) where
  sites : Finset A.Y
  own : ∀ i : sites, A.parent i.val = z
  weight : sites → U z → AddCircle (1 : ℚ)
  rhs : AddCircle (1 : ℚ)
  nonzero : rhs ≠ 0
  torsion : (s-1) • rhs = 0
  atRoot : ∀ i, weight i ⟨A.value,A.inside⟩ = 0
  respects : ∀ i (u v : U z), δ.r u.val v.val → weight i u = weight i v
  additive : ∀ i v, weight i (blockOp (U z) cl v) = ∑ n, weight i (v n)
  weightTorsion : ∀ i a, (s-1) • weight i a = 0
  equation : ∀ f ∈ A.J.Sol, ∀ within : ∀ y, f y ∈ U (A.parent y),
    ∑ i : sites, weight i (rootEntry (own i) (within i.val)) = rhs
  privateSolution : ∀ i : sites, ∃ f ∈ A.J.Sol, ∃ within : ∀ y, f y ∈ U (A.parent y),
    weight i (rootEntry (own i) (within i.val)) = rhs ∧
      ∀ j : sites, j ≠ i → weight j (rootEntry (own j) (within j.val)) = 0

theorem characterRowOfCentral (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (cl : ∀ x, Closed (w x) (U x)) (hc : BlockCentral (w z) (U z) (cl z) δ)
    (A : RootRowTrial P w U z δ c) : Nonempty (RootCharacterRow A (cl z)) := by
  classical
  obtain ⟨K⟩ := minimalRootPins A.value A.large A.blocked
  let origin : U z := ⟨A.value,A.inside⟩
  obtain ⟨G,group,π,onto,zero,ker,add⟩ := blockAdditiveCoordinates (cl z) (hw z) (sp z) δ hc origin
  have arity (g : G) : s • g = g := by
    obtain ⟨a,rfl⟩ := onto g
    have eq : blockOp (U z) (cl z) (fun _ => a) = a := Subtype.ext ((hw z).2.1 _)
    simpa only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin] using (add (fun _ => a)).symm
  let E := {f : Assign (D ∘ A.parent) // f ∈ A.J.Sol ∧ ∀ y, f y ∈ U (A.parent y)}
  let label (f : E) (i : K.sites) := π (rootEntry (K.owned i) (f.property.2 i.val))
  let S := Set.range label
  have live : S.Nonempty := by
    obtain ⟨f,good,within⟩ := A.large
    exact ⟨_,⟨⟨f,good,within⟩,rfl⟩⟩
  have stable (v : Fin s → K.sites → G) (h : ∀ n, v n ∈ S) : ∑ n, v n ∈ S := by
    choose f val using h
    let g (y : A.Y) := w (A.parent y) (fun n => (f n).val y)
    have sol : g ∈ A.J.Sol := fun k => A.compatible k (fun n => proj _ (f n).val) (fun n => (f n).property.1 k)
    have inside (y : A.Y) : g y ∈ U (A.parent y) := cl _ _ (fun n => (f n).property.2 y)
    refine ⟨⟨g,sol,inside⟩,funext (fun i => ?_)⟩
    change π (rootEntry (K.owned i) (inside i.val)) = (∑ n, v n) i
    rw [show rootEntry (K.owned i) (inside i.val) = _ from
      entryMix (K.owned i) cl _ (fun n => (f n).property.2 i.val),add,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun n _ => congrFun (val n) i)
  have no : 0 ∉ S := by
    rintro ⟨f,eq⟩
    apply K.dead
    refine ⟨f.val,f.property.1,f.property.2,fun i => (entryRel (K.owned i) (f.property.2 i.val) A.value).mpr ?_⟩
    exact (ker _ origin).mpr ((congrFun eq i).trans zero.symm)
  obtain ⟨χ,t,non,tor,valid⟩ := separatingCharacterRow (Nat.le_trans (by decide : 2 ≤ 3) (hw z).1)
    arity S live stable no
  let wt (i : K.sites) (x : U z) := χ i (π x)
  have rootZero (i : K.sites) : wt i origin = 0 := by simp [wt,zero]
  have row (f : E) : ∑ i : K.sites, wt i (rootEntry (K.owned i) (f.property.2 i.val)) = t :=
    valid (label f) ⟨f,rfl⟩
  refine ⟨⟨K.sites,K.owned,wt,t,non,tor,rootZero,fun i u v r => congrArg (χ i) ((ker u v).mp r),
    fun i v => (congrArg (χ i) (add v)).trans (map_sum ..),?_,fun f hf within => row ⟨f,hf,within⟩,?_⟩⟩
  · intro i a
    have ord := (map_nsmul (χ i) s (π a)).symm.trans (congrArg (χ i) (arity (π a)))
    have idx : s-1+1 = s := by have := (hw z).1; omega
    exact add_right_cancel (b := wt i a) (by rw [zero_add,← succ_nsmul,idx]; exact ord)
  · intro i
    obtain ⟨f,hf,within,others⟩ := K.repairs i
    have vanish (j : K.sites) (ne : j ≠ i) : wt j (rootEntry (K.owned j) (within j.val)) = 0 :=
      (congrArg (χ j) ((ker _ origin).mp ((entryRel (K.owned j) (within j.val) A.value).mp (others j ne)))).trans (rootZero j)
    refine ⟨f,hf,within,?_,vanish⟩
    have total := row (⟨f,hf,within⟩ : E)
    exact (Fintype.sum_eq_single i vanish).symm.trans total

end
end Question13.Geometry.LinearDescent.Fibres
