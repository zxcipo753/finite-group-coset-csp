import CoverAudit.DivisorPrimeCoordinates
import Mathlib.Algebra.Module.CharacterModule

/-! A nonempty table closed under an idempotent sum is an affine coset.
An omitted zero tuple is separated by a sum of unary characters. The
coordinate group can have composite exponent. -/
namespace Question13.Geometry.LinearDescent.Fibres
open scoped BigOperators
noncomputable section
variable {G I : Type} [AddCommGroup G] {s : ℕ}

theorem heapOfIdempotentSum (hs : 2 ≤ s) (arity : ∀ a : G, s • a = a)
    (S : Set G) (stable : ∀ v : Fin s → G, (∀ j, v j ∈ S) → ∑ j, v j ∈ S)
    {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x-y+z ∈ S := by
  let i : Fin s := ⟨0,by omega⟩
  let j : Fin s := ⟨1,by omega⟩
  have ne : i ≠ j := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  let v (k : Fin s) := if k = i then x else if k = j then z else y
  have inside (k : Fin s) : v k ∈ S := by dsimp [v]; split_ifs <;> assumption
  have eq (k : Fin s) : v k = y + (if k = i then x-y else 0) + (if k = j then z-y else 0) := by
    by_cases first : k = i
    · subst k; simp [v,ne]
    by_cases second : k = j
    · subst k; simp [v,ne.symm]
    · simp [v,first,second]
  have total : (∑ k, v k) = x-y+z := by
    simp only [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      arity,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    abel
  exact total ▸ stable v inside

theorem separatingCharacterRow [Fintype I] (hs : 2 ≤ s) (arity : ∀ a : G, s • a = a)
    (S : Set (I → G)) (live : S.Nonempty)
    (stable : ∀ v : Fin s → I → G, (∀ n, v n ∈ S) → ∑ n, v n ∈ S) (missing : 0 ∉ S) :
    ∃ (χ : I → G →+ AddCircle (1 : ℚ)) (b : AddCircle (1 : ℚ)), b ≠ 0 ∧
      (s-1) • b = 0 ∧ ∀ f ∈ S, ∑ i, χ i (f i) = b := by
  classical
  obtain ⟨a,ha⟩ := live
  have exponent (x : I → G) : s • x = x := funext (fun i => arity (x i))
  have heap {x y z : I → G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x-y+z ∈ S :=
    heapOfIdempotentSum hs exponent S stable hx hy hz
  let H : AddSubgroup (I → G) := {
    carrier := {v | v+a ∈ S}
    zero_mem' := by simpa using ha
    add_mem' := by
      intro x y hx hy
      have hit := heap (x := x+a) (y := a) (z := y+a) hx ha hy
      change x+y+a ∈ S
      rwa [show x+a-a+(y+a) = x+y+a by abel] at hit
    neg_mem' := by
      intro x hx
      have hit := heap (x := a) (y := x+a) (z := a) ha hx ha
      change -x+a ∈ S
      rwa [show a-(x+a)+a = -x+a by abel] at hit }
  let q := QuotientAddGroup.mk' H
  have nonzero : q a ≠ 0 := by
    intro zero
    have neg : -a ∈ H := H.neg_mem ((QuotientAddGroup.eq_zero_iff a).mp zero)
    exact missing (by simpa using (show -a+a ∈ S from neg))
  obtain ⟨φ,different⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero nonzero
  let ψ : (I → G) →+ AddCircle (1 : ℚ) := (show ((I → G) ⧸ H) →+ AddCircle (1 : ℚ) from φ).comp q
  let single (i : I) : G →+ (I → G) := {
    toFun := Pi.single (M := fun _ : I => G) i
    map_zero' := by ext j; by_cases e : j = i <;> simp [e]
    map_add' := by intro x y; ext j; by_cases e : j = i <;> simp [e] }
  have decompose (f : I → G) : ∑ i, single i (f i) = f := by
    ext j
    simpa only [single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_apply] using Fintype.sum_pi_single (M := fun _ : I => G) j f
  have annihilate : (s-1) • a = 0 := by
    have k : s-1+1 = s := by omega
    apply add_right_cancel (b := a)
    rw [zero_add,← succ_nsmul,k,exponent]
  refine ⟨fun i => ψ.comp (single i),ψ a,different,(map_nsmul ψ (s-1) a).symm.trans
    ((congrArg ψ annihilate).trans ψ.map_zero),fun f hf => ?_⟩
  have same : q f = q a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (show f-a+a ∈ S by simpa using hf)
  change (∑ i, ψ (single i (f i))) = ψ a
  rw [← map_sum,decompose]
  exact congrArg φ same

end
end Question13.Geometry.LinearDescent.Fibres
