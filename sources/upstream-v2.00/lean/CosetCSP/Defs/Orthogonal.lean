/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Groups of semisimilarities and isometries of forms

For a quadratic form `Q` on a vector space `V` over a field `F`: the group `ΓO(V, Q)` of all
semisimilarities of `Q` and the group `O(V, Q)` of all isometries of `Q`. For a bilinear form `B`:
the group `ΓSp(V, B)` of all its semisimilarities. Also the group `ΓL(V)` of all semilinear
permutations of `V`. All are groups of permutations of `V`.
-/

namespace CosetCSP

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `g` is a semisimilarity of `Q`: `g` is additive, and there are an automorphism `σ` of the field
and a non-zero scalar `μ` with `g (a • v) = σ a • g v` and `Q (g v) = μ * σ (Q v)`. -/
def IsSemisimilarity (Q : QuadraticForm F V) (g : Equiv.Perm V) : Prop :=
  (∀ x y : V, g (x + y) = g x + g y) ∧
    ∃ (σ : F ≃+* F) (μ : Fˣ), (∀ (a : F) (v : V), g (a • v) = σ a • g v) ∧
      ∀ v : V, Q (g v) = μ * σ (Q v)

/-- `ΓO(V, Q)`, the group of all semisimilarities of `Q`. -/
def semisimilarityGroup (Q : QuadraticForm F V) : Subgroup (Equiv.Perm V) where
  carrier := {g | IsSemisimilarity Q g}
  one_mem' := ⟨fun _ _ => rfl, RingEquiv.refl F, 1, fun _ _ => rfl, fun v => by simp⟩
  mul_mem' := by
    rintro g h ⟨hga, σ, μ, hgs, hgQ⟩ ⟨hha, τ, ν, hhs, hhQ⟩
    refine ⟨fun x y => by simp [Equiv.Perm.mul_apply, hha, hga], τ.trans σ,
      μ * Units.map (σ : F →* F) ν, fun a v => by simp [Equiv.Perm.mul_apply, hhs, hgs],
      fun v => ?_⟩
    simp [Equiv.Perm.mul_apply, hgQ, hhQ, mul_assoc]
  inv_mem' := by
    rintro g ⟨hga, σ, μ, hgs, hgQ⟩
    have cancel : ∀ x : V, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
    refine ⟨fun x y => g.injective ?_, σ.symm, (Units.map (σ.symm : F →* F) μ)⁻¹,
      fun a v => g.injective ?_, fun v => ?_⟩
    · rw [hga, cancel, cancel, cancel]
    · rw [hgs, cancel, cancel, σ.apply_symm_apply]
    · have h := congrArg σ.symm (hgQ (g⁻¹ v))
      rw [cancel, map_mul, σ.symm_apply_apply] at h
      rw [h, ← mul_assoc]
      have : ((Units.map (σ.symm : F →* F) μ)⁻¹ : Fˣ).val * σ.symm (μ : F) = 1 :=
        Units.inv_mul (Units.map (σ.symm : F →* F) μ)
      rw [this, one_mul]

/-- `ΓL(V)`, the group of all semilinear permutations of `V`: the additive permutations `g` of `V`
for which there is an automorphism `σ` of the field with `g (a • v) = σ a • g v`. -/
def semilinearGroup (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Subgroup (Equiv.Perm V) where
  carrier := {g | (∀ x y : V, g (x + y) = g x + g y) ∧
    ∃ σ : F ≃+* F, ∀ (a : F) (v : V), g (a • v) = σ a • g v}
  one_mem' := ⟨fun _ _ => rfl, RingEquiv.refl F, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hga, σ, hgs⟩ ⟨hha, τ, hhs⟩
    exact ⟨fun x y => by simp [Equiv.Perm.mul_apply, hha, hga], τ.trans σ,
      fun a v => by simp [Equiv.Perm.mul_apply, hhs, hgs]⟩
  inv_mem' := by
    rintro g ⟨hga, σ, hgs⟩
    have cancel : ∀ x : V, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
    refine ⟨fun x y => g.injective ?_, σ.symm, fun a v => g.injective ?_⟩
    · rw [hga, cancel, cancel, cancel]
    · rw [hgs, cancel, cancel, σ.apply_symm_apply]

/-- `ΓSp(V, B)`, the group of all semisimilarities of a bilinear form `B` (used for a
non-degenerate alternating form): the additive permutations `g` of `V` for which there are an
automorphism `σ` of the field and a non-zero scalar `μ` with `g (a • v) = σ a • g v` and
`B (g u) (g v) = μ * σ (B u v)`. -/
def symplecticSemisimilarityGroup (B : LinearMap.BilinForm F V) : Subgroup (Equiv.Perm V) where
  carrier := {g | (∀ x y : V, g (x + y) = g x + g y) ∧
    ∃ (σ : F ≃+* F) (μ : Fˣ), (∀ (a : F) (v : V), g (a • v) = σ a • g v) ∧
      ∀ u v : V, B (g u) (g v) = μ * σ (B u v)}
  one_mem' := ⟨fun _ _ => rfl, RingEquiv.refl F, 1, fun _ _ => rfl, fun u v => by simp⟩
  mul_mem' := by
    rintro g h ⟨hga, σ, μ, hgs, hgB⟩ ⟨hha, τ, ν, hhs, hhB⟩
    refine ⟨fun x y => by simp [Equiv.Perm.mul_apply, hha, hga], τ.trans σ,
      μ * Units.map (σ : F →* F) ν, fun a v => by simp [Equiv.Perm.mul_apply, hhs, hgs],
      fun u v => ?_⟩
    simp [Equiv.Perm.mul_apply, hgB, hhB, mul_assoc]
  inv_mem' := by
    rintro g ⟨hga, σ, μ, hgs, hgB⟩
    have cancel : ∀ x : V, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
    refine ⟨fun x y => g.injective ?_, σ.symm, (Units.map (σ.symm : F →* F) μ)⁻¹,
      fun a v => g.injective ?_, fun u v => ?_⟩
    · rw [hga, cancel, cancel, cancel]
    · rw [hgs, cancel, cancel, σ.apply_symm_apply]
    · have h := congrArg σ.symm (hgB (g⁻¹ u) (g⁻¹ v))
      rw [cancel, cancel, map_mul, σ.symm_apply_apply] at h
      rw [h, ← mul_assoc]
      have : ((Units.map (σ.symm : F →* F) μ)⁻¹ : Fˣ).val * σ.symm (μ : F) = 1 :=
        Units.inv_mul (Units.map (σ.symm : F →* F) μ)
      rw [this, one_mul]

/-- `O(V, Q)`, the group of all isometries of `Q`: the linear permutations of `V` that preserve
`Q`. -/
def isometryGroup (Q : QuadraticForm F V) : Subgroup (Equiv.Perm V) where
  carrier := {g | (∀ x y : V, g (x + y) = g x + g y) ∧ (∀ (a : F) (v : V), g (a • v) = a • g v) ∧
    ∀ v : V, Q (g v) = Q v}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨hga, hgs, hgQ⟩ ⟨hha, hhs, hhQ⟩
    exact ⟨fun x y => by simp [Equiv.Perm.mul_apply, hha, hga],
      fun a v => by simp [Equiv.Perm.mul_apply, hhs, hgs],
      fun v => by simp [Equiv.Perm.mul_apply, hgQ, hhQ]⟩
  inv_mem' := by
    rintro g ⟨hga, hgs, hgQ⟩
    have cancel : ∀ x : V, g (g⁻¹ x) = x := fun x => g.apply_symm_apply x
    refine ⟨fun x y => g.injective ?_, fun a v => g.injective ?_, fun v => ?_⟩
    · rw [hga, cancel, cancel, cancel]
    · rw [hgs, cancel, cancel]
    · have h := hgQ (g⁻¹ v)
      rw [cancel] at h
      exact h.symm

end CosetCSP
