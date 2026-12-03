/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-! # Left commutators and left-kernel coordinates -/

open scoped commutatorElement

namespace CosetCSP

variable {K : Type*} [Group K]

/-- Product rule for the left commutator. -/
theorem conv_commutator_mul_proved (a b c : K) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
  simp [commutatorElement_def, mul_assoc]

/-- Effect of a left shift of the second argument. -/
theorem conv_commutator_shift_proved (a h z : K) :
    ⁅a, z * h⁆ = (a * z * a⁻¹) * (⁅a, h⁆ * z * ⁅a, h⁆⁻¹)⁻¹ * ⁅a, h⁆ := by
  simp [commutatorElement_def, mul_assoc]

/-- Effect of simultaneous left shifts of both arguments. -/
theorem conv_commutator_shift_both_proved (a h zₐ z : K) :
    ⁅zₐ * a, z * h⁆ = zₐ * (a * z * a⁻¹) * ((a * h * a⁻¹) * zₐ * (a * h * a⁻¹)⁻¹)⁻¹ *
      (⁅a, h⁆ * z * ⁅a, h⁆⁻¹)⁻¹ * ⁅a, h⁆ := by
  simp [commutatorElement_def, mul_assoc]

private theorem conj_eq_self {Z : Subgroup K} {g z : K}
    (hg : g ∈ Subgroup.centralizer (Z : Set K)) (hz : z ∈ Z) : g * z * g⁻¹ = z := by
  rw [← Subgroup.mem_centralizer_iff.mp hg z hz, mul_inv_cancel_right]

/-- The commutator acts trivially on the abelian kernel when the second entry centralizes it,
in particular when that entry belongs to the kernel. -/
theorem conv_commutator_centralizing_proved (Z : Subgroup K) [Z.Normal] [IsMulCommutative Z]
    (a h : K) :
    (⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K) → ∀ z ∈ Z,
      ⁅a, z * h⁆ = (a * z * a⁻¹) * z⁻¹ * ⁅a, h⁆) ∧
    (h ∈ Subgroup.centralizer (Z : Set K) → ⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K)) ∧
    (h ∈ Z → ⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K)) := by
  let C := Subgroup.centralizer (Z : Set K)
  have central (hh : h ∈ C) : ⁅a, h⁆ ∈ C :=
    C.mul_mem ((inferInstance : C.Normal).conj_mem h hh a) (C.inv_mem hh)
  exact ⟨fun hc z hz => by rw [conv_commutator_shift_proved, conj_eq_self hc hz],
    central, fun hh => central (Z.le_centralizer hh)⟩

/-- When the second entry centralizes the kernel, its conjugate does too and the shift of
the first entry disappears from the commutator. -/
theorem conv_commutator_no_leakage_proved (Z : Subgroup K) [Z.Normal] [IsMulCommutative Z]
    (a h : K) (hh : h ∈ Subgroup.centralizer (Z : Set K)) :
    a * h * a⁻¹ ∈ Subgroup.centralizer (Z : Set K) ∧ ∀ zₐ ∈ Z, ∀ z ∈ Z,
      ⁅zₐ * a, z * h⁆ = (a * z * a⁻¹) * z⁻¹ * ⁅a, h⁆ := by
  have hconj := (inferInstance : (Subgroup.centralizer (Z : Set K)).Normal).conj_mem h hh a
  have hc := (conv_commutator_centralizing_proved Z a h).2.1 hh
  refine ⟨hconj, fun zₐ hₐ z hz => ?_⟩
  have hz' := (inferInstance : Z.Normal).conj_mem z hz a
  rw [conv_commutator_shift_both_proved, conj_eq_self hconj hₐ, conj_eq_self hc hz]
  rw [Subgroup.mem_centralizer_iff.mp (Z.le_centralizer hz') zₐ hₐ, mul_inv_cancel_right]

variable {Q : Type*} [Group Q]

/-- Left-kernel normal form relative to a section. -/
theorem conv_normal_form_proved (π : K →* Q) (σ : Q → K) (hσ : Function.RightInverse σ π)
    (y : K) : ∃! z : π.ker, y = z.val * σ (π y) := by
  have hk : y * (σ (π y))⁻¹ ∈ π.ker := by
    change π _ = 1
    rw [map_mul, map_inv, hσ, mul_inv_cancel]
  refine ⟨⟨_, hk⟩, by simp, fun z hz => Subtype.ext ?_⟩
  exact (eq_mul_inv_iff_mul_eq.mpr hz.symm)

/-- Conjugation by section representatives defines a left action on an abelian kernel. -/
theorem conv_left_action_proved (π : K →* Q) [IsMulCommutative π.ker] (σ : Q → K)
    (hσ : Function.RightInverse σ π) (q q' : Q) (z : K) (hz : z ∈ π.ker) :
    σ q * z * (σ q)⁻¹ ∈ π.ker ∧ σ 1 * z * (σ 1)⁻¹ = z ∧
      σ (q * q') * z * (σ (q * q'))⁻¹ = σ q * (σ q' * z * (σ q')⁻¹) * (σ q)⁻¹ := by
  have h₁ : σ 1 ∈ π.ker := hσ 1
  let d := (σ q * σ q')⁻¹ * σ (q * q')
  have hd : d ∈ π.ker := by
    change π ((σ q * σ q')⁻¹ * σ (q * q')) = 1
    rw [map_mul, map_inv, map_mul, hσ, hσ, hσ, inv_mul_cancel]
  have hs : σ (q * q') = (σ q * σ q') * d := (mul_inv_cancel_left _ _).symm
  refine ⟨(inferInstance : π.ker.Normal).conj_mem z hz _,
    conj_eq_self (π.ker.le_centralizer h₁) hz, ?_⟩
  calc
    _ = (σ q * σ q') * (d * z * d⁻¹) * (σ q * σ q')⁻¹ := by rw [hs]; group
    _ = _ := by rw [conj_eq_self (π.ker.le_centralizer hd) hz]; group

end CosetCSP
