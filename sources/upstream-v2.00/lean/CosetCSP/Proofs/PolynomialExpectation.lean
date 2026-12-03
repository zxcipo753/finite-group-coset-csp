/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Polynomials
import CosetCSP.Proofs.Theorem24

/-! # Polynomial expectations from local functions -/

namespace CosetCSP

/-- A monomial sees only the variables in the projection to its support. -/
private theorem eval_projected_monomial {J : Instance} {p : ℕ} (κ : J.Coordinates p)
    (m : κ.Var →₀ ℕ) (y : J.Assignment) :
    MvPolynomial.eval (κ.point (J.extendOne (J.proj (κ.monomialVars m) y)))
        (MvPolynomial.monomial m 1) = ∏ v ∈ m.support, κ.point y v ^ m v := by
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hx : v.1 ∈ κ.monomialVars m := Finset.mem_image_of_mem Sigma.fst hv
  simp [Instance.Coordinates.point, Instance.extendOne, Instance.proj, hx]

/-- Every vanishing polynomial of bounded group-variable degree has zero affine expectation. -/
theorem thm_2_4_1_expectation_poly_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι]
    (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (F : MvPolynomial κ.Var (ZMod p)), κ.GroupDegreeLE r F →
        (∀ y ∈ J.Sol, MvPolynomial.eval (κ.point y) F = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
          κ.expectation w F = 0 := by
  classical
  obtain ⟨k, hrk, h⟩ := thm_2_4_1_expectation_proved p G hG r hr
  refine ⟨k, hrk, ?_⟩
  intro J hJ hGJ hAr hSol κ F hdeg hzero S w hS hw
  let T (m : F.support) := κ.monomialVars m.val
  let f (m : F.support) (t : J.Local (T m)) :=
    F.coeff m.val * MvPolynomial.eval (κ.point (J.extendOne t)) (MvPolynomial.monomial m.val 1)
  have hf (y : J.Assignment) (hy : y ∈ J.Sol) : ∑ m, f m (J.proj (T m) y) = 0 := by
    rw [← hzero y hy, MvPolynomial.eval_eq]
    simp only [f, T, eval_projected_monomial]
    exact Finset.sum_coe_sort F.support (fun m => F.coeff m *
      ∏ v ∈ m.support, κ.point y v ^ m v)
  have hmean := h J hJ hGJ hAr hSol F.support T f (fun m => hdeg m.val m.property) hf S w hS hw
  rw [← hmean]
  unfold Instance.Coordinates.expectation
  rw [← Finset.sum_coe_sort F.support]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [f, T]
  ring

end CosetCSP
