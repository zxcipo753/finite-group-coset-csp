import LocalConsistency
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace Question13.Coh.Table
noncomputable section
theorem fibreSum {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B)
    (v : A →₀ ℤ) (b : B) :
    (Finsupp.mapDomain f v) b = ∑ a, if f a = b then v a else 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype]
  · simp [Finsupp.single_apply,eq_comm]
  · intro a
    simp

variable {I : Type} [Fintype I] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

def tensor (v : ∀ i, A i →₀ ℤ) : ((i : I) → A i) →₀ ℤ := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun a => ∏ i, v i (a i)

@[simp] theorem tensor_apply (v : ∀ i, A i →₀ ℤ) (a : ∀ i, A i) :
    tensor v a = ∏ i, v i (a i) := rfl

theorem tensorSupport (v : ∀ i, A i →₀ ℤ) {t : ∀ i, A i} (h : t ∈ (tensor v).support)
    (i : I) : t i ∈ (v i).support := by
  classical
  apply Finsupp.mem_support_iff.mpr
  intro eq
  exact Finsupp.mem_support_iff.mp h ((tensor_apply v t).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) eq))

theorem tensorSingle (a : (i : I) → A i) :
    tensor (fun i => Finsupp.single (a i) (1 : ℤ)) = Finsupp.single a 1 := by
  classical
  apply Finsupp.ext
  intro b
  by_cases e : a = b
  · subst b; simp
  · obtain ⟨i,h⟩ := Function.ne_iff.mp e
    rw [tensor_apply]
    have rhs : Finsupp.single a (1 : ℤ) b = 0 := by simp [Finsupp.single_apply, e, Ne.symm e]
    rw [rhs]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Finsupp.single_apply, h, Ne.symm h]

theorem tensorMap (f : (i : I) → A i → B i) (v : ∀ i, A i →₀ ℤ) :
    Finsupp.mapDomain (fun a i => f i (a i)) (tensor v) =
      tensor (fun i => Finsupp.mapDomain (f i) (v i)) := by
  classical
  apply Finsupp.ext
  intro b
  rw [fibreSum,tensor_apply]
  simp_rw [fibreSum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (fun i => f i (a i)) = b
  · simp [h,congrFun h,tensor_apply]
  · rw [if_neg h]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)).symm

theorem tensorMass (v : ∀ i, A i →₀ ℤ)
    (hm : ∀ i, mass (v i) = Finsupp.single () 1) : mass (tensor v) = Finsupp.single () 1 := by
  classical
  apply Finsupp.ext
  intro b
  cases b
  have each (i : I) : ∑ a, v i a = 1 := by
    simpa [mass,fibreSum] using DFunLike.congr_fun (hm i) ()
  simp [mass,fibreSum,← Fintype.prod_sum,each]

end
end Question13.Coh.Table
