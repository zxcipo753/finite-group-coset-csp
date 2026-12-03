/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# The group `L_25` of Theorem 5.3(2)

The module `U` is the tensor square of the deleted permutation module of `A_5` over the field with
three elements: the functions on `Fin 5 × Fin 5` all of whose row sums and column sums vanish. It
lies in the permutation module of dimension `25`, and `L_25` is the semidirect product of `U` with
`A_5 × A_5`.
-/

namespace CosetCSP

/-- The alternating group `A_5`. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

/-- `V_4`, the deleted permutation module of `A_5` over `F_3`: the functions on five points whose
sum vanishes. -/
def deletedPerm : Submodule (ZMod 3) (Fin 5 → ZMod 3) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := fun {v w} hv hw => by
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, v i = 0 from hv, show ∑ i, w i = 0 from hw, add_zero]
  smul_mem' := fun a v hv => by
    change ∑ i, a * v i = 0
    rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero]

/-- `U`: the functions `u : Fin 5 × Fin 5 → F_3` all of whose row sums and column sums vanish. -/
def deletedSquare : Submodule (ZMod 3) (Fin 5 × Fin 5 → ZMod 3) where
  carrier := {u | (∀ i, ∑ j, u (i, j) = 0) ∧ ∀ j, ∑ i, u (i, j) = 0}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => by
    constructor
    · intro i
      simp [Finset.sum_add_distrib, hu.1 i, hv.1 i]
    · intro j
      simp [Finset.sum_add_distrib, hu.2 j, hv.2 j]
  smul_mem' := fun a u hu => by
    constructor
    · intro i
      simp [← Finset.mul_sum, hu.1 i]
    · intro j
      simp [← Finset.mul_sum, hu.2 j]

/-- The action of `g ∈ A_5 × A_5` on `U`: `(g · u)(i, j) = u(g₁⁻¹ i, g₂⁻¹ j)`. -/
def deletedSquareSMul (g : A5 × A5) (u : deletedSquare) : deletedSquare :=
  ⟨fun x => u.1 ((g.1⁻¹ : A5).1 x.1, (g.2⁻¹ : A5).1 x.2), by
    constructor
    · intro i
      exact (Equiv.sum_comp (g.2⁻¹ : A5).1 fun j => u.1 ((g.1⁻¹ : A5).1 i, j)).trans (u.2.1 _)
    · intro j
      exact (Equiv.sum_comp (g.1⁻¹ : A5).1 fun i => u.1 (i, (g.2⁻¹ : A5).1 j)).trans (u.2.2 _)⟩

/-- The action of `A_5 × A_5` on the group `U`, written multiplicatively. -/
def deletedSquareAction : A5 × A5 →* MulAut (Multiplicative deletedSquare) where
  toFun g :=
    { toFun := fun u => Multiplicative.ofAdd (deletedSquareSMul g u.toAdd)
      invFun := fun u => Multiplicative.ofAdd (deletedSquareSMul g⁻¹ u.toAdd)
      left_inv := fun u => by
        refine Multiplicative.toAdd.injective (Subtype.ext (funext fun x => ?_))
        simp [deletedSquareSMul]
      right_inv := fun u => by
        refine Multiplicative.toAdd.injective (Subtype.ext (funext fun x => ?_))
        simp [deletedSquareSMul]
      map_mul' := fun _ _ => rfl }
  map_one' := by
    refine MulEquiv.ext fun u => Multiplicative.toAdd.injective (Subtype.ext (funext fun x => ?_))
    simp [deletedSquareSMul]
  map_mul' := fun g h => by
    refine MulEquiv.ext fun u => Multiplicative.toAdd.injective (Subtype.ext (funext fun x => ?_))
    simp [deletedSquareSMul, mul_inv_rev]

/-- `L_25 = U ⋊ (A_5 × A_5)`. -/
abbrev L25 : Type := Multiplicative deletedSquare ⋊[deletedSquareAction] (A5 × A5)

instance : Finite L25 :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

end CosetCSP
