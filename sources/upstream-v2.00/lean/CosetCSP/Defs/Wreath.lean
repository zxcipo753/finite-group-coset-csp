/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Permutation wreath products

The left wreath product of Section 2: for a group `B` and a permutation group `P` on `Ω`,
`B ≀_Ω P = B^Ω ⋊ P`, where `P` acts on the base group by
`σ (g_ω)_ω σ⁻¹ = (g_{σ⁻¹ ω})_ω`.
-/

namespace CosetCSP

/-- The action of the permutations of `Ω` on the functions `Ω → B` by automorphisms:
`σ` sends `f` to `ω ↦ f (σ⁻¹ ω)`. -/
def permAut (Ω B : Type*) [Group B] : Equiv.Perm Ω →* MulAut (Ω → B) where
  toFun σ :=
    { toFun := fun f ω => f (σ⁻¹ ω)
      invFun := fun f ω => f (σ ω)
      left_inv := fun f => by ext ω; simp
      right_inv := fun f => by ext ω; simp
      map_mul' := fun f g => rfl }
  map_one' := by ext f ω; simp
  map_mul' := fun σ τ => by ext f ω; simp [mul_inv_rev]

/-- The permutation wreath product `B ≀_Ω P = B^Ω ⋊ P` of a group `B` with a group `P` of
permutations of `Ω`. -/
abbrev Wreath (B : Type*) [Group B] {Ω : Type*} (P : Subgroup (Equiv.Perm Ω)) : Type _ :=
  (Ω → B) ⋊[(permAut Ω B).comp P.subtype] P

end CosetCSP
