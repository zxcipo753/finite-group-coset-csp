/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Invariant submodules of a module with a group action

Three notions for a module `V` over the field with `p` elements on which a group `H` acts: a
submodule preserved by `H`, a maximal proper one, and semisimplicity of a quotient `V / U`, said
without quotient modules.
-/

namespace CosetCSP

section

variable (H : Type) {V : Type} [Group H] {p : ℕ} [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction H V]

/-- The submodule `W` is preserved by the action of `H`. -/
def IsInvariant (W : Submodule (ZMod p) V) : Prop :=
  ∀ (h : H), ∀ w ∈ W, h • w ∈ W

/-- `W` is maximal among the proper submodules preserved by `H`. -/
def IsMaximalInvariant (W : Submodule (ZMod p) V) : Prop :=
  IsInvariant H W ∧ W ≠ ⊤ ∧
    ∀ W' : Submodule (ZMod p) V, IsInvariant H W' → W ≤ W' → W' = W ∨ W' = ⊤

/-- Every invariant submodule above `U` has an invariant complement above `U`: the quotient `V / U`
is a semisimple module for `H`. -/
def IsSemisimpleAbove (U : Submodule (ZMod p) V) : Prop :=
  ∀ W : Submodule (ZMod p) V, IsInvariant H W → U ≤ W →
    ∃ W' : Submodule (ZMod p) V, IsInvariant H W' ∧ U ≤ W' ∧ W ⊓ W' = U ∧ W ⊔ W' = ⊤

end

end CosetCSP
