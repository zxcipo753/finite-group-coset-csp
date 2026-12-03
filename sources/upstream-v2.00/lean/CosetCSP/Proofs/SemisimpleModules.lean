/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib
import CosetCSP.Proofs.SolvableBase

/-!
# Semisimple quotients of finite modules with a group action

Two facts about a finite module `V` over `ZMod p` on which a group `H` acts. If `V` is a sum of
invariant submodules each of which is simple or zero, then every quotient `V / U` by an invariant
submodule is semisimple. If `V / U` is semisimple, then `U` contains every element that lies in
all maximal invariant submodules above `U`.
-/

namespace CosetCSP

namespace SemisimpleAux

section

variable {H V : Type} [Group H] {p : ℕ} [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction H V]

/-- The zero submodule is invariant. -/
theorem isInvariant_bot : IsInvariant H (⊥ : Submodule (ZMod p) V) := by
  intro h w hw
  rw [Submodule.mem_bot] at hw ⊢
  rw [hw, smul_zero]

/-- The intersection of two invariant submodules is invariant. -/
theorem isInvariant_inf {W W' : Submodule (ZMod p) V} (hW : IsInvariant H W)
    (hW' : IsInvariant H W') : IsInvariant H (W ⊓ W') :=
  fun h w hw => ⟨hW h w hw.1, hW' h w hw.2⟩

/-- The sum of two invariant submodules is invariant. -/
theorem isInvariant_sup {W W' : Submodule (ZMod p) V} (hW : IsInvariant H W)
    (hW' : IsInvariant H W') : IsInvariant H (W ⊔ W') := by
  intro h w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  rw [smul_add]
  exact Submodule.add_mem_sup (hW h a ha) (hW' h b hb)

/-- A non-empty set of submodules of a finite module has a maximal element. -/
theorem exists_maximal_mem [Finite V] (S : Set (Submodule (ZMod p) V)) (hS : S.Nonempty) :
    ∃ W ∈ S, ∀ W' ∈ S, ¬ W < W' := by
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun W : Submodule (ZMod p) V => (W : Set V)) SetLike.coe_injective
  exact (wellFounded_gt (α := Submodule (ZMod p) V)).has_min S hS

/-- In a finite module that is a sum of invariant submodules, each simple or zero, every invariant
submodule has an invariant complement. -/
theorem exists_isInvariant_compl [Finite V] {I : Type} (Vi : I → Submodule (ZMod p) V)
    (hinv : ∀ i, IsInvariant H (Vi i))
    (hsimple : ∀ i, ∀ W : Submodule (ZMod p) V, IsInvariant H W → W ≤ Vi i → W = ⊥ ∨ W = Vi i)
    (hsup : ⨆ i, Vi i = ⊤) (W : Submodule (ZMod p) V) (hW : IsInvariant H W) :
    ∃ C : Submodule (ZMod p) V, IsInvariant H C ∧ W ⊓ C = ⊥ ∧ W ⊔ C = ⊤ := by
  obtain ⟨C, ⟨hC, hWC⟩, hmax⟩ := exists_maximal_mem
    {C : Submodule (ZMod p) V | IsInvariant H C ∧ W ⊓ C = ⊥}
    ⟨⊥, isInvariant_bot, inf_bot_eq W⟩
  refine ⟨C, hC, hWC, ?_⟩
  by_contra htop
  obtain ⟨i, hi⟩ : ∃ i, ¬ Vi i ≤ W ⊔ C := by
    by_contra h
    refine htop (top_le_iff.1 ?_)
    rw [← hsup]
    exact iSup_le fun i => not_not.1 fun hi => h ⟨i, hi⟩
  have hbot : (W ⊔ C) ⊓ Vi i = ⊥ := by
    rcases hsimple i _ (isInvariant_inf (isInvariant_sup hW hC) (hinv i)) inf_le_right
      with h | h
    · exact h
    · exact absurd (inf_eq_right.1 h) hi
  have hdisj : W ⊓ (C ⊔ Vi i) = ⊥ :=
    ((disjoint_iff.2 hWC).disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 hbot)).eq_bot
  have hlt : C < C ⊔ Vi i :=
    left_lt_sup.2 fun h => hi (h.trans le_sup_right)
  exact hmax (C ⊔ Vi i) ⟨isInvariant_sup hC (hinv i), hdisj⟩ hlt

end

end SemisimpleAux

theorem isSemisimpleAbove_of_iSup_simple {H V : Type} [Group H] {p : ℕ} [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction H V] [Finite V] {I : Type}
    (Vi : I → Submodule (ZMod p) V) (hinv : ∀ i, IsInvariant H (Vi i))
    (hsimple : ∀ i, ∀ W : Submodule (ZMod p) V, IsInvariant H W → W ≤ Vi i → W = ⊥ ∨ W = Vi i)
    (hsup : ⨆ i, Vi i = ⊤) (U : Submodule (ZMod p) V) (hU : IsInvariant H U) :
    IsSemisimpleAbove H U := by
  intro W hW hUW
  obtain ⟨C, hC, hWC, htop⟩ :=
    SemisimpleAux.exists_isInvariant_compl Vi hinv hsimple hsup W hW
  refine ⟨C ⊔ U, SemisimpleAux.isInvariant_sup hC hU, le_sup_right, ?_, ?_⟩
  · calc W ⊓ (C ⊔ U) = (U ⊔ C) ⊓ W := by rw [inf_comm, sup_comm]
      _ = U ⊔ C ⊓ W := sup_inf_assoc_of_le C hUW
      _ = U := by rw [inf_comm C W, hWC, sup_bot_eq]
  · rw [← sup_assoc, htop, top_sup_eq]

theorem mem_of_forall_isMaximalInvariant {H V : Type} [Group H] {p : ℕ} [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction H V] [Finite V] (U : Submodule (ZMod p) V)
    (hU : IsInvariant H U) (hss : IsSemisimpleAbove H U) (c : V)
    (hc : ∀ W : Submodule (ZMod p) V, IsMaximalInvariant H W → U ≤ W → c ∈ W) : c ∈ U := by
  by_contra hcU
  -- take `W` maximal among the invariant submodules above `U` that avoid `c`
  obtain ⟨W, ⟨hW, hUW, hcW⟩, hmax⟩ := SemisimpleAux.exists_maximal_mem
    {W : Submodule (ZMod p) V | IsInvariant H W ∧ U ≤ W ∧ c ∉ W} ⟨U, hU, le_rfl, hcU⟩
  refine hcW (hc W ⟨hW, fun h => hcW (h ▸ Submodule.mem_top), fun W' hW' hWW' => ?_⟩ hUW)
  by_cases hEq : W' = W
  · exact Or.inl hEq
  right
  have hUW' : U ≤ W' := hUW.trans hWW'
  have hcW' : c ∈ W' := by
    by_contra h
    exact hmax W' ⟨hW', hUW', h⟩ (lt_of_le_of_ne hWW' (Ne.symm hEq))
  obtain ⟨C, hC, -, hinf, htop⟩ := hss W' hW' hUW'
  have hcWC : c ∉ W ⊔ C := by
    intro h
    obtain ⟨w, hw, d, hd, hwd⟩ := Submodule.mem_sup.1 h
    have hdW' : d ∈ W' := by
      have hdc : d = c - w := by rw [← hwd]; abel
      rw [hdc]
      exact W'.sub_mem hcW' (hWW' hw)
    have hdU : d ∈ U := by
      rw [← hinf]
      exact ⟨hdW', hd⟩
    exact hcW (hwd ▸ W.add_mem hw (hUW hdU))
  have hCW : C ≤ W := by
    by_contra h
    exact hmax (W ⊔ C)
      ⟨SemisimpleAux.isInvariant_sup hW hC, hUW.trans le_sup_left, hcWC⟩ (left_lt_sup.2 h)
  have hCU : C = U := by
    rw [← hinf, inf_eq_right.2 (hCW.trans hWW')]
  rw [← htop, hCU, sup_eq_left.2 hUW']

end CosetCSP
