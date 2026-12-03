/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Examples
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.PGroupOverPhaseB

/-!
# Theorem 5.3(2): factor-commutativity fails in dimension 25

Everything follows from the irreducibility of `U`. One element of the group ring of `A_5` sends a
function `f` with vanishing sum to `f(4)` times the difference of two point functions; applied in
both coordinates it puts such a product of differences into every non-zero invariant submodule, and
these products span `U`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SharpDim25

/-! ## The module -/

/-- The product `(δ_a - δ_b) ⊗ (δ_c - δ_d)`. -/
def rect (a b c d : Fin 5) : deletedSquare :=
  ⟨fun x => ((if x.1 = a then 1 else 0) - (if x.1 = b then 1 else 0)) *
      ((if x.2 = c then 1 else 0) - (if x.2 = d then 1 else 0)), by
    constructor
    · intro i
      have h : ∑ j : Fin 5, ((if j = c then (1 : ZMod 3) else 0) - if j = d then 1 else 0) = 0 := by
        simp [Finset.sum_sub_distrib]
      exact (Finset.mul_sum _ _ _).symm.trans (mul_eq_zero_of_right _ h)
    · intro j
      have h : ∑ i : Fin 5, ((if i = a then (1 : ZMod 3) else 0) - if i = b then 1 else 0) = 0 := by
        simp [Finset.sum_sub_distrib]
      exact (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left h _)⟩

/-- The functions on five points, with values in an abelian group, whose sum vanishes. -/
def zeroSum (M : Type) [AddCommGroup M] : AddSubgroup (Fin 5 → M) where
  carrier := {f | ∑ i, f i = 0}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg => by
    change ∑ i, (f i + g i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, f i = 0 from hf, show ∑ i, g i = 0 from hg, add_zero]
  neg_mem' := fun {f} hf => by
    change ∑ i, -f i = 0
    rw [Finset.sum_neg_distrib, show ∑ i, f i = 0 from hf, neg_zero]

def zeroSumEquiv (M : Type) [AddCommGroup M] : zeroSum M ≃ (Fin 4 → M) where
  toFun f i := f.1 i.castSucc
  invFun v := ⟨Fin.snoc v (-∑ i, v i), by
    change ∑ i : Fin 5, (Fin.snoc v (-∑ i, v i) : Fin 5 → M) i = 0
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact add_neg_cancel _⟩
  left_inv f := by
    have hf : ∑ i, f.1 i = 0 := f.2
    rw [Fin.sum_univ_castSucc] at hf
    refine Subtype.ext (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact (eq_neg_of_add_eq_zero_right hf).symm
    | cast a => simp only [Fin.snoc_castSucc]
  right_inv v := funext fun i => by simp only [Fin.snoc_castSucc]

theorem card_zeroSum (M : Type) [AddCommGroup M] : Nat.card (zeroSum M) = Nat.card M ^ 4 := by
  rw [Nat.card_congr (zeroSumEquiv M), Nat.card_fun, Nat.card_fin]

theorem card_deletedSquare : Nat.card deletedSquare = 3 ^ 16 := by
  have val : ∀ (F : Fin 5 → zeroSum (ZMod 3)) (j : Fin 5),
      ((∑ i, F i : zeroSum (ZMod 3)) : Fin 5 → ZMod 3) j = ∑ i, (F i).1 j := fun F j => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  let e : deletedSquare ≃ zeroSum (zeroSum (ZMod 3)) :=
    { toFun := fun u => ⟨fun i => ⟨fun j => u.1 (i, j), u.2.1 i⟩,
        Subtype.ext (funext fun j => (val _ j).trans (u.2.2 j))⟩
      invFun := fun F => ⟨fun x => (F.1 x.1).1 x.2, fun i => (F.1 i).2, fun j =>
        (val F.1 j).symm.trans (congrFun (congrArg Subtype.val
          (show ∑ i, F.1 i = 0 from F.2)) j)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_zeroSum, card_zeroSum, Nat.card_zmod, ← pow_mul]

/-- The double transpositions fixing the last point, and a three-cycle. -/
def k₁ : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def k₂ : A5 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def k₃ : A5 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def cyc : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The sum over the Klein four-group, followed by `1 - cyc`, on one function. -/
def op (f : Fin 5 → ZMod 3) (i : Fin 5) : ZMod 3 :=
  (f i + f ((k₁⁻¹ : A5).1 i) + f ((k₂⁻¹ : A5).1 i) + f ((k₃⁻¹ : A5).1 i)) -
    (f ((cyc⁻¹ : A5).1 i) + f ((k₁⁻¹ : A5).1 ((cyc⁻¹ : A5).1 i)) +
      f ((k₂⁻¹ : A5).1 ((cyc⁻¹ : A5).1 i)) + f ((k₃⁻¹ : A5).1 ((cyc⁻¹ : A5).1 i)))

theorem op_five : ∀ a b c d e : ZMod 3, a + b + c + d + e = 0 → ∀ i : Fin 5,
    op ![a, b, c, d, e] i = e * ((if i = 0 then 1 else 0) - (if i = 4 then 1 else 0)) := by
  decide

theorem op_eq (f : Fin 5 → ZMod 3) (hf : ∑ i, f i = 0) (i : Fin 5) :
    op f i = f 4 * ((if i = 0 then 1 else 0) - (if i = 4 then 1 else 0)) := by
  have hv : f = ![f 0, f 1, f 2, f 3, f 4] := by
    funext j
    fin_cases j <;> rfl
  rw [Fin.sum_univ_five] at hf
  have h := op_five (f 0) (f 1) (f 2) (f 3) (f 4) hf i
  rwa [← hv] at h

/-- `A_5` moves any two distinct points to any two distinct points. -/
theorem two_transitive : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    ∃ g : A5, g.1 a = c ∧ g.1 b = d := by
  decide

theorem smul_rect (g : A5 × A5) (a b c d : Fin 5) :
    deletedSquareSMul g (rect a b c d) = rect (g.1.1 a) (g.1.1 b) (g.2.1 c) (g.2.1 d) := by
  have h : ∀ (k : A5) (x y : Fin 5), ((k⁻¹ : A5).1 x = y) = (x = k.1 y) := fun k x y =>
    propext (Equiv.symm_apply_eq k.1)
  refine Subtype.ext (funext fun x => ?_)
  simp only [deletedSquareSMul, rect, h]

theorem eq_sum_rect (u : deletedSquare) : u = ∑ x : Fin 5 × Fin 5, u.1 x • rect x.1 4 x.2 4 := by
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨a, b⟩ := y
  have hsum : (∑ x : Fin 5 × Fin 5, u.1 x • rect x.1 4 x.2 4).1 (a, b) =
      ∑ i : Fin 5, ∑ j : Fin 5, u.1 (i, j) *
        (((if a = i then 1 else 0) - (if a = 4 then 1 else 0)) *
          ((if b = j then 1 else 0) - (if b = 4 then 1 else 0))) := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Fintype.sum_prod_type]
    rfl
  rw [hsum]
  have hr : ∀ i, ∑ j, u.1 (i, j) = 0 := u.2.1
  have hc : ∀ j, ∑ i, u.1 (i, j) = 0 := u.2.2
  have inner : ∀ i : Fin 5, ∑ j : Fin 5, u.1 (i, j) *
        (((if a = i then 1 else 0) - (if a = 4 then 1 else 0)) *
          ((if b = j then 1 else 0) - (if b = 4 then 1 else 0))) =
      ((if a = i then 1 else 0) - (if a = 4 then 1 else 0)) * u.1 (i, b) := by
    intro i
    have : ∀ j : Fin 5, u.1 (i, j) *
          (((if a = i then 1 else 0) - (if a = 4 then 1 else 0)) *
            ((if b = j then 1 else 0) - (if b = 4 then 1 else 0))) =
        ((if a = i then 1 else 0) - (if a = 4 then 1 else 0)) *
          ((if b = j then u.1 (i, j) else 0) - u.1 (i, j) * (if b = 4 then 1 else 0)) := by
      intro j
      split_ifs <;> ring
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.sum_mul, hr]
    simp
  rw [Finset.sum_congr rfl fun i _ => inner i]
  simp only [sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  split_ifs
  · rw [hc, sub_zero]
  · simp

theorem irreducible (W : Submodule (ZMod 3) deletedSquare)
    (hW : ∀ g : A5 × A5, ∀ u ∈ W, deletedSquareSMul g u ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff W).mp hne
  -- move a non-zero value to the point `(4, 4)`
  obtain ⟨⟨a, c⟩, hac⟩ : ∃ x, u.1 x ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (Subtype.ext (funext h))
  have move : ∀ a : Fin 5, ∃ g : A5, (g⁻¹ : A5).1 4 = a := by decide
  obtain ⟨g, hg⟩ := move a
  obtain ⟨h, hh⟩ := move c
  set v := deletedSquareSMul (g, h) u with hv
  have hvW : v ∈ W := hW _ _ hu
  have hv44 : v.1 (4, 4) ≠ 0 := by
    change u.1 ((g⁻¹ : A5).1 4, (h⁻¹ : A5).1 4) ≠ 0
    rw [hg, hh]
    exact hac
  -- the operator in the first coordinate, then in the second
  let T₁ : deletedSquare → deletedSquare := fun w =>
    (w + deletedSquareSMul (k₁, 1) w + deletedSquareSMul (k₂, 1) w +
        deletedSquareSMul (k₃, 1) w) -
      deletedSquareSMul (cyc, 1) (w + deletedSquareSMul (k₁, 1) w +
        deletedSquareSMul (k₂, 1) w + deletedSquareSMul (k₃, 1) w)
  let T₂ : deletedSquare → deletedSquare := fun w =>
    (w + deletedSquareSMul (1, k₁) w + deletedSquareSMul (1, k₂) w +
        deletedSquareSMul (1, k₃) w) -
      deletedSquareSMul (1, cyc) (w + deletedSquareSMul (1, k₁) w +
        deletedSquareSMul (1, k₂) w + deletedSquareSMul (1, k₃) w)
  have mem₁ : ∀ w ∈ W, T₁ w ∈ W := fun w hw =>
    have s := add_mem (add_mem (add_mem hw (hW (k₁, 1) w hw)) (hW (k₂, 1) w hw))
      (hW (k₃, 1) w hw)
    sub_mem s (hW (cyc, 1) _ s)
  have mem₂ : ∀ w ∈ W, T₂ w ∈ W := fun w hw =>
    have s := add_mem (add_mem (add_mem hw (hW (1, k₁) w hw)) (hW (1, k₂) w hw))
      (hW (1, k₃) w hw)
    sub_mem s (hW (1, cyc) _ s)
  have val₁ : ∀ (w : deletedSquare) (i j : Fin 5), (T₁ w).1 (i, j) =
      w.1 (4, j) * ((if i = 0 then 1 else 0) - (if i = 4 then 1 else 0)) := fun w i j =>
    op_eq (fun i => w.1 (i, j)) (w.2.2 j) i
  have val₂ : ∀ (w : deletedSquare) (i j : Fin 5), (T₂ w).1 (i, j) =
      w.1 (i, 4) * ((if j = 0 then 1 else 0) - (if j = 4 then 1 else 0)) := fun w i j =>
    op_eq (fun j => w.1 (i, j)) (w.2.1 i) j
  have key : T₂ (T₁ v) = v.1 (4, 4) • rect 0 4 0 4 := by
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨i, j⟩ := x
    rw [val₂, val₁]
    change _ = v.1 (4, 4) * (_ * _)
    ring
  have h0 : rect 0 4 0 4 ∈ W := by
    have h := W.smul_mem (v.1 (4, 4))⁻¹ (mem₂ _ (mem₁ _ hvW))
    rwa [key, smul_smul, inv_mul_cancel₀ hv44, one_smul] at h
  have hrect : ∀ a b : Fin 5, rect a 4 b 4 ∈ W := by
    intro a b
    by_cases ha : a = 4
    · have : rect a 4 b 4 = 0 := Subtype.ext (funext fun x => by simp [rect, ha])
      rw [this]
      exact zero_mem W
    by_cases hb : b = 4
    · have : rect a 4 b 4 = 0 := Subtype.ext (funext fun x => by simp [rect, hb])
      rw [this]
      exact zero_mem W
    obtain ⟨g, hg0, hg4⟩ := two_transitive 0 4 a 4 (by decide) ha
    obtain ⟨h, hh0, hh4⟩ := two_transitive 0 4 b 4 (by decide) hb
    have := hW (g, h) _ h0
    rwa [smul_rect, hg0, hg4, hh0, hh4] at this
  refine eq_top_iff.mpr fun w _ => ?_
  rw [eq_sum_rect w]
  exact sum_mem fun x _ => W.smul_mem _ (hrect _ _)

/-! ## The module is the tensor square of the deleted permutation module -/

/-- The map `v ⊗ w ↦ ((i, j) ↦ v i * w j)`. -/
def tensorMap : TensorProduct (ZMod 3) deletedPerm deletedPerm →ₗ[ZMod 3] deletedSquare :=
  TensorProduct.lift (LinearMap.mk₂ (ZMod 3)
    (fun v w => ⟨fun x => v.1 x.1 * w.1 x.2, fun i =>
        (Finset.mul_sum _ _ _).symm.trans (mul_eq_zero_of_right _ w.2), fun j =>
        (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left v.2 _)⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => mul_left_comm _ _ _)))

/-- `U` is the tensor square of the deleted permutation module, by the evident map. -/
theorem deletedSquare_tensor :
    ∃ e : TensorProduct (ZMod 3) deletedPerm deletedPerm ≃ₗ[ZMod 3] deletedSquare,
      ∀ (v w : deletedPerm) (x : Fin 5 × Fin 5),
        (e (TensorProduct.tmul (ZMod 3) v w)).1 x = v.1 x.1 * w.1 x.2 := by
  let diff (a : Fin 5) : deletedPerm :=
    ⟨fun i => (if i = a then 1 else 0) - (if i = 4 then 1 else 0), by
      change ∑ i : Fin 5, ((if i = a then (1 : ZMod 3) else 0) - if i = 4 then 1 else 0) = 0
      simp [Finset.sum_sub_distrib]⟩
  have hsurj : Function.Surjective tensorMap := by
    intro u
    refine ⟨∑ x : Fin 5 × Fin 5, u.1 x • TensorProduct.tmul (ZMod 3) (diff x.1) (diff x.2), ?_⟩
    rw [map_sum]
    conv_rhs => rw [eq_sum_rect u]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul]
    rfl
  have : Finite (TensorProduct (ZMod 3) deletedPerm deletedPerm) :=
    Module.finite_of_finite (ZMod 3)
  have hrank : Module.finrank (ZMod 3) deletedPerm = 4 := by
    have h : Nat.card deletedPerm = 3 ^ 4 := by
      have h' := card_zeroSum (ZMod 3)
      rw [Nat.card_zmod] at h'
      exact h'
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod] at h
    exact Nat.pow_right_injective (by norm_num) h
  have hcard : Nat.card (TensorProduct (ZMod 3) deletedPerm deletedPerm) =
      Nat.card deletedSquare := by
    rw [card_deletedSquare, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod,
      Module.finrank_tensorProduct, hrank]
  exact ⟨LinearEquiv.ofBijective tensorMap
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩), fun _ _ _ => rfl⟩

/-! ## The group -/

/-- The embedding of `U` into `L_25`. -/
abbrev ι₁ : Multiplicative deletedSquare →* L25 := SemidirectProduct.inl

/-- The projection of `L_25` onto `A_5 × A_5`. -/
abbrev ρ₂ : L25 →* A5 × A5 := SemidirectProduct.rightHom

theorem smul_mul (a b : A5 × A5) (u : deletedSquare) :
    deletedSquareSMul (a * b) u = deletedSquareSMul a (deletedSquareSMul b u) :=
  congrArg (fun φ : MulAut (Multiplicative deletedSquare) => (φ (Multiplicative.ofAdd u)).toAdd)
    (map_mul deletedSquareAction a b)

theorem conj_inl (l : L25) (u : deletedSquare) :
    l * ι₁ (Multiplicative.ofAdd u) * l⁻¹ =
      ι₁ (Multiplicative.ofAdd (deletedSquareSMul l.right u)) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.inv_left,
      mul_one, map_mul, map_inv]
    change l.left * deletedSquareAction l.right (Multiplicative.ofAdd u) *
        (deletedSquareAction l.right)
          (deletedSquareAction l.right⁻¹ l.left⁻¹) =
      deletedSquareAction l.right (Multiplicative.ofAdd u)
    rw [show (deletedSquareAction l.right) (deletedSquareAction l.right⁻¹ l.left⁻¹) = l.left⁻¹ by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]]
    rw [mul_comm l.left, mul_inv_cancel_right]
  · simp

/-- A normal subgroup of `L_25` containing, for every `u`, the element `(g · u) u⁻¹` for all `g` in
a subgroup of `A_5 × A_5` which has a non-trivial element, contains `U`. -/
theorem range_le_of_moves (M : Subgroup L25) [M.Normal] (g₀ : A5 × A5) (u₀ : deletedSquare)
    (hne : deletedSquareSMul g₀ u₀ ≠ u₀) (H : Subgroup (A5 × A5)) [H.Normal] (hg₀ : g₀ ∈ H)
    (hM : ∀ g ∈ H, ∀ u : deletedSquare,
      ι₁ (Multiplicative.ofAdd (deletedSquareSMul g u - u)) ∈ M) : ι₁.range ≤ M := by
  let W : Submodule (ZMod 3) deletedSquare := Submodule.span (ZMod 3)
    {w | ∃ g ∈ H, ∃ u : deletedSquare, w = deletedSquareSMul g u - u}
  have hWM : ∀ w ∈ W, ι₁ (Multiplicative.ofAdd w) ∈ M := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g, hg, u, rfl⟩ := hw
      exact hM g hg u
    | zero => rw [ofAdd_zero, map_one]; exact one_mem M
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul]; exact mul_mem hx hy
    | smul a x _ hx =>
      have : a • x = a.val • x := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
      rw [this, ofAdd_nsmul, map_pow]
      exact pow_mem hx _
  have hinv : ∀ g : A5 × A5, ∀ u ∈ W, deletedSquareSMul g u ∈ W := by
    intro g w hw
    let act : deletedSquare →ₗ[ZMod 3] deletedSquare :=
      { toFun := deletedSquareSMul g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : W ≤ W.comap act := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, hh, u, rfl⟩
      refine Submodule.subset_span ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem inferInstance h hh g,
        deletedSquareSMul g u, ?_⟩
      change act (deletedSquareSMul h u - u) = _
      rw [map_sub]
      change deletedSquareSMul g (deletedSquareSMul h u) - deletedSquareSMul g u = _
      rw [← smul_mul (g * h * g⁻¹), inv_mul_cancel_right, smul_mul]
    exact this hw
  have hW0 : W ≠ ⊥ := fun h => by
    have hmem : deletedSquareSMul g₀ u₀ - u₀ ∈ W := Submodule.subset_span ⟨g₀, hg₀, u₀, rfl⟩
    rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hne hmem
  have htop := irreducible W hinv hW0
  rintro _ ⟨x, rfl⟩
  exact hWM x.toAdd (htop ▸ Submodule.mem_top)

/-- Different points are separated by `U`, so only the identity acts trivially. -/
theorem faithful (g : A5 × A5) (h : ∀ u : deletedSquare, deletedSquareSMul g u = u) : g = 1 := by
  have other : ∀ a b : Fin 5, ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by decide
  have fix : ∀ i j : Fin 5, (g.1⁻¹ : A5).1 i = i ∧ (g.2⁻¹ : A5).1 j = j := by
    intro i j
    obtain ⟨b, hb1, hb2⟩ := other i ((g.1⁻¹ : A5).1 i)
    obtain ⟨d, hd1, hd2⟩ := other j ((g.2⁻¹ : A5).1 j)
    have hval := congrFun (congrArg Subtype.val (h (rect i b j d))) (i, j)
    change (rect i b j d).1 ((g.1⁻¹ : A5).1 i, (g.2⁻¹ : A5).1 j) = (rect i b j d).1 (i, j)
      at hval
    simp only [rect, if_neg hb2.symm, if_neg hd2.symm, if_neg hb1.symm, if_neg hd1.symm, if_true,
      sub_zero, mul_one] at hval
    constructor
    · by_contra hne
      rw [if_neg hne, zero_mul] at hval
      exact zero_ne_one hval
    · by_contra hne
      rw [if_neg hne, mul_zero] at hval
      exact zero_ne_one hval
  have one : ∀ k : A5, (∀ i, (k⁻¹ : A5).1 i = i) → k = 1 := by
    intro k hk
    have : (k⁻¹ : A5) = 1 := Subtype.ext (Equiv.ext hk)
    exact inv_eq_one.mp this
  exact Prod.ext (one _ fun i => (fix i 0).1) (one _ fun j => (fix 0 j).2)

/-- The first and the second factor of `A_5 × A_5`. -/
def F₁ : Subgroup (A5 × A5) := (MonoidHom.inl A5 A5).range

def F₂ : Subgroup (A5 × A5) := (MonoidHom.inr A5 A5).range

instance : F₁.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ g
  exact ⟨g.1 * a * g.1⁻¹, Prod.ext rfl (by simp)⟩

instance : F₂.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ g
  exact ⟨g.2 * a * g.2⁻¹, Prod.ext (by simp) rfl⟩

theorem five : 5 ≤ Nat.card (Fin 5) := by simp

theorem A5_perfect : commutator A5 = ⊤ := commutator_alternatingGroup_eq_top five

theorem F_perfect (f : A5 →* A5 × A5) : ⁅f.range, f.range⁆ = f.range := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, A5_perfect]

theorem F_sup : F₁ ⊔ F₂ = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  have : g = MonoidHom.inl A5 A5 g.1 * MonoidHom.inr A5 A5 g.2 := Prod.ext (by simp) (by simp)
  rw [this]
  exact mul_mem (Subgroup.mem_sup_left ⟨g.1, rfl⟩) (Subgroup.mem_sup_right ⟨g.2, rfl⟩)

theorem moves : deletedSquareSMul (cyc, 1) (rect 0 4 0 4) ≠ rect 0 4 0 4 ∧
    deletedSquareSMul (1, cyc) (rect 0 4 0 4) ≠ rect 0 4 0 4 := by
  constructor
  · intro h
    have := congrFun (congrArg Subtype.val h) (0, 0)
    revert this
    simp only [deletedSquareSMul, rect]
    decide
  · intro h
    have := congrFun (congrArg Subtype.val h) (0, 0)
    revert this
    simp only [deletedSquareSMul, rect]
    decide

/-- The preimage in `L_25` of a factor which moves `U` is perfect. -/
theorem lift_perfect (F : Subgroup (A5 × A5)) [F.Normal] (hF : ⁅F, F⁆ = F) (g₀ : A5 × A5)
    (hg₀ : g₀ ∈ F) (hmove : deletedSquareSMul g₀ (rect 0 4 0 4) ≠ rect 0 4 0 4) :
    ⁅F.comap ρ₂, F.comap ρ₂⁆ = F.comap ρ₂ := by
  refine le_antisymm (Subgroup.commutator_le_self _) ?_
  have hU : ι₁.range ≤ ⁅F.comap ρ₂, F.comap ρ₂⁆ := by
    refine range_le_of_moves _ g₀ _ hmove F hg₀ fun g hg u => ?_
    have h1 : (SemidirectProduct.inr g : L25) ∈ F.comap ρ₂ := by simpa using hg
    have h2 : ι₁ (Multiplicative.ofAdd u) ∈ F.comap ρ₂ := by simp
    have h3 := Subgroup.commutator_mem_commutator h1 h2
    rw [commutatorElement_def, conj_inl] at h3
    rw [sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv]
    simpa using h3
  intro l hl
  have hr : (SemidirectProduct.inr l.right : L25) ∈ ⁅F.comap ρ₂, F.comap ρ₂⁆ := by
    have hle : F.map (SemidirectProduct.inr : A5 × A5 →* L25) ≤ F.comap ρ₂ := by
      rintro _ ⟨g, hg, rfl⟩
      simpa using hg
    have hmem : (SemidirectProduct.inr l.right : L25) ∈
        (⁅F, F⁆).map (SemidirectProduct.inr : A5 × A5 →* L25) := by
      rw [hF]
      exact ⟨l.right, hl, rfl⟩
    rw [Subgroup.map_commutator] at hmem
    exact Subgroup.commutator_mono hle hle hmem
  rw [← SemidirectProduct.inl_left_mul_inr_right l]
  exact mul_mem (hU ⟨_, rfl⟩) hr

theorem commutator_lifts :
    ⁅F₁.comap ρ₂, F₂.comap ρ₂⁆ = ι₁.range := by
  refine le_antisymm ?_ ?_
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    rw [← hx, ← hy]
    exact Prod.ext (by simp) (by simp)
  · refine range_le_of_moves _ (1, cyc) _ moves.2 F₂ ⟨cyc, rfl⟩ fun g hg u => ?_
    have h1 : (SemidirectProduct.inr g : L25) ∈ F₂.comap ρ₂ := by simpa using hg
    have h2 : ι₁ (Multiplicative.ofAdd u) ∈ F₁.comap ρ₂ := by simp
    have h3 := Subgroup.commutator_mem_commutator h1 h2
    rw [commutatorElement_def, conj_inl, Subgroup.commutator_comm] at h3
    rw [sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv]
    simpa using h3

theorem range_inl_ne_bot : ι₁.range ≠ ⊥ := by
  intro h
  have h1 : ι₁ (Multiplicative.ofAdd (rect 0 4 0 4)) ∈ ι₁.range := ⟨_, rfl⟩
  rw [h, Subgroup.mem_bot] at h1
  have h2 : rect 0 4 0 4 = 0 :=
    Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (by rw [h1, ofAdd_zero, map_one]))
  have h3 := congrFun (congrArg Subtype.val h2) (0, 0)
  revert h3
  simp only [rect]
  decide

theorem perfect : commutator L25 = ⊤ := by
  refine eq_top_iff.mpr fun l _ => ?_
  have htop : ⁅(⊤ : Subgroup (A5 × A5)), (⊤ : Subgroup (A5 × A5))⁆ = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc (⊤ : Subgroup (A5 × A5)) = F₁ ⊔ F₂ := F_sup.symm
      _ ≤ ⁅⊤, ⊤⁆ := sup_le
        (by
          unfold F₁
          rw [← F_perfect]
          exact Subgroup.commutator_mono le_top le_top)
        (by
          unfold F₂
          rw [← F_perfect]
          exact Subgroup.commutator_mono le_top le_top)
  have h := lift_perfect ⊤ htop (cyc, 1) trivial moves.1
  rw [Subgroup.comap_top] at h
  rw [commutator_def, h]
  trivial

theorem core_eq_bot : pCore 2 L25 = ⊥ := by
  have : (pCore 2 L25).Normal := inferInstance
  have h2 : IsPGroup 2 (pCore 2 L25) := BlockAux.pCore_isPGroup 2
  have h3 : IsPGroup 3 ι₁.range := by
    intro x
    obtain ⟨u, hu⟩ := x.2
    refine ⟨1, Subtype.ext ?_⟩
    have : u ^ 3 = 1 := by
      refine Multiplicative.toAdd.injective ?_
      change (3 : ℕ) • u.toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
    change (x : L25) ^ 3 ^ 1 = 1
    rw [← hu, pow_one, ← map_pow, this, map_one]
  have hn : ι₁.range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hdis : pCore 2 L25 ⊓ ι₁.range = ⊥ := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact disjoint_iff.mp (IsPGroup.disjoint_of_ne 2 3 (by decide) _ _ h2 h3)
  have hle : pCore 2 L25 ≤ ι₁.range := by
    intro l hl
    have hright : l.right = 1 := by
      refine faithful _ fun u => ?_
      have hc := Subgroup.commute_of_normal_of_disjoint (pCore 2 L25) ι₁.range inferInstance hn
        (disjoint_iff.mpr hdis) l (ι₁ (Multiplicative.ofAdd u)) hl ⟨_, rfl⟩
      have h1 : l * ι₁ (Multiplicative.ofAdd u) * l⁻¹ = ι₁ (Multiplicative.ofAdd u) := by
        rw [hc.eq, mul_inv_cancel_right]
      rw [conj_inl] at h1
      exact Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h1)
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact hright
  rw [← hdis]
  exact (le_inf le_rfl hle).antisymm inf_le_left

/-! ## The simple direct factors -/

theorem A5_center : Subgroup.center A5 = ⊥ := by
  rcases (inferInstance : IsSimpleGroup A5).eq_bot_or_eq_top_of_normal (Subgroup.center A5)
    with h | h
  · exact h
  · exfalso
    have hcomm : commutator A5 = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)
    rw [A5_perfect] at hcomm
    have : Nontrivial A5 := IsSimpleGroup.toNontrivial
    exact top_ne_bot hcomm

theorem isSimple_range (f : A5 →* A5 × A5) (hf : Function.Injective f) : IsSimpleGroup f.range :=
  (MonoidHom.ofInjective hf).symm.isSimpleGroup

theorem minimal_range (f : A5 →* A5 × A5) (hf : Function.Injective f) [f.range.Normal] :
    IsMinimalNormal f.range := by
  have := isSimple_range f hf
  refine ⟨inferInstance, fun h => ?_, fun M hM hle => ?_⟩
  · have : Nontrivial f.range := IsSimpleGroup.toNontrivial
    exact (Subgroup.nontrivial_iff_ne_bot _).mp this h
  · have : (M.subgroupOf f.range).Normal := hM.subgroupOf _
    have hs : IsSimpleGroup f.range := isSimple_range f hf
    rcases hs.eq_bot_or_eq_top_of_normal (M.subgroupOf f.range) with h | h
    · exact Or.inl (by
        rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hle] at h
        exact h)
    · exact Or.inr (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h))

theorem socle_top : socle (A5 × A5) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← F_sup]
  have h1 : IsMinimalNormal F₁ := by
    have : (MonoidHom.inl A5 A5).range.Normal := (inferInstance : F₁.Normal)
    exact minimal_range _ fun a b h => congrArg Prod.fst h
  have h2 : IsMinimalNormal F₂ := by
    have : (MonoidHom.inr A5 A5).range.Normal := (inferInstance : F₂.Normal)
    exact minimal_range _ fun a b h => congrArg Prod.snd h
  exact sup_le (le_iSup (fun N : {N : Subgroup (A5 × A5) // IsMinimalNormal N} => N.1) ⟨F₁, h1⟩)
    (le_iSup (fun N : {N : Subgroup (A5 × A5) // IsMinimalNormal N} => N.1) ⟨F₂, h2⟩)

theorem factors_eq : socleFactors (A5 × A5) = {F₁, F₂} := by
  have s1 : IsSimpleGroup F₁ := isSimple_range _ fun a b h => congrArg Prod.fst h
  have s2 : IsSimpleGroup F₂ := isSimple_range _ fun a b h => congrArg Prod.snd h
  ext E
  constructor
  · rintro ⟨-, hnorm, hsimple⟩
    have hE : E.Normal := ⟨fun e he g => hnorm g (socle_top ▸ Subgroup.mem_top g) e he⟩
    have hne : E ≠ ⊥ := by
      have : Nontrivial E := IsSimpleGroup.toNontrivial
      exact (Subgroup.nontrivial_iff_ne_bot _).mp this
    -- `E` is one of the two factors, or meets both trivially
    have step : ∀ (F : Subgroup (A5 × A5)) [F.Normal] [IsSimpleGroup F], E = F ∨ Disjoint E F := by
      intro F _ _
      have := hE
      rcases hsimple.eq_bot_or_eq_top_of_normal (F.subgroupOf E) with h | h
      · exact Or.inr ((Subgroup.subgroupOf_eq_bot.mp h).symm)
      · have hle : E ≤ F := Subgroup.subgroupOf_eq_top.mp h
        rcases (‹IsSimpleGroup F›).eq_bot_or_eq_top_of_normal (E.subgroupOf F) with h' | h'
        · rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hle] at h'
          exact absurd h' hne
        · exact Or.inl (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h'))
    rcases step F₁ with h1 | h1
    · exact Or.inl h1
    rcases step F₂ with h2 | h2
    · exact Or.inr h2
    exfalso
    refine hne (eq_bot_iff.mpr fun e he => ?_)
    have c1 : ∀ a : A5, Commute e (MonoidHom.inl A5 A5 a) := fun a =>
      Subgroup.commute_of_normal_of_disjoint E F₁ hE inferInstance h1 e _ he ⟨a, rfl⟩
    have c2 : ∀ a : A5, Commute e (MonoidHom.inr A5 A5 a) := fun a =>
      Subgroup.commute_of_normal_of_disjoint E F₂ hE inferInstance h2 e _ he ⟨a, rfl⟩
    have z1 : e.1 ∈ Subgroup.center A5 := Subgroup.mem_center_iff.mpr fun a =>
      (congrArg Prod.fst (c1 a).eq).symm
    have z2 : e.2 ∈ Subgroup.center A5 := Subgroup.mem_center_iff.mpr fun a =>
      (congrArg Prod.snd (c2 a).eq).symm
    rw [A5_center, Subgroup.mem_bot] at z1 z2
    exact Prod.ext z1 z2
  · rintro (rfl | rfl)
    · exact ⟨socle_top ▸ le_top, fun g _ e he => (inferInstance : F₁.Normal).conj_mem e he g, s1⟩
    · exact ⟨socle_top ▸ le_top, fun g _ e he => (inferInstance : F₂.Normal).conj_mem e he g, s2⟩

theorem F_ne : F₁ ≠ F₂ := by
  intro h
  have h1 : MonoidHom.inl A5 A5 cyc ∈ F₂ := h ▸ ⟨cyc, rfl⟩
  obtain ⟨a, ha⟩ := h1
  have : (1 : A5) = cyc := congrArg Prod.fst ha
  exact absurd (congrArg (fun k : A5 => k.1 0) this) (by decide)

theorem radical_eq : solvRadical L25 = ι₁.range := by
  have hker : (ρ₂).ker = ι₁.range := SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have habel : Group.IsSolvable ι₁.range :=
    Group.isSolvable_of_surjective (ι₁.rangeRestrict_surjective)
  have hn : ι₁.range.Normal := hker ▸ inferInstance
  refine le_antisymm ?_ (le_solvRadical _ hn habel)
  rw [← hker]
  intro l hl
  -- the image of the radical is a solvable normal subgroup of `A_5 × A_5`
  have hs := (text_solvRadical_proved L25).1
  let R := (solvRadical L25).map ρ₂
  have hRn : R.Normal := Subgroup.Normal.map inferInstance _ SemidirectProduct.rightHom_surjective
  have hRs : Group.IsSolvable R :=
    Group.isSolvable_of_surjective ((ρ₂).subgroupMap_surjective (solvRadical L25))
  have hRbot : R = ⊥ := by
    have factor : ∀ (f : A5 →* A5 × A5) (pr : A5 × A5 →* A5), (∀ a, pr (f a) = a) →
        Function.Surjective pr → R.map pr = ⊥ := by
      intro _ pr _ hpr
      have : (R.map pr).Normal := hRn.map pr hpr
      rcases (inferInstance : IsSimpleGroup A5).eq_bot_or_eq_top_of_normal (R.map pr) with h | h
      · exact h
      · exfalso
        have htop : Group.IsSolvable (R.map pr) :=
          Group.isSolvable_of_surjective (pr.subgroupMap_surjective R)
        have hA : Group.IsSolvable A5 := by
          have e : R.map pr ≃* A5 := (MulEquiv.subgroupCongr h).trans Subgroup.topEquiv
          exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
        have : Nontrivial A5 := IsSimpleGroup.toNontrivial
        have hlt : ⁅(⊤ : Subgroup A5), ⊤⁆ < ⊤ :=
          Group.IsSolvable.commutator_lt_of_ne_bot top_ne_bot
        exact hlt.ne A5_perfect
    have h1 := factor (MonoidHom.inl A5 A5) (MonoidHom.fst A5 A5) (fun _ => rfl)
      (fun a => ⟨(a, 1), rfl⟩)
    have h2 := factor (MonoidHom.inr A5 A5) (MonoidHom.snd A5 A5) (fun _ => rfl)
      (fun a => ⟨(1, a), rfl⟩)
    refine eq_bot_iff.mpr fun x hx => Prod.ext ?_ ?_
    · have : x.1 ∈ R.map (MonoidHom.fst A5 A5) := ⟨x, hx, rfl⟩
      rwa [h1, Subgroup.mem_bot] at this
    · have : x.2 ∈ R.map (MonoidHom.snd A5 A5) := ⟨x, hx, rfl⟩
      rwa [h2, Subgroup.mem_bot] at this
  have : ρ₂ l ∈ R := ⟨l, hl, rfl⟩
  rwa [hRbot, Subgroup.mem_bot] at this

/-- The quotient of `L_25` by its solvable radical is `A_5 × A_5`. -/
noncomputable def topEquiv : L25 ⧸ solvRadical L25 ≃* A5 × A5 :=
  (QuotientGroup.quotientMulEquivOfEq
      (radical_eq.trans SemidirectProduct.range_inl_eq_ker_rightHom)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (SemidirectProduct.rightHom : L25 →* A5 × A5) SemidirectProduct.rightHom_surjective)

theorem topEquiv_mk (l : L25) :
    topEquiv (QuotientGroup.mk' (solvRadical L25) l) = ρ₂ l :=
  rfl

theorem perfectLift_eq (F : Subgroup (A5 × A5)) (hF : ⁅F.comap ρ₂, F.comap ρ₂⁆ = F.comap ρ₂) :
    perfectLift L25 (F.map topEquiv.symm.toMonoidHom) = F.comap ρ₂ := by
  have hcomap : (F.map topEquiv.symm.toMonoidHom).comap (QuotientGroup.mk' (solvRadical L25)) =
      F.comap ρ₂ := by
    ext l
    constructor
    · rintro ⟨a, ha, h⟩
      have : topEquiv (QuotientGroup.mk' (solvRadical L25) l) = a := by
        rw [← h]
        exact topEquiv.apply_symm_apply a
      rw [topEquiv_mk] at this
      exact Subgroup.mem_comap.mpr (this ▸ ha)
    · intro h
      exact ⟨ρ₂ l, h, topEquiv.symm_apply_eq.mpr (topEquiv_mk l).symm⟩
  have key : ∀ X : Subgroup L25, ⁅X, X⁆ = X → (derivedLimit X).map X.subtype = X := by
    intro X hX
    have htop : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
      refine Subgroup.map_injective (f := X.subtype) X.subtype_injective ?_
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hX]
    have hseries : ∀ n, derivedSeries X n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [derivedSeries_succ, ih, htop]
    have : derivedLimit X = ⊤ := iInf_eq_top.mpr hseries
    rw [this, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  unfold perfectLift
  rw [hcomap]
  exact key _ hF

/-! ## The representation -/

/-- The monomial representation of `C_3 ≀ Q` on the `25` points, over a field of characteristic `2`
with a primitive cube root of unity `ω`. -/
theorem monomial {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5))) :
    ∃ ρ : Wreath (Multiplicative (ZMod 3)) Q →* Matrix.GeneralLinearGroup (Fin 25) K,
      Function.Injective ρ := by
  classical
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h1 : ω ≠ 1 := fun h => by
    rw [h] at hω
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have : (1 : K) = 0 := by linear_combination hω - h2
    exact one_ne_zero this
  let χ : ZMod 3 → K := fun a => ω ^ a.val
  have χ_add : ∀ a b, χ (a + b) = χ a * χ b := by
    intro a b
    simp only [χ]
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have χ_zero : χ 0 = 1 := by simp [χ]
  have χ_one : ∀ a, χ a = 1 → a = 0 := by
    have cases3 : ∀ a : ZMod 3, a = 0 ∨ a.val = 1 ∨ a.val = 2 := by decide
    intro a ha
    rcases cases3 a with h | h | h
    · exact h
    · exact absurd (by simpa [χ, h] using ha) h1
    · refine absurd ?_ h1
      have : ω ^ 2 = 1 := by simpa [χ, h] using ha
      calc ω = ω * ω ^ 2 := by rw [this, mul_one]
        _ = ω ^ 3 := by ring
        _ = 1 := h3
  -- the permutation of the `25` points
  let π : Q → Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun q x => (q.1)⁻¹ x
  let M : Wreath (Multiplicative (ZMod 3)) Q → Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) K :=
    fun l x y => if y = π l.right x then χ (l.left x).toAdd else 0
  have M_one : M 1 = 1 := by
    ext x y
    have hπ : π 1 x = x := rfl
    simp only [M, SemidirectProduct.one_right, SemidirectProduct.one_left, hπ, Matrix.one_apply,
      Pi.one_apply, toAdd_one, χ_zero, eq_comm]
  have M_mul : ∀ a b, M (a * b) = M a * M b := by
    intro a b
    ext x z
    rw [Matrix.mul_apply, Finset.sum_eq_single (π a.right x)]
    · have hπ : π (a * b).right x = π b.right (π a.right x) := rfl
      have hχ : χ ((a * b).left x).toAdd =
          χ (a.left x).toAdd * χ (b.left (π a.right x)).toAdd := χ_add _ _
      simp only [M, if_true, hπ, hχ, mul_ite, mul_zero]
    · intro y _ hy
      simp only [M, if_neg hy, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  let hom : Wreath (Multiplicative (ZMod 3)) Q →* Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) K :=
    { toFun := M, map_one' := M_one, map_mul' := M_mul }
  let re := Matrix.reindexAlgEquiv K K (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin (5 * 5))
  let big : Wreath (Multiplicative (ZMod 3)) Q →* Matrix (Fin 25) (Fin 25) K :=
    re.toRingEquiv.toMonoidHom.comp hom
  refine ⟨big.toHomUnits, (injective_iff_map_eq_one _).mpr fun l hl => ?_⟩
  have hM : M l = 1 := by
    have h : big l = 1 := by
      have := congrArg Units.val hl
      simpa using this
    exact re.injective (h.trans (map_one re).symm)
  have hentry : ∀ x, π l.right x = x ∧ χ (l.left x).toAdd = 1 := by
    intro x
    have h := congrFun (congrFun hM x) (π l.right x)
    simp only [M, if_true] at h
    by_cases hx : x = π l.right x
    · rw [Matrix.one_apply, if_pos hx] at h
      exact ⟨hx.symm, h⟩
    · rw [Matrix.one_apply, if_neg hx] at h
      have : χ (l.left x).toAdd ^ 3 = 1 := by
        simp only [χ]
        rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
      rw [h, zero_pow (by norm_num)] at this
      exact absurd this zero_ne_one
  have hright : l.right = 1 := by
    have h : (l.right.1)⁻¹ = 1 := Equiv.ext fun x => (hentry x).1
    exact Subtype.ext (inv_eq_one.mp h)
  have hleft : l.left = 1 := by
    funext x
    exact Multiplicative.toAdd.injective (χ_one _ (hentry x).2)
  exact SemidirectProduct.ext hleft hright

/-- The action of `A_5 × A_5` on the `25` points. -/
def pairPerm : A5 × A5 →* Equiv.Perm (Fin 5 × Fin 5) where
  toFun g := Equiv.prodCongr g.1.1 g.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem pairPerm_injective : Function.Injective pairPerm := fun g h e => by
  refine Prod.ext (Subtype.ext (Equiv.ext fun i => ?_)) (Subtype.ext (Equiv.ext fun j => ?_))
  · exact congrArg Prod.fst (Equiv.ext_iff.mp e (i, 0))
  · exact congrArg Prod.snd (Equiv.ext_iff.mp e (0, j))

/-- The printed chain `L_25 ≤ C_3 ≀ (A_5 × A_5) ≤ GL(25, K)`, over a field `K` of characteristic `2`
with a primitive cube root of unity. -/
theorem chain {K : Type*} [Field K] [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5)),
      (∃ e : A5 × A5 ≃* Q, ∀ g x, (e g).1 x = (g.1.1 x.1, g.2.1 x.2)) ∧
      (∃ f : L25 →* Wreath (Multiplicative (ZMod 3)) Q, Function.Injective f) ∧
      ∃ h : Wreath (Multiplicative (ZMod 3)) Q →* Matrix.GeneralLinearGroup (Fin 25) K,
        Function.Injective h := by
  let e : A5 × A5 ≃* pairPerm.range := MonoidHom.ofInjective pairPerm_injective
  refine ⟨pairPerm.range, ⟨e, fun g x => rfl⟩, ?_, monomial ω hω _⟩
  let f : L25 →* Wreath (Multiplicative (ZMod 3)) pairPerm.range :=
    { toFun := fun l => ⟨fun x => Multiplicative.ofAdd (l.left.toAdd.1 x), e l.right⟩
      map_one' := SemidirectProduct.ext rfl (map_one e)
      map_mul' := fun a b => SemidirectProduct.ext rfl (map_mul e a.right b.right) }
  refine ⟨f, fun a b hab => ?_⟩
  have h1 := congrArg SemidirectProduct.left hab
  have h2 := congrArg SemidirectProduct.right hab
  refine SemidirectProduct.ext ?_ (e.injective h2)
  refine Multiplicative.toAdd.injective (Subtype.ext (funext fun x => ?_))
  exact congrArg Multiplicative.toAdd (congrFun h1 x)

/-- The algebraic closure of `F_2` has a primitive cube root of unity. -/
theorem exists_cubeRoot_closure : ∃ ω : AlgebraicClosure (ZMod 2), ω ^ 2 + ω + 1 = 0 := by
  have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 :
      Polynomial (AlgebraicClosure (ZMod 2))).degree = 2 := by
    compute_degree!
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (AlgebraicClosure (ZMod 2)))
    (by rw [hd]; decide)
  exact ⟨ω, by simpa using hω⟩

/-- The field with four elements has a primitive cube root of unity. -/
theorem exists_cubeRoot_four : ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  classical
  obtain ⟨ω, h0, h1⟩ : ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · have : x = 1 := by_contra fun hx1 => h ⟨x, hx, hx1⟩
        simp [this]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at this
    omega
  have h3 : ω ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one ω h0
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact ⟨ω, (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)⟩

end SharpDim25

/-- The printed chain of `L_25` is realized over the field with four elements. -/
theorem thm_1_2_3_realized_proved :
    ∃ Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5)),
      (∃ e : A5 × A5 ≃* Q, ∀ g x, (e g).1 x = (g.1.1 x.1, g.2.1 x.2)) ∧
      (∃ f : L25 →* Wreath (Multiplicative (ZMod 3)) Q, Function.Injective f) ∧
      ∃ h : Wreath (Multiplicative (ZMod 3)) Q →*
          Matrix.GeneralLinearGroup (Fin 25) (GaloisField 2 2),
        Function.Injective h :=
  SharpDim25.exists_cubeRoot_four.elim fun ω hω => SharpDim25.chain ω hω

open SharpDim25 PGroupAux in
/-- Theorem 5.3(2). -/
theorem thm_5_3_2_proved :
    Nat.card deletedSquare = 3 ^ 16 ∧
    (∀ W : Submodule (ZMod 3) deletedSquare,
      (∀ g : A5 × A5, ∀ u ∈ W, deletedSquareSMul g u ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∃ Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5)),
      (∃ e : A5 × A5 ≃* Q, ∀ g x, (e g).1 x = (g.1.1 x.1, g.2.1 x.2)) ∧
      (∃ f : L25 →* Wreath (Multiplicative (ZMod 3)) Q, Function.Injective f) ∧
      ∃ h : Wreath (Multiplicative (ZMod 3)) Q →*
          Matrix.GeneralLinearGroup (Fin 25) (AlgebraicClosure (ZMod 2)),
        Function.Injective h) ∧
    commutator L25 = ⊤ ∧
    pCore 2 L25 = ⊥ ∧
    Nat.card (socleFactors (L25 ⧸ solvRadical L25)) = 2 ∧
    (∀ E ∈ socleFactors (L25 ⧸ solvRadical L25), ∀ E' ∈ socleFactors (L25 ⧸ solvRadical L25),
      E ≠ E' → ⁅perfectLift L25 E, perfectLift L25 E'⁆ =
        (SemidirectProduct.inl : Multiplicative deletedSquare →* L25).range) ∧
    ¬ FactorCommutativity L25 (pCore 2 L25) := by
  -- the factors of the quotient by the radical
  let img (F : Subgroup (A5 × A5)) : Subgroup (L25 ⧸ solvRadical L25) :=
    F.map topEquiv.symm.toMonoidHom
  have hmem : ∀ E, E ∈ socleFactors (L25 ⧸ solvRadical L25) ↔ E = img F₁ ∨ E = img F₂ := by
    intro E
    constructor
    · intro hE
      have h := socleFactors_map topEquiv hE
      rw [factors_eq] at h
      have back : E = img (E.map topEquiv.toMonoidHom) := by
        have : topEquiv.symm.toMonoidHom.comp topEquiv.toMonoidHom =
            MonoidHom.id (L25 ⧸ solvRadical L25) := MonoidHom.ext topEquiv.symm_apply_apply
        simp only [img, Subgroup.map_map, this, Subgroup.map_id]
      rcases h with h | h
      · exact Or.inl (back.trans (congrArg img h))
      · exact Or.inr (back.trans (congrArg img h))
    · rintro (rfl | rfl)
      · exact socleFactors_map topEquiv.symm (by rw [factors_eq]; exact Or.inl rfl)
      · exact socleFactors_map topEquiv.symm (by rw [factors_eq]; exact Or.inr rfl)
  have hne : img F₁ ≠ img F₂ := fun h =>
    F_ne (Subgroup.map_injective (f := topEquiv.symm.toMonoidHom) topEquiv.symm.injective h)
  have hl1 : perfectLift L25 (img F₁) = F₁.comap SemidirectProduct.rightHom :=
    perfectLift_eq F₁ (lift_perfect F₁ (F_perfect _) (cyc, 1) ⟨cyc, rfl⟩ moves.1)
  have hl2 : perfectLift L25 (img F₂) = F₂.comap SemidirectProduct.rightHom :=
    perfectLift_eq F₂ (lift_perfect F₂ (F_perfect _) (1, cyc) ⟨cyc, rfl⟩ moves.2)
  have hcomm : ∀ E ∈ socleFactors (L25 ⧸ solvRadical L25),
      ∀ E' ∈ socleFactors (L25 ⧸ solvRadical L25), E ≠ E' →
      ⁅perfectLift L25 E, perfectLift L25 E'⁆ =
        (SemidirectProduct.inl : Multiplicative deletedSquare →* L25).range := by
    intro E hE E' hE' hEE
    rcases (hmem E).mp hE with rfl | rfl <;> rcases (hmem E').mp hE' with rfl | rfl
    · exact absurd rfl hEE
    · rw [hl1, hl2, commutator_lifts]
    · rw [hl1, hl2, Subgroup.commutator_comm, commutator_lifts]
    · exact absurd rfl hEE
  refine ⟨card_deletedSquare, fun W hW => ?_,
    exists_cubeRoot_closure.elim fun ω hω => chain ω hω, perfect, core_eq_bot, ?_, hcomm,
    fun hfc => ?_⟩
  · by_cases h : W = ⊥
    · exact Or.inl h
    · exact Or.inr (irreducible W hW h)
  · have : socleFactors (L25 ⧸ solvRadical L25) = {img F₁, img F₂} := Set.ext hmem
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair hne]
  · have h1 := (hmem (img F₁)).mpr (Or.inl rfl)
    have h2 := (hmem (img F₂)).mpr (Or.inr rfl)
    have h := hfc _ h1 _ h2 hne
    rw [hcomm _ h1 _ h2 hne, core_eq_bot] at h
    exact range_inl_ne_bot (le_bot_iff.mp h)

end CosetCSP
