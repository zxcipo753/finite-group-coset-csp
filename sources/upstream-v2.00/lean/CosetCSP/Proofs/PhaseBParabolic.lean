/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PhaseBLie
import CosetCSP.Defs.Orthogonal

/-!
# The point stabilizers of the orthogonal group of plus type in dimension `16`

In characteristic `2` the group `SL(2, F) ≀ A_5` acts by isometries on the hyperbolic quadratic
space of dimension `16`: five hyperbolic planes carry the five factors, a sixth plane receives the
square roots which the quadratic form forces, and the last two planes are fixed. So every subgroup
of the commutator subgroup of the isometry group which contains the stabilizer of a basis vector
of one of the fixed planes is a Phase-B group.
-/

open scoped commutatorElement MatrixGroups
open Matrix

namespace CosetCSP

namespace ParabolicAux

variable (F : Type) [Field F] [CharP F 2]

/-- The sixteen-dimensional space, in hyperbolic pairs of coordinates. -/
abbrev Space : Type := Fin 8 ⊕ Fin 8 → F

variable {F}

/-- The coefficient of the correction term in the first plane of the sixth pair. -/
def shift (g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) : F :=
  x (.inl 5) +
    ∑ i : Fin 5, ((g i).1 0 0 * (g i).1 1 0 * x (.inl ((s.symm i).castLE (by norm_num))) +
      (g i).1 0 1 * (g i).1 1 1 * x (.inr ((s.symm i).castLE (by norm_num)))) +
    (∑ i : Fin 5, (g i).1 0 1 * (g i).1 1 0) * (x (.inl 5) + x (.inr 5))

/-- The action of the element with base `g` and permutation `s`. -/
def act (g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) : Space F :=
  Sum.elim
    (fun j : Fin 8 =>
      if h : j.val < 5 then
        (g ⟨j, h⟩).1 0 0 ^ 2 * x (.inl ((s.symm ⟨j, h⟩).castLE (by norm_num))) +
          (g ⟨j, h⟩).1 0 1 ^ 2 * x (.inr ((s.symm ⟨j, h⟩).castLE (by norm_num))) +
          (x (.inl 5) + x (.inr 5)) * ((g ⟨j, h⟩).1 0 0 * (g ⟨j, h⟩).1 0 1)
      else if j = 5 then shift g s x else x (.inl j))
    (fun j : Fin 8 =>
      if h : j.val < 5 then
        (g ⟨j, h⟩).1 1 0 ^ 2 * x (.inl ((s.symm ⟨j, h⟩).castLE (by norm_num))) +
          (g ⟨j, h⟩).1 1 1 ^ 2 * x (.inr ((s.symm ⟨j, h⟩).castLE (by norm_num))) +
          (x (.inl 5) + x (.inr 5)) * ((g ⟨j, h⟩).1 1 0 * (g ⟨j, h⟩).1 1 1)
      else if j = 5 then shift g s x + (x (.inl 5) + x (.inr 5)) else x (.inr j))

omit [CharP F 2] in
theorem act_inl_block(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F)
    (i : Fin 5) : act g s x (.inl (i.castLE (by norm_num))) =
      (g i).1 0 0 ^ 2 * x (.inl ((s.symm i).castLE (by norm_num))) +
        (g i).1 0 1 ^ 2 * x (.inr ((s.symm i).castLE (by norm_num))) +
        (x (.inl 5) + x (.inr 5)) * ((g i).1 0 0 * (g i).1 0 1) := by
  have h : (i.castLE (by norm_num : 5 ≤ 8)).val < 5 := i.isLt
  exact dite_eq_left h

omit [CharP F 2] in
theorem act_inr_block(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F)
    (i : Fin 5) : act g s x (.inr (i.castLE (by norm_num))) =
      (g i).1 1 0 ^ 2 * x (.inl ((s.symm i).castLE (by norm_num))) +
        (g i).1 1 1 ^ 2 * x (.inr ((s.symm i).castLE (by norm_num))) +
        (x (.inl 5) + x (.inr 5)) * ((g i).1 1 0 * (g i).1 1 1) := by
  have h : (i.castLE (by norm_num : 5 ≤ 8)).val < 5 := i.isLt
  exact dite_eq_left h

omit [CharP F 2] in
theorem act_inl_five(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) :
    act g s x (.inl 5) = shift g s x := rfl

omit [CharP F 2] in
theorem act_inr_five(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) :
    act g s x (.inr 5) = shift g s x + (x (.inl 5) + x (.inr 5)) := rfl

theorem two_zero : (2 : F) = 0 := CharTwo.two_eq_zero

theorem act_w (g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) :
    act g s x (.inl 5) + act g s x (.inr 5) = x (.inl 5) + x (.inr 5) := by
  rw [act_inl_five, act_inr_five]
  linear_combination (shift g s x) * (two_zero (F := F))

omit [CharP F 2] in
theorem det_one(g : SL(2, F)) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact g.2

omit [CharP F 2] in
theorem mul_entry(g h : SL(2, F)) (a b : Fin 2) :
    (g * h).1 a b = g.1 a 0 * h.1 0 b + g.1 a 1 * h.1 1 b := by
  change (g.1 * h.1) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem act_mul (g h : Fin 5 → SL(2, F)) (s t : Equiv.Perm (Fin 5)) (x : Space F) :
    act g s (act h t x) = act (g * fun i => h (s.symm i)) (s * t) x := by
  have hw := act_w h t x
  have hperm : ∀ i : Fin 5, (s * t).symm i = t.symm (s.symm i) := fun i => rfl
  have hk : ∀ i, (g * fun i => h (s.symm i)) i = g i * h (s.symm i) := fun i => rfl
  have hshift : shift g s (act h t x) = shift (g * fun i => h (s.symm i)) (s * t) x := by
    have e1 : ∀ i : Fin 5,
        (g i).1 0 0 * (g i).1 1 0 * act h t x (.inl ((s.symm i).castLE (by norm_num))) +
          (g i).1 0 1 * (g i).1 1 1 * act h t x (.inr ((s.symm i).castLE (by norm_num))) =
        (((g i * h (s.symm i)).1 0 0 * (g i * h (s.symm i)).1 1 0 *
              x (.inl ((t.symm (s.symm i)).castLE (by norm_num))) +
            (g i * h (s.symm i)).1 0 1 * (g i * h (s.symm i)).1 1 1 *
              x (.inr ((t.symm (s.symm i)).castLE (by norm_num)))) -
          ((h (s.symm i)).1 0 0 * (h (s.symm i)).1 1 0 *
              x (.inl ((t.symm (s.symm i)).castLE (by norm_num))) +
            (h (s.symm i)).1 0 1 * (h (s.symm i)).1 1 1 *
              x (.inr ((t.symm (s.symm i)).castLE (by norm_num))))) +
        (x (.inl 5) + x (.inr 5)) *
          ((g i * h (s.symm i)).1 0 1 * (g i * h (s.symm i)).1 1 0 -
            (g i).1 0 1 * (g i).1 1 0 - (h (s.symm i)).1 0 1 * (h (s.symm i)).1 1 0) := by
      intro i
      rw [act_inl_block, act_inr_block]
      have hg := det_one (g i)
      have hh := det_one (h (s.symm i))
      set j := s.symm i
      have b1 : (g i * h j).1 0 0 * (g i * h j).1 1 0 =
          (h j).1 0 0 * (h j).1 1 0 + ((g i).1 0 0 * (g i).1 1 0 * (h j).1 0 0 ^ 2 +
            (g i).1 0 1 * (g i).1 1 1 * (h j).1 1 0 ^ 2) := by
        simp only [mul_entry]
        linear_combination ((h j).1 0 0 * (h j).1 1 0) * hg +
          ((g i).1 0 1 * (g i).1 1 0 * (h j).1 0 0 * (h j).1 1 0) * (two_zero (F := F))
      have b2 : (g i * h j).1 0 1 * (g i * h j).1 1 1 =
          (h j).1 0 1 * (h j).1 1 1 + ((g i).1 0 0 * (g i).1 1 0 * (h j).1 0 1 ^ 2 +
            (g i).1 0 1 * (g i).1 1 1 * (h j).1 1 1 ^ 2) := by
        simp only [mul_entry]
        linear_combination ((h j).1 0 1 * (h j).1 1 1) * hg +
          ((g i).1 0 1 * (g i).1 1 0 * (h j).1 0 1 * (h j).1 1 1) * (two_zero (F := F))
      have b3 : (g i * h j).1 0 1 * (g i * h j).1 1 0 =
          (g i).1 0 1 * (g i).1 1 0 + (h j).1 0 1 * (h j).1 1 0 +
            ((g i).1 0 0 * (g i).1 1 0 * ((h j).1 0 0 * (h j).1 0 1) +
              (g i).1 0 1 * (g i).1 1 1 * ((h j).1 1 0 * (h j).1 1 1)) := by
        simp only [mul_entry]
        linear_combination ((h j).1 0 1 * (h j).1 1 0) * hg +
          ((g i).1 0 1 * (g i).1 1 0) * hh +
          ((g i).1 0 1 * (g i).1 1 0 * (h j).1 0 1 * (h j).1 1 0) * (two_zero (F := F))
      rw [b1, b2, b3]
      ring
    have e2 : ∑ i : Fin 5, ((h i).1 0 0 * (h i).1 1 0 *
            x (.inl ((t.symm i).castLE (by norm_num))) +
          (h i).1 0 1 * (h i).1 1 1 * x (.inr ((t.symm i).castLE (by norm_num)))) =
        ∑ i : Fin 5, ((h (s.symm i)).1 0 0 * (h (s.symm i)).1 1 0 *
            x (.inl ((t.symm (s.symm i)).castLE (by norm_num))) +
          (h (s.symm i)).1 0 1 * (h (s.symm i)).1 1 1 *
            x (.inr ((t.symm (s.symm i)).castLE (by norm_num)))) :=
      (Equiv.sum_comp s.symm (fun i => (h i).1 0 0 * (h i).1 1 0 *
          x (.inl ((t.symm i).castLE (by norm_num))) +
        (h i).1 0 1 * (h i).1 1 1 * x (.inr ((t.symm i).castLE (by norm_num))))).symm
    have e3 : ∑ i : Fin 5, (h i).1 0 1 * (h i).1 1 0 =
        ∑ i : Fin 5, (h (s.symm i)).1 0 1 * (h (s.symm i)).1 1 0 :=
      (Equiv.sum_comp s.symm (fun i => (h i).1 0 1 * (h i).1 1 0)).symm
    conv_lhs => unfold shift
    rw [hw, act_inl_five, Finset.sum_congr rfl fun i _ => e1 i]
    unfold shift
    simp only [hk, hperm]
    rw [e2, e3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  funext z
  rcases z with j | j
  · by_cases hj : j.val < 5
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
      rw [act_inl_block, act_inl_block, act_inl_block, act_inr_block, hw, hk, hperm]
      have hh := det_one (h (s.symm i))
      set l := s.symm i
      have c1 : (g i * h l).1 0 0 ^ 2 =
          (g i).1 0 0 ^ 2 * (h l).1 0 0 ^ 2 + (g i).1 0 1 ^ 2 * (h l).1 1 0 ^ 2 := by
        rw [mul_entry]
        linear_combination ((g i).1 0 0 * (h l).1 0 0 * (g i).1 0 1 * (h l).1 1 0) *
          (two_zero (F := F))
      have c2 : (g i * h l).1 0 1 ^ 2 =
          (g i).1 0 0 ^ 2 * (h l).1 0 1 ^ 2 + (g i).1 0 1 ^ 2 * (h l).1 1 1 ^ 2 := by
        rw [mul_entry]
        linear_combination ((g i).1 0 0 * (h l).1 0 1 * (g i).1 0 1 * (h l).1 1 1) *
          (two_zero (F := F))
      have c3 : (g i * h l).1 0 0 * (g i * h l).1 0 1 =
          (g i).1 0 0 ^ 2 * ((h l).1 0 0 * (h l).1 0 1) +
            (g i).1 0 1 ^ 2 * ((h l).1 1 0 * (h l).1 1 1) + (g i).1 0 0 * (g i).1 0 1 := by
        simp only [mul_entry]
        linear_combination ((g i).1 0 0 * (g i).1 0 1) * hh +
          ((g i).1 0 0 * (g i).1 0 1 * (h l).1 0 1 * (h l).1 1 0) * (two_zero (F := F))
      rw [c1, c2, c3]
      ring
    · by_cases h5 : j = 5
      · subst h5
        rw [act_inl_five, act_inl_five, hshift]
      · simp [act, hj, h5]
  · by_cases hj : j.val < 5
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
      rw [act_inr_block, act_inr_block, act_inl_block, act_inr_block, hw, hk, hperm]
      have hh := det_one (h (s.symm i))
      set l := s.symm i
      have c1 : (g i * h l).1 1 0 ^ 2 =
          (g i).1 1 0 ^ 2 * (h l).1 0 0 ^ 2 + (g i).1 1 1 ^ 2 * (h l).1 1 0 ^ 2 := by
        rw [mul_entry]
        linear_combination ((g i).1 1 0 * (h l).1 0 0 * (g i).1 1 1 * (h l).1 1 0) *
          (two_zero (F := F))
      have c2 : (g i * h l).1 1 1 ^ 2 =
          (g i).1 1 0 ^ 2 * (h l).1 0 1 ^ 2 + (g i).1 1 1 ^ 2 * (h l).1 1 1 ^ 2 := by
        rw [mul_entry]
        linear_combination ((g i).1 1 0 * (h l).1 0 1 * (g i).1 1 1 * (h l).1 1 1) *
          (two_zero (F := F))
      have c3 : (g i * h l).1 1 0 * (g i * h l).1 1 1 =
          (g i).1 1 0 ^ 2 * ((h l).1 0 0 * (h l).1 0 1) +
            (g i).1 1 1 ^ 2 * ((h l).1 1 0 * (h l).1 1 1) + (g i).1 1 0 * (g i).1 1 1 := by
        simp only [mul_entry]
        linear_combination ((g i).1 1 0 * (g i).1 1 1) * hh +
          ((g i).1 1 0 * (g i).1 1 1 * (h l).1 0 1 * (h l).1 1 0) * (two_zero (F := F))
      rw [c1, c2, c3]
      ring
    · by_cases h5 : j = 5
      · subst h5
        rw [act_inr_five g s, act_inr_five (g * fun i => h (s.symm i)) (s * t), hshift, hw]
      · simp [act, hj, h5]

theorem act_one (x : Space F) : act 1 1 x = x := by
  have hs : shift 1 1 x = x (.inl 5) := by
    simp [shift]
  funext z
  rcases z with j | j
  · by_cases hj : j.val < 5
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
      have h1 : (1 : Equiv.Perm (Fin 5)).symm i = i := rfl
      rw [act_inl_block, h1]
      simp
    · by_cases h5 : j = 5
      · subst h5
        rw [act_inl_five, hs]
      · simp [act, hj, h5]
  · by_cases hj : j.val < 5
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
      have h1 : (1 : Equiv.Perm (Fin 5)).symm i = i := rfl
      rw [act_inr_block, h1]
      simp
    · by_cases h5 : j = 5
      · subst h5
        rw [act_inr_five, hs]
        linear_combination (x (.inl 5)) * (two_zero (F := F))
      · simp [act, hj, h5]

omit [CharP F 2] in
theorem shift_add(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x y : Space F) :
    shift g s (x + y) = shift g s x + shift g s y := by
  simp only [shift, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

omit [CharP F 2] in
theorem shift_smul(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (c : F) (x : Space F) :
    shift g s (c • x) = c * shift g s x := by
  have h : ∀ i : Fin 5,
      (g i).1 0 0 * (g i).1 1 0 * (c * x (.inl ((s.symm i).castLE (by norm_num)))) +
        (g i).1 0 1 * (g i).1 1 1 * (c * x (.inr ((s.symm i).castLE (by norm_num)))) =
      c * ((g i).1 0 0 * (g i).1 1 0 * x (.inl ((s.symm i).castLE (by norm_num))) +
        (g i).1 0 1 * (g i).1 1 1 * x (.inr ((s.symm i).castLE (by norm_num)))) :=
    fun i => by ring
  simp only [shift, Pi.smul_apply, smul_eq_mul, h, ← Finset.mul_sum]
  ring

omit [CharP F 2] in
theorem act_add(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x y : Space F) :
    act g s (x + y) = act g s x + act g s y := by
  funext z
  rcases z with j | j <;> simp only [act, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, shift_add]
  all_goals split_ifs <;> ring

omit [CharP F 2] in
theorem act_smul(g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (c : F) (x : Space F) :
    act g s (c • x) = c • act g s x := by
  funext z
  rcases z with j | j <;>
    simp only [act, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, shift_smul]
  all_goals split_ifs <;> ring

/-- The identity behind the invariance of the form. -/
theorem form_identity (l₁ l₂ l₃ l₄ l₅ m₁ m₂ m₃ m₄ m₅ z w : F) :
    (l₁ ^ 2 + w * l₁ + w ^ 2 * (m₁ ^ 2 + m₁)) + (l₂ ^ 2 + w * l₂ + w ^ 2 * (m₂ ^ 2 + m₂)) +
      (l₃ ^ 2 + w * l₃ + w ^ 2 * (m₃ ^ 2 + m₃)) + (l₄ ^ 2 + w * l₄ + w ^ 2 * (m₄ ^ 2 + m₄)) +
      (l₅ ^ 2 + w * l₅ + w ^ 2 * (m₅ ^ 2 + m₅)) +
      (z + (l₁ + l₂ + l₃ + l₄ + l₅) + (m₁ + m₂ + m₃ + m₄ + m₅) * w) *
        (z + (l₁ + l₂ + l₃ + l₄ + l₅) + (m₁ + m₂ + m₃ + m₄ + m₅) * w + w) =
    z * (z + w) := by
  linear_combination
    (z * (l₁ + l₂ + l₃ + l₄ + l₅) + z * (m₁ + m₂ + m₃ + m₄ + m₅) * w +
      w * (l₁ + l₂ + l₃ + l₄ + l₅) + (m₁ + m₂ + m₃ + m₄ + m₅) * w ^ 2 +
      (l₁ + l₂ + l₃ + l₄ + l₅) ^ 2 -
      (l₁ * l₂ + l₁ * l₃ + l₁ * l₄ + l₁ * l₅ + l₂ * l₃ + l₂ * l₄ + l₂ * l₅ + l₃ * l₄ +
        l₃ * l₅ + l₄ * l₅) +
      (l₁ + l₂ + l₃ + l₄ + l₅) * (m₁ + m₂ + m₃ + m₄ + m₅) * w +
      w ^ 2 * ((m₁ + m₂ + m₃ + m₄ + m₅) ^ 2 -
        (m₁ * m₂ + m₁ * m₃ + m₁ * m₄ + m₁ * m₅ + m₂ * m₃ + m₂ * m₄ + m₂ * m₅ + m₃ * m₄ +
          m₃ * m₅ + m₄ * m₅))) * (two_zero (F := F))

theorem form_act (g : Fin 5 → SL(2, F)) (s : Equiv.Perm (Fin 5)) (x : Space F) :
    ∑ i : Fin 8, act g s x (.inl i) * act g s x (.inr i) =
      ∑ i : Fin 8, x (.inl i) * x (.inr i) := by
  set w : F := x (.inl 5) + x (.inr 5) with hw
  set b : Fin 5 → F := fun i => x (.inl ((s.symm i).castLE (by norm_num))) with hb
  set c : Fin 5 → F := fun i => x (.inr ((s.symm i).castLE (by norm_num))) with hc
  set l : Fin 5 → F := fun i =>
    (g i).1 0 0 * (g i).1 1 0 * b i + (g i).1 0 1 * (g i).1 1 1 * c i with hl
  set m : Fin 5 → F := fun i => (g i).1 0 1 * (g i).1 1 0 with hm
  have block : ∀ i : Fin 5,
      act g s x (.inl (i.castLE (by norm_num))) * act g s x (.inr (i.castLE (by norm_num))) =
        b i * c i + (l i ^ 2 + w * l i + w ^ 2 * (m i ^ 2 + m i)) := by
    intro i
    rw [act_inl_block, act_inr_block]
    have hg := det_one (g i)
    change ((g i).1 0 0 ^ 2 * b i + (g i).1 0 1 ^ 2 * c i + w * ((g i).1 0 0 * (g i).1 0 1)) *
        ((g i).1 1 0 ^ 2 * b i + (g i).1 1 1 ^ 2 * c i + w * ((g i).1 1 0 * (g i).1 1 1)) = _
    simp only [hl, hm]
    linear_combination
      (b i * c i * ((g i).1 0 0 * (g i).1 1 1 - (g i).1 0 1 * (g i).1 1 0 + 1) +
        w * b i * ((g i).1 0 0 * (g i).1 1 0) + w * c i * ((g i).1 0 1 * (g i).1 1 1) +
        w ^ 2 * ((g i).1 0 1 * (g i).1 1 0)) * hg +
      (w * b i * ((g i).1 0 0 * (g i).1 1 0) * ((g i).1 0 1 * (g i).1 1 0) +
        w * c i * ((g i).1 0 1 * (g i).1 1 1) * ((g i).1 0 1 * (g i).1 1 0)) *
          (two_zero (F := F))
  have perm : ∑ i : Fin 5, b i * c i =
      ∑ i : Fin 5, x (.inl (i.castLE (by norm_num))) * x (.inr (i.castLE (by norm_num))) :=
    Equiv.sum_comp s.symm
      (fun i => x (.inl (i.castLE (by norm_num))) * x (.inr (i.castLE (by norm_num))))
  have split : ∀ f : Fin 8 → F, ∑ i, f i =
      (∑ i : Fin 5, f (i.castLE (by norm_num))) + f 5 + f 6 + f 7 := fun f => by
    rw [Fin.sum_univ_eight, Fin.sum_univ_five]
    rfl
  have s5 : shift g s x = x (.inl 5) + (∑ i, l i) + (∑ i, m i) * w := rfl
  have h6 : act g s x (.inl 6) = x (.inl 6) := rfl
  have h6' : act g s x (.inr 6) = x (.inr 6) := rfl
  have h7 : act g s x (.inl 7) = x (.inl 7) := rfl
  have h7' : act g s x (.inr 7) = x (.inr 7) := rfl
  have x5 : x (.inr 5) = x (.inl 5) + w := by
    rw [hw]
    linear_combination -(x (.inl 5)) * (two_zero (F := F))
  rw [show ∑ i : Fin 8, act g s x (.inl i) * act g s x (.inr i) = _ from split _,
    show ∑ i : Fin 8, x (.inl i) * x (.inr i) = _ from split _,
    Finset.sum_congr rfl fun i _ => block i, Finset.sum_add_distrib, perm, h6, h6', h7, h7',
    act_inl_five, act_inr_five, ← hw, s5, x5]
  have key := form_identity (l 0) (l 1) (l 2) (l 3) (l 4) (m 0) (m 1) (m 2) (m 3) (m 4)
    (x (.inl 5)) w
  simp only [Fin.sum_univ_five]
  linear_combination key

variable (Q : QuadraticForm F (Space F)) (hQ : ∀ x, Q x = ∑ i, x (.inl i) * x (.inr i))

/-- The representation of `SL(2, F) ≀ A_5` by isometries. -/
def rep : Wreath SL(2, F) (alternatingGroup (Fin 5)) →* isometryGroup Q where
  toFun v :=
    ⟨{ toFun := act v.left v.right.1
       invFun := act v⁻¹.left v⁻¹.right.1
       left_inv := fun x => by
         rw [act_mul]
         change act (v⁻¹ * v).left (v⁻¹ * v).right.1 x = x
         rw [inv_mul_cancel]
         exact act_one x
       right_inv := fun x => by
         rw [act_mul]
         change act (v * v⁻¹).left (v * v⁻¹).right.1 x = x
         rw [mul_inv_cancel]
         exact act_one x },
      act_add v.left v.right.1, act_smul v.left v.right.1, fun x => by
        change Q (act v.left v.right.1 x) = Q x
        rw [hQ, hQ]
        exact form_act _ _ x⟩
  map_one' := Subtype.ext (Equiv.ext fun x => act_one x)
  map_mul' a b := Subtype.ext (Equiv.ext fun x => (act_mul _ _ _ _ x).symm)

theorem rep_apply (v : Wreath SL(2, F) (alternatingGroup (Fin 5))) (x : Space F) :
    (rep Q hQ v).1 x = act v.left v.right.1 x := rfl

theorem rep_injective : Function.Injective (rep Q hQ) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro v hv
  have hid : ∀ x, act v.left v.right.1 x = x := fun x => by
    rw [← rep_apply Q hQ, MonoidHom.mem_ker.mp hv]
    rfl
  have sq1 : ∀ a : F, a ^ 2 = 1 → a = 1 := fun a ha => by
    have h : (a - 1) ^ 2 = 0 := by
      linear_combination ha + (1 - a) * (two_zero (F := F))
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have sq0 : ∀ a : F, a ^ 2 = 0 → a = 0 := fun a ha => pow_eq_zero_iff two_ne_zero |>.mp ha
  have col : ∀ i k : Fin 5,
      (v.left i).1 0 0 ^ 2 * (if v.right.1.symm i = k then 1 else 0) =
          (if i = k then 1 else 0) ∧
        (v.left i).1 1 0 ^ 2 * (if v.right.1.symm i = k then 1 else 0) = 0 := by
    intro i k
    set x : Space F := Pi.single (.inl (k.castLE (by norm_num))) 1 with hx
    have h5 : x (.inl 5) = 0 := Pi.single_eq_of_ne (fun h => by
      have h1 := congrArg Fin.val (Sum.inl.inj h)
      have h2 := k.isLt
      simp at h1
      omega) _
    have h5' : x (.inr 5) = 0 := Pi.single_eq_of_ne (by simp) _
    have hl : ∀ j : Fin 5, x (.inl (j.castLE (by norm_num))) = if j = k then 1 else 0 := by
      intro j
      by_cases h : j = k
      · rw [ite_eq_left h, h, hx, Pi.single_eq_same]
      · rw [ite_eq_right h]
        exact Pi.single_eq_of_ne (fun e => h (Fin.castLE_injective _ (Sum.inl.inj e))) _
    have hr : ∀ j : Fin 5, x (.inr (j.castLE (by norm_num))) = 0 := fun j =>
      Pi.single_eq_of_ne (by simp) _
    constructor
    · have h := congrFun (hid x) (.inl (i.castLE (by norm_num)))
      rw [act_inl_block, h5, h5', hl, hr, hl] at h
      linear_combination h
    · have h := congrFun (hid x) (.inr (i.castLE (by norm_num)))
      rw [act_inr_block, h5, h5', hl, hr, hr] at h
      linear_combination h
  have hs : ∀ i, v.right.1.symm i = i := by
    intro i
    by_contra hi
    have h1 := (col i (v.right.1.symm i)).1
    have h2 := (col i (v.right.1.symm i)).2
    rw [ite_eq_left rfl, mul_one, ite_eq_right (Ne.symm hi)] at h1
    rw [ite_eq_left rfl, mul_one] at h2
    have hdet := det_one (v.left i)
    rw [sq0 _ h1, sq0 _ h2, zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  have hr : v.right = 1 := Subtype.ext (Equiv.ext fun i => by
    change v.right.1 i = i
    have h := congrArg v.right.1 (hs i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm)
  refine SemidirectProduct.ext (funext fun i => ?_) hr
  have h1 := (col i i).1
  have h2 := (col i i).2
  rw [hs, ite_eq_left rfl, mul_one] at h1
  rw [hs, ite_eq_left rfl, mul_one] at h2
  have e00 : (v.left i).1 0 0 = 1 := sq1 _ h1
  have e10 : (v.left i).1 1 0 = 0 := sq0 _ h2
  have other : (v.left i).1 0 1 = 0 ∧ (v.left i).1 1 1 = 1 := by
    set x : Space F := Pi.single (.inr (i.castLE (by norm_num))) 1 with hx
    have h5 : x (.inl 5) = 0 := Pi.single_eq_of_ne (by simp) _
    have h5' : x (.inr 5) = 0 := Pi.single_eq_of_ne (fun h => by
      have h1 := congrArg Fin.val (Sum.inr.inj h)
      have h2 := i.isLt
      simp at h1
      omega) _
    have hl : x (.inl (i.castLE (by norm_num))) = 0 := Pi.single_eq_of_ne (by simp) _
    have hrr : x (.inr (i.castLE (by norm_num))) = 1 := by rw [hx, Pi.single_eq_same]
    constructor
    · have h := congrFun (hid x) (.inl (i.castLE (by norm_num)))
      rw [act_inl_block, hs, h5, h5', hl, hrr] at h
      refine sq0 _ ?_
      linear_combination h
    · have h := congrFun (hid x) (.inr (i.castLE (by norm_num)))
      rw [act_inr_block, hs, h5, h5', hl, hrr] at h
      refine sq1 _ ?_
      linear_combination h
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change (v.left i).1 a b = (1 : Matrix (Fin 2) (Fin 2) F) a b
  fin_cases a <;> fin_cases b
  · simpa using e00
  · simpa using other.1
  · simpa using e10
  · simpa using other.2

omit [CharP F 2] in
/-- The wreath product `SL(2, F) ≀ A_5` is perfect. -/
theorem perfect_wreath[Finite F] (hF : 3 < Nat.card F) :
    commutator (Wreath SL(2, F) (alternatingGroup (Fin 5))) = ⊤ := by
  set W := Wreath SL(2, F) (alternatingGroup (Fin 5)) with hW
  have push : ∀ (H : Type) [Group H], commutator H = ⊤ → ∀ (f : H →* W) (h : H),
      f h ∈ commutator W := by
    intro H _ hH f h
    have h1 : f h ∈ (commutator H).map f := ⟨h, hH ▸ Subgroup.mem_top h, rfl⟩
    rw [commutator_def, Subgroup.map_commutator] at h1
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top h1
  have hA : commutator (alternatingGroup (Fin 5)) = ⊤ := by
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (commutator (alternatingGroup (Fin 5)))).resolve_left fun h => ?_
    refine PhaseBAux.not_solvable_A5 ?_
    refine (IsSimpleGroup.comm_iff_isSolvable (G := alternatingGroup (Fin 5))).mp fun a b => ?_
    have h1 : ⁅a, b⁆ ∈ commutator (alternatingGroup (Fin 5)) := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right v]
  refine mul_mem ?_ (push _ hA _ v.right)
  change v.left ∈ (commutator W).comap SemidirectProduct.inl
  refine Subgroup.pi_mem_of_mulSingle_mem v.left fun i => ?_
  exact push _ (PhaseBLieAux.perfect_sl2 F hF)
    (SemidirectProduct.inl.comp (MonoidHom.mulSingle (fun _ : Fin 5 => SL(2, F)) i)) (v.left i)

/-- In characteristic `2`, over a field with more than three elements, every subgroup of the
commutator subgroup of the isometry group of the hyperbolic form in dimension `16` which contains
the stabilizer of a basis vector is a Phase-B group. -/
theorem phaseB_stabilizer [Finite F] (hF : 3 < Nat.card F)
    (P : Subgroup (commutator (isometryGroup Q)))
    (hP : ∀ g : commutator (isometryGroup Q),
      (g.1.1 : Equiv.Perm (Space F)) (Pi.single (.inl 6) 1) = Pi.single (.inl 6) 1 → g ∈ P)
    (hQ : ∀ x, Q x = ∑ i, x (.inl i) * x (.inr i)) : IsPhaseB P := by
  have hmem : ∀ v, rep Q hQ v ∈ commutator (isometryGroup Q) := by
    intro v
    have h1 : rep Q hQ v ∈ (commutator (Wreath SL(2, F) (alternatingGroup (Fin 5)))).map
        (rep Q hQ) := ⟨v, (perfect_wreath hF).symm ▸ Subgroup.mem_top v, rfl⟩
    rw [commutator_def, Subgroup.map_commutator] at h1
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top h1
  have hfix : ∀ v : Wreath SL(2, F) (alternatingGroup (Fin 5)),
      act v.left v.right.1 (Pi.single (.inl 6) 1) = Pi.single (.inl 6) 1 := by
    intro v
    set x : Space F := Pi.single (.inl 6) 1 with hx
    have h5 : x (.inl 5) = 0 := Pi.single_eq_of_ne (fun h =>
      absurd (Sum.inl.inj h) (by decide)) _
    have h5' : x (.inr 5) = 0 := Pi.single_eq_of_ne (by simp) _
    have hl : ∀ j : Fin 5, x (.inl (j.castLE (by norm_num))) = 0 := fun j =>
      Pi.single_eq_of_ne (fun h => by
        have h1 := congrArg Fin.val (Sum.inl.inj h)
        have h2 := j.isLt
        simp at h1
        omega) _
    have hr : ∀ j : Fin 5, x (.inr (j.castLE (by norm_num))) = 0 := fun j =>
      Pi.single_eq_of_ne (by simp) _
    have hs : shift v.left v.right.1 x = 0 := by
      simp only [shift, h5, h5', hl, hr, mul_zero, add_zero, Finset.sum_const_zero]
    funext z
    rcases z with j | j
    · by_cases hj : j.val < 5
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
        rw [act_inl_block, h5, h5', hl, hr, hl]
        ring
      · by_cases h5j : j = 5
        · subst h5j
          rw [act_inl_five, hs, h5]
        · simp [act, hj, h5j]
    · by_cases hj : j.val < 5
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castLE (by norm_num) := ⟨⟨j, hj⟩, rfl⟩
        rw [act_inr_block, h5, h5', hl, hr, hr]
        ring
      · by_cases h5j : j = 5
        · subst h5j
          rw [act_inr_five, hs, h5, h5']
          ring
        · simp [act, hj, h5j]
  let ψ : Wreath SL(2, F) (alternatingGroup (Fin 5)) →* P :=
    ((rep Q hQ).codRestrict _ hmem).codRestrict P fun v => hP _ (hfix v)
  have hψ : Function.Injective ψ := fun a b h =>
    rep_injective Q hQ (congrArg (fun p : P => (p.1.1 : isometryGroup Q)) h)
  exact PhaseBLieAux.phaseB_of_injective_wreath F hF ψ hψ

end ParabolicAux

end CosetCSP
