/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Local functions on assignments, and what follows from the constraints locally

`Loc p K d` is the space of `ZMod p`-valued functions on assignments that are sums of functions
of at most `d` variables each. For a system of coset constraints, `Der p T k` is the space spanned
by the functions of at most `k` variables that contain the scope of some constraint and vanish
wherever that constraint holds.
-/

namespace CosetCSP

variable {X : Type*} (p : ℕ) [Fact p.Prime] (K : X → Type*) [∀ x, Group (K x)]

/-- A system of coset constraints, written on global assignments: constraint `c` asks that the
assignment lie in the left coset `point c * sub c`, and `sub c` contains every assignment that is
trivial on the scope of `c`. -/
structure CosetSystem (ι : Type*) (r : ℕ) where
  /-- The variables that constraint `c` looks at. -/
  scope : ι → Finset X
  /-- Each scope has at most `r` variables. -/
  card_scope : ∀ c, (scope c).card ≤ r
  /-- A point of the coset. -/
  point : ι → ∀ x, K x
  /-- The subgroup of the coset. -/
  sub : ι → Subgroup (∀ x, K x)
  /-- The subgroup does not restrict the variables outside the scope. -/
  cyl : ∀ c a, (∀ x ∈ scope c, a x = 1) → a ∈ sub c

variable {K} {ι : Type*} {r : ℕ}

/-- The assignment `σ` satisfies constraint `c`. -/
def CosetSystem.Sat (T : CosetSystem K ι r) (c : ι) (σ : ∀ x, K x) : Prop :=
  (T.point c)⁻¹ * σ ∈ T.sub c

theorem CosetSystem.Sat.mul {T : CosetSystem K ι r} {c : ι} {σ h : ∀ x, K x} (hσ : T.Sat c σ)
    (hh : h ∈ T.sub c) : T.Sat c (σ * h) := by
  unfold CosetSystem.Sat at hσ ⊢
  rw [← mul_assoc]
  exact mul_mem hσ hh

/-- Satisfaction depends only on the scope. -/
theorem CosetSystem.sat_congr (T : CosetSystem K ι r) (c : ι) {σ τ : ∀ x, K x}
    (h : ∀ x ∈ T.scope c, σ x = τ x) : T.Sat c σ ↔ T.Sat c τ := by
  have key : ∀ σ τ : ∀ x, K x, (∀ x ∈ T.scope c, σ x = τ x) → T.Sat c σ → T.Sat c τ := by
    intro σ τ h hσ
    have hmem : σ⁻¹ * τ ∈ T.sub c := T.cyl c _ fun x hx => by simp [h x hx]
    have := hσ.mul hmem
    rwa [mul_inv_cancel_left] at this
  exact ⟨key σ τ h, key τ σ fun x hx => (h x hx).symm⟩

variable (K) in
/-- Sums of functions of at most `d` variables. -/
def Loc (d : ℕ) : Submodule (ZMod p) ((∀ x, K x) → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ U : Finset X, U.card ≤ d ∧ DependsOn f (U : Set X)}

/-- The consequences of single constraints on at most `k` variables. -/
def Der (T : CosetSystem K ι r) (k : ℕ) : Submodule (ZMod p) ((∀ x, K x) → ZMod p) :=
  Submodule.span (ZMod p) {f | ∃ (c : ι) (U : Finset X), T.scope c ⊆ U ∧ U.card ≤ k ∧
    DependsOn f (U : Set X) ∧ ∀ σ, T.Sat c σ → f σ = 0}

variable {p}

theorem mem_loc_of_dependsOn {d : ℕ} {f : (∀ x, K x) → ZMod p} (U : Finset X) (hU : U.card ≤ d)
    (hf : DependsOn f (U : Set X)) : f ∈ Loc p K d :=
  Submodule.subset_span ⟨U, hU, hf⟩

theorem loc_mono {a b : ℕ} (h : a ≤ b) : Loc p K a ≤ Loc p K b :=
  Submodule.span_mono fun _ ⟨U, hU, hf⟩ => ⟨U, hU.trans h, hf⟩

theorem const_mem_loc (a : ZMod p) (d : ℕ) : (fun _ => a : (∀ x, K x) → ZMod p) ∈ Loc p K d :=
  mem_loc_of_dependsOn ∅ (by simp) fun _ _ _ => rfl

theorem one_mem_loc (d : ℕ) : (1 : (∀ x, K x) → ZMod p) ∈ Loc p K d := const_mem_loc 1 d

theorem mul_mem_loc [DecidableEq X] {a b : ℕ} {f g : (∀ x, K x) → ZMod p} (hf : f ∈ Loc p K a)
    (hg : g ∈ Loc p K b) : f * g ∈ Loc p K (a + b) := by
  have h : Loc p K a * Loc p K b ≤ Loc p K (a + b) := by
    unfold Loc
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨f, ⟨U, hU, hf⟩, g, ⟨V, hV, hg⟩, rfl⟩
    refine Submodule.subset_span ⟨U ∪ V, (Finset.card_union_le U V).trans (by omega),
      fun σ τ h => ?_⟩
    simp only [Pi.mul_apply]
    rw [hf fun x hx => h x (by simp [Finset.mem_coe.mp hx]),
      hg fun x hx => h x (by simp [Finset.mem_coe.mp hx])]
  exact h (Submodule.mul_mem_mul hf hg)

theorem pow_mem_loc [DecidableEq X] {a : ℕ} {f : (∀ x, K x) → ZMod p} (hf : f ∈ Loc p K a) :
    ∀ n : ℕ, f ^ n ∈ Loc p K (n * a)
  | 0 => by simpa using one_mem_loc 0
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_loc (pow_mem_loc hf n) hf

theorem prod_mem_loc [DecidableEq X] {β : Type*} (s : Finset β) {b : ℕ}
    (f : β → (∀ x, K x) → ZMod p) (hf : ∀ i ∈ s, f i ∈ Loc p K b) :
    ∏ i ∈ s, f i ∈ Loc p K (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_loc 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact mul_mem_loc (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Applying any function of `ZMod p` to a local function gives a local function. -/
theorem comp_mem_loc [DecidableEq X] {d : ℕ} {α : (∀ x, K x) → ZMod p} (hα : α ∈ Loc p K d)
    (φ : ZMod p → ZMod p) : (fun σ => φ (α σ)) ∈ Loc p K ((p - 1) * d) := by
  have hp : p.Prime := Fact.out
  have hind : ∀ a b : ZMod p, 1 - (a - b) ^ (p - 1) = if a = b then 1 else 0 := by
    intro a b
    split_ifs with h
    · rw [h, sub_self, zero_pow (by have := hp.two_le; omega), sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]
  have e : (fun σ => φ (α σ)) =
      ∑ b : ZMod p, φ b • (1 - (α - fun _ => b) ^ (p - 1)) := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply,
      smul_eq_mul, hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  exact Submodule.sub_mem _ (one_mem_loc _)
    (pow_mem_loc (Submodule.sub_mem _ hα (const_mem_loc b d)) (p - 1))

variable {T : CosetSystem K ι r}

theorem mem_der_of {k : ℕ} {f : (∀ x, K x) → ZMod p} (c : ι) (U : Finset X)
    (hsub : T.scope c ⊆ U) (hU : U.card ≤ k) (hf : DependsOn f (U : Set X))
    (h0 : ∀ σ, T.Sat c σ → f σ = 0) : f ∈ Der p T k :=
  Submodule.subset_span ⟨c, U, hsub, hU, hf, h0⟩

theorem der_mono {a b : ℕ} (h : a ≤ b) : Der p T a ≤ Der p T b :=
  Submodule.span_mono fun _ ⟨c, U, hs, hU, hf, h0⟩ => ⟨c, U, hs, hU.trans h, hf, h0⟩

theorem der_mul_mem [DecidableEq X] {a b : ℕ} {f g : (∀ x, K x) → ZMod p} (hf : f ∈ Der p T a)
    (hg : g ∈ Loc p K b) : f * g ∈ Der p T (a + b) := by
  have h : Der p T a * Loc p K b ≤ Der p T (a + b) := by
    unfold Der Loc
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨f, ⟨c, U, hs, hU, hf, h0⟩, g, ⟨V, hV, hg⟩, rfl⟩
    refine Submodule.subset_span ⟨c, U ∪ V, hs.trans Finset.subset_union_left,
      (Finset.card_union_le U V).trans (by omega), fun σ τ h => ?_, fun σ hσ => ?_⟩
    · simp only [Pi.mul_apply]
      rw [hf fun x hx => h x (by simp [Finset.mem_coe.mp hx]),
        hg fun x hx => h x (by simp [Finset.mem_coe.mp hx])]
    · simp only [Pi.mul_apply, h0 σ hσ, zero_mul]
  exact h (Submodule.mul_mem_mul hf hg)

/-- A local function without constant term of a consequence is a consequence. -/
theorem comp_mem_der [DecidableEq X] {d k : ℕ} {α : (∀ x, K x) → ZMod p} (hα : α ∈ Loc p K d)
    (hαD : α ∈ Der p T k) (φ : ZMod p → ZMod p) (h0 : φ 0 = 0) :
    (fun σ => φ (α σ)) ∈ Der p T (k + (p - 1) * d) := by
  have e : (fun σ => φ (α σ)) = α * fun σ => (fun a => φ a * a⁻¹) (α σ) := by
    funext σ
    by_cases h : α σ = 0
    · simp [h, h0]
    · simp only [Pi.mul_apply]
      rw [mul_comm (φ (α σ)), mul_inv_cancel_left₀ h]
  rw [e]
  exact der_mul_mem hαD (comp_mem_loc hα fun a => φ a * a⁻¹)

theorem prod_sub_prod_mem_der [DecidableEq X] {β : Type*} (s : Finset β) {b k : ℕ}
    (u v : β → (∀ x, K x) → ZMod p) (hu : ∀ i ∈ s, u i ∈ Loc p K b)
    (hv : ∀ i ∈ s, v i ∈ Loc p K b) (huv : ∀ i ∈ s, u i - v i ∈ Der p T k) :
    ∏ i ∈ s, u i - ∏ i ∈ s, v i ∈ Der p T (k + s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have e : ∏ j ∈ insert i s, u j - ∏ j ∈ insert i s, v j =
        (u i - v i) * ∏ j ∈ s, u j + (∏ j ∈ s, u j - ∏ j ∈ s, v j) * v i := by
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      ring
    rw [e, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hus : ∀ j ∈ s, u j ∈ Loc p K b := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    refine Submodule.add_mem _ ?_ ?_
    · exact der_mono (by omega) (der_mul_mem (huv i (Finset.mem_insert_self i s))
        (prod_mem_loc s u hus))
    · exact der_mono (by omega) (der_mul_mem
        (ih hus (fun j hj => hv j (Finset.mem_insert_of_mem hj))
          fun j hj => huv j (Finset.mem_insert_of_mem hj))
        (hv i (Finset.mem_insert_self i s)))

end CosetCSP
