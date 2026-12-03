/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LocalFunctions

/-!
# Products of powers in a finite `p`-group are local in the exponents

For elements `g i` of a finite `p`-group and local exponent functions `α i`, the indicator of the
value of `∏ i, g i ^ α i` is again local, with a bound that does not depend on the number of
factors. The reason is that long products of difference operators vanish.
-/

namespace CosetCSP

section Difference

variable (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]

/-- Right translation on functions. -/
def shiftOp (g : G) : Module.End (ZMod p) (G → ZMod p) := LinearMap.funLeft (ZMod p) (ZMod p) (· * g)

/-- The difference operator of `g`. -/
def diffOp (g : G) : Module.End (ZMod p) (G → ZMod p) := shiftOp p g - 1

variable {p}

@[simp] theorem shiftOp_apply (g : G) (f : G → ZMod p) (x : G) : shiftOp p g f x = f (x * g) := rfl

theorem diffOp_apply (g : G) (f : G → ZMod p) (x : G) : diffOp p g f x = f (x * g) - f x := rfl

theorem shiftOp_one : shiftOp p (1 : G) = 1 := by
  ext f x
  simp

theorem shiftOp_mul (g h : G) : shiftOp p (g * h) = shiftOp p g * shiftOp p h := by
  ext f x
  simp [Module.End.mul_apply, mul_assoc]

theorem shiftOp_pow (g : G) (n : ℕ) : shiftOp p (g ^ n) = shiftOp p g ^ n := by
  induction n with
  | zero => simp [shiftOp_one]
  | succ n ih => rw [pow_succ, pow_succ, shiftOp_mul, ih]

variable (p) in
/-- The span of the images of all products of `m` difference operators. -/
def diffFil (G : Type*) [Group G] (m : ℕ) : Submodule (ZMod p) (G → ZMod p) :=
  Submodule.span (ZMod p)
    {w | ∃ l : List G, l.length = m ∧ ∃ f : G → ZMod p, w = (l.map (diffOp p)).prod f}

theorem diffFil_succ_le (m : ℕ) : diffFil p G (m + 1) ≤ diffFil p G m := by
  rw [diffFil, Submodule.span_le]
  rintro _ ⟨l, hl, f, rfl⟩
  have hne : l ≠ [] := by
    intro h
    simp [h] at hl
  refine Submodule.subset_span ⟨l.dropLast, by simp [hl], diffOp p (l.getLast hne) f, ?_⟩
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.map_append, List.prod_append]
  simp [Module.End.mul_apply]

theorem diffOp_mem_diffFil (g : G) {m : ℕ} {w : G → ZMod p} (hw : w ∈ diffFil p G m) :
    diffOp p g w ∈ diffFil p G (m + 1) := by
  have h : diffFil p G m ≤ (diffFil p G (m + 1)).comap (diffOp p g) := by
    rw [diffFil, Submodule.span_le]
    rintro _ ⟨l, hl, f, rfl⟩
    refine Submodule.subset_span ⟨g :: l, by simp [hl], f, ?_⟩
    simp [Module.End.mul_apply]
  exact h hw

theorem diffOp_pow_mem_diffFil (g : G) {m : ℕ} {w : G → ZMod p} (hw : w ∈ diffFil p G m)
    (n : ℕ) : (diffOp p g ^ n) w ∈ diffFil p G (m + n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact diffOp_mem_diffFil g ih

theorem diffFil_antitone : Antitone (diffFil p G) :=
  antitone_nat_of_succ_le diffFil_succ_le

end Difference

section Nilpotent

variable (p : ℕ) [Fact p.Prime]

/-- In a finite `p`-group of order dividing `n`, every product of `n` difference operators
vanishes. -/
theorem prod_diffOp_eq_zero : ∀ (e : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G = p ^ e →
    ∀ l : List G, p ^ e ≤ l.length → (l.map (diffOp p)).prod = 0 := by
  intro e
  induction e with
  | zero =>
    intro G _ _ hG l hl
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hG)).1
    cases l with
    | nil => simp at hl
    | cons g l =>
      have : diffOp p g = 0 := by
        ext f x
        simp [diffOp_apply, Subsingleton.elim (x * g) x]
      simp [this]
  | succ e ih =>
    intro G _ _ hG l hl
    have hp : p.Prime := Fact.out
    have hpG : IsPGroup p G := IsPGroup.of_card hG
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hG]; exact Nat.one_lt_pow (by omega) hp.one_lt)
    have := hpG.center_nontrivial
    obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp (hpG.to_subgroup (Subgroup.center G))
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, pow_zero] at hc
      exact (Finite.one_lt_card (α := Subgroup.center G)).ne' hc
    have hdvd : p ∣ Nat.card (Subgroup.center G) := hc ▸ dvd_pow_self p hc0
    obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' p hdvd
    set z : G := (z0 : G) with hz
    have hzord : orderOf z = p := by rw [hz, Subgroup.orderOf_coe, hz0]
    have hzc : ∀ g : G, g * z = z * g := fun g => Subgroup.mem_center_iff.mp z0.2 g
    have hN : (Subgroup.zpowers z).Normal := by
      refine ⟨fun a ha g => ?_⟩
      have hac : g * a = a * g := by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
        exact (show Commute g z from hzc g).zpow_right k
      rwa [hac, mul_inv_cancel_right]
    have hcardQ : Nat.card (G ⧸ Subgroup.zpowers z) = p ^ e := by
      have h := (Subgroup.zpowers z).card_mul_index
      rw [Nat.card_zpowers, hzord, hG, pow_succ'] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    set π := QuotientGroup.mk' (Subgroup.zpowers z) with hπ
    -- on functions pulled back from the quotient, long products vanish by induction
    have hpull : ∀ (m : List G) (f : G ⧸ Subgroup.zpowers z → ZMod p),
        (m.map (diffOp p)).prod (f ∘ π) = ((m.map π).map (diffOp p)).prod f ∘ π := by
      intro m f
      induction m with
      | nil => rfl
      | cons g m ihm =>
        simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ihm]
        funext x
        simp [diffOp_apply, map_mul]
    have hcomm : ∀ m : List G, Commute (diffOp p z) (m.map (diffOp p)).prod := by
      intro m
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
      have h : Commute (shiftOp p z) (shiftOp p g) := by
        unfold Commute SemiconjBy
        rw [← shiftOp_mul, ← shiftOp_mul, hzc]
      exact ((h.sub_right (Commute.one_right _)).sub_left (Commute.one_left _))
    have hzp : diffOp p z ^ p = 0 := by
      have : CharP (Module.End (ZMod p) (G → ZMod p)) p := by
        have : Nontrivial (G → ZMod p) := inferInstance
        exact charP_of_injective_algebraMap
          (FaithfulSMul.algebraMap_injective (ZMod p) (Module.End (ZMod p) (G → ZMod p))) p
      have h1 : z ^ p = 1 := by
        have h := pow_orderOf_eq_one z
        rwa [hzord] at h
      rw [diffOp, sub_pow_char_of_commute p (Commute.one_right _), ← shiftOp_pow, one_pow,
        h1, shiftOp_one, sub_self]
    -- a block of `p ^ e` operators lowers the `Δ_z`-degree by one
    have hblock : ∀ m : List G, m.length = p ^ e → ∀ (j : ℕ) (f : G → ZMod p),
        (diffOp p z ^ (j + 1)) f = 0 → (diffOp p z ^ j) ((m.map (diffOp p)).prod f) = 0 := by
      intro m hm j f hf
      set w := (diffOp p z ^ j) f with hw
      have hinv : ∀ x, w (x * z) = w x := by
        intro x
        have h : diffOp p z w = 0 := by
          rw [hw, ← Module.End.mul_apply, ← pow_succ']
          exact hf
        exact sub_eq_zero.mp (congrFun h x)
      have hinvk : ∀ (x : G) (a : G), a ∈ Subgroup.zpowers z → w (x * a) = w x := by
        intro x a ha
        obtain ⟨k, rfl⟩ := (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers.mpr ha
        clear ha
        change w (x * z ^ k) = w x
        induction k generalizing x with
        | zero => simp
        | succ k ihk => rw [pow_succ', ← mul_assoc, ihk, hinv]
      have hfac : ∃ f' : G ⧸ Subgroup.zpowers z → ZMod p, w = f' ∘ π := by
        refine ⟨fun y => w y.out, funext fun x => ?_⟩
        obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers z) x
        change w x = w (QuotientGroup.mk x : G ⧸ Subgroup.zpowers z).out
        rw [ha, hinvk x a a.2]
      obtain ⟨f', hf'⟩ := hfac
      have h0 : (m.map (diffOp p)).prod w = 0 := by
        rw [hf', hpull, ih (G ⧸ Subgroup.zpowers z) hcardQ (m.map π) (by simp [hm])]
        rfl
      rw [← Module.End.mul_apply, ((hcomm m).pow_left j).eq, Module.End.mul_apply]
      exact h0
    -- iterate over `p` blocks
    have hiter : ∀ (j : ℕ) (m : List G), m.length = j * p ^ e → ∀ f : G → ZMod p,
        (diffOp p z ^ j) f = 0 → (m.map (diffOp p)).prod f = 0 := by
      intro j
      induction j with
      | zero =>
        intro m hm f hf
        rw [pow_zero, Module.End.one_apply] at hf
        rw [hf, map_zero]
      | succ j ihj =>
        intro m hm f hf
        have hlen : (m.drop (j * p ^ e)).length = p ^ e := by
          rw [List.length_drop, hm, Nat.succ_mul]
          omega
        rw [← List.take_append_drop (j * p ^ e) m, List.map_append, List.prod_append,
          Module.End.mul_apply]
        refine ihj _ ?_ _ (hblock _ hlen j f hf)
        rw [List.length_take, hm, Nat.succ_mul]
        omega
    have hlen : (l.take (p ^ (e + 1))).length = p * p ^ e := by
      rw [List.length_take, ← pow_succ']
      omega
    have h0 : ((l.take (p ^ (e + 1))).map (diffOp p)).prod = 0 := by
      refine LinearMap.ext fun f => hiter p _ hlen f ?_
      rw [hzp, LinearMap.zero_apply]
    rw [← List.take_append_drop (p ^ (e + 1)) l, List.map_append, List.prod_append, h0, zero_mul]

variable {p}

theorem diffFil_eq_bot {G : Type*} [Group G] [Finite G] {e : ℕ} (hG : Nat.card G = p ^ e)
    {m : ℕ} (hm : p ^ e ≤ m) : diffFil p G m = ⊥ := by
  rw [eq_bot_iff, diffFil, Submodule.span_le]
  rintro _ ⟨l, hl, f, rfl⟩
  rw [prod_diffOp_eq_zero p e G hG l (hl ▸ hm)]
  simp

end Nilpotent

section Products

variable {X : Type*} [DecidableEq X] {p : ℕ} [Fact p.Prime] {K : X → Type*} [∀ x, Group (K x)]
  {ι : Type*} {r : ℕ} {T : CosetSystem K ι r}
  {G : Type*} [Group G] [Finite G] {β : Type*}

/-- The product of the powers `g i ^ α i σ` along a list of indices. -/
def powProd (g : β → G) (α : β → (∀ x, K x) → ZMod p) (l : List β) (σ : ∀ x, K x) : G :=
  (l.map fun i => g i ^ (α i σ).val).prod

omit [DecidableEq X] [Finite G] in
theorem shiftOp_pow_val (g : G) (a : ZMod p) :
    shiftOp p (g ^ a.val) =
      ∑ n ∈ Finset.range p, ((a.val.choose n : ℕ) : ZMod p) • diffOp p g ^ n := by
  have hlt : a.val < p := ZMod.val_lt a
  have e : shiftOp p g = diffOp p g + 1 := by rw [diffOp, sub_add_cancel]
  rw [shiftOp_pow, e, (Commute.one_right (diffOp p g)).add_pow]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (show a.val + 1 ≤ p by omega))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact (Nat.cast_commute _ _).eq
  · intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

variable (g : β → G) (α : β → (∀ x, K x) → ZMod p)

/-- Each indicator of the value of a product of powers is local, with a bound independent of the
number of factors. -/
theorem indicator_powProd_mem_loc {d e : ℕ} (hG : Nat.card G = p ^ e)
    (hα : ∀ i, α i ∈ Loc p K d) (l : List β) (a : G) [DecidableEq G] :
    (fun σ => if powProd g α l σ = a then (1 : ZMod p) else 0) ∈
      Loc p K (p ^ e * ((p - 1) * d)) := by
  classical
  set b := (p - 1) * d with hb
  let M : Submodule (ZMod p) ((∀ x, K x) → G → ZMod p) :=
    Submodule.span (ZMod p) {F | ∃ (m : ℕ) (φ : (∀ x, K x) → ZMod p) (w : G → ZMod p),
      φ ∈ Loc p K (m * b) ∧ w ∈ diffFil p G m ∧ F = fun σ => φ σ • w}
  let ea : G → ZMod p := fun h => if h = a then 1 else 0
  have hstep : ∀ i : β, ∀ F ∈ M, (fun σ => shiftOp p (g i ^ (α i σ).val) (F σ)) ∈ M := by
    intro i F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨m, φ, w, hφ, hw, rfl⟩ := hF
      have e1 : (fun σ => shiftOp p (g i ^ (α i σ).val) (φ σ • w)) =
          ∑ n ∈ Finset.range p, fun σ =>
            (φ σ * (((α i σ).val.choose n : ℕ) : ZMod p)) • (diffOp p (g i) ^ n) w := by
        funext σ
        rw [Finset.sum_apply, map_smul, shiftOp_pow_val, LinearMap.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [LinearMap.smul_apply, smul_smul]
      rw [e1]
      refine Submodule.sum_mem _ fun n _ => Submodule.subset_span ?_
      rcases Nat.eq_zero_or_pos n with hn | hn
      · refine ⟨m, φ, w, hφ, hw, ?_⟩
        funext σ
        simp [hn]
      · refine ⟨m + 1, fun σ => φ σ * (((α i σ).val.choose n : ℕ) : ZMod p),
          (diffOp p (g i) ^ n) w, ?_, ?_, rfl⟩
        · rw [Nat.succ_mul]
          exact mul_mem_loc hφ
            (comp_mem_loc (hα i) fun a => ((a.val.choose n : ℕ) : ZMod p))
        · exact diffFil_antitone (by omega) (diffOp_pow_mem_diffFil (g i) hw n)
    | zero =>
      have : (fun σ => shiftOp p (g i ^ (α i σ).val) ((0 : (∀ x, K x) → G → ZMod p) σ)) = 0 := by
        funext σ
        simp
      rw [this]
      exact Submodule.zero_mem _
    | add F F' _ _ ih ih' =>
      have : (fun σ => shiftOp p (g i ^ (α i σ).val) ((F + F') σ)) =
          (fun σ => shiftOp p (g i ^ (α i σ).val) (F σ)) +
            fun σ => shiftOp p (g i ^ (α i σ).val) (F' σ) := by
        funext σ
        simp
      rw [this]
      exact Submodule.add_mem _ ih ih'
    | smul c F _ ih =>
      have : (fun σ => shiftOp p (g i ^ (α i σ).val) ((c • F) σ)) =
          c • fun σ => shiftOp p (g i ^ (α i σ).val) (F σ) := by
        funext σ
        simp
      rw [this]
      exact Submodule.smul_mem _ _ ih
  have hmem : ∀ l : List β, (fun σ => shiftOp p (powProd g α l σ) ea) ∈ M := by
    intro l
    induction l with
    | nil =>
      refine Submodule.subset_span ⟨0, 1, ea, one_mem_loc _, ?_, ?_⟩
      · exact Submodule.subset_span ⟨[], rfl, ea, by simp⟩
      · funext σ
        simp [powProd, shiftOp_one]
    | cons i l ih =>
      have : (fun σ => shiftOp p (powProd g α (i :: l) σ) ea) =
          fun σ => shiftOp p (g i ^ (α i σ).val) (shiftOp p (powProd g α l σ) ea) := by
        funext σ
        rw [show powProd g α (i :: l) σ = g i ^ (α i σ).val * powProd g α l σ from by
          simp [powProd], shiftOp_mul, Module.End.mul_apply]
      rw [this]
      exact hstep i _ ih
  have hcoord : ∀ F ∈ M, ∀ x : G, (fun σ => F σ x) ∈ Loc p K (p ^ e * b) := by
    intro F hF x
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨m, φ, w, hφ, hw, rfl⟩ := hF
      rcases lt_or_ge m (p ^ e) with hm | hm
      · have : (fun σ => (φ σ • w) x) = w x • φ := by
          funext σ
          simp [mul_comm]
        rw [this]
        exact Submodule.smul_mem _ _
          (loc_mono (Nat.mul_le_mul_right b hm.le) hφ)
      · rw [diffFil_eq_bot hG hm, Submodule.mem_bot] at hw
        have : (fun σ => (φ σ • w) x) = 0 := by
          funext σ
          simp [hw]
        rw [this]
        exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add F F' _ _ ih ih' => exact Submodule.add_mem _ ih ih'
    | smul c F _ ih => exact Submodule.smul_mem _ c ih
  have h := hcoord _ (hmem l) 1
  simpa [shiftOp_apply, ea] using h

/-- If the exponents are consequences of the constraints, then so is the change that the product of
powers makes to each indicator. -/
theorem indicator_powProd_sub_mem_der {d k e : ℕ} (hG : Nat.card G = p ^ e)
    (hα : ∀ i, α i ∈ Loc p K d) (hαD : ∀ i, α i ∈ Der p T k) (l : List β) (a : G)
    [DecidableEq G] :
    ((fun σ => if powProd g α l σ = a then (1 : ZMod p) else 0) -
        fun _ => if (1 : G) = a then (1 : ZMod p) else 0) ∈
      Der p T (k + (p - 1) * d + p ^ e * ((p - 1) * d)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  induction l with
  | nil =>
    have : ((fun σ => if powProd g α [] σ = a then (1 : ZMod p) else 0) -
        fun _ : (∀ x, K x) => if (1 : G) = a then (1 : ZMod p) else 0) = 0 := by
      funext σ
      simp [powProd]
    rw [this]
    exact Submodule.zero_mem _
  | cons i l ih =>
    let I : G → (∀ x, K x) → ZMod p := fun h σ => if h * powProd g α l σ = a then 1 else 0
    have hI : ∀ h, I h ∈ Loc p K (p ^ e * ((p - 1) * d)) := by
      intro h
      have e1 : I h = fun σ => if powProd g α l σ = h⁻¹ * a then (1 : ZMod p) else 0 := by
        funext σ
        simp only [I, eq_inv_mul_iff_mul_eq]
      rw [e1]
      exact indicator_powProd_mem_loc g α hG hα l (h⁻¹ * a)
    -- the factor `i` changes the indicator only through its exponent
    let J : (∀ x, K x) → ZMod p := fun σ => I (g i ^ (α i σ).val) σ - I 1 σ
    have hJ : J ∈ Der p T (k + (p - 1) * d + p ^ e * ((p - 1) * d)) := by
      have e1 : J = ∑ n : ZMod p,
          (fun σ => if α i σ = n then (if n = 0 then (0 : ZMod p) else 1) else 0) *
            (I (g i ^ n.val) - I 1) := by
        funext σ
        rw [Finset.sum_apply, Finset.sum_eq_single (α i σ)]
        · by_cases h0 : α i σ = 0
          · simp [J, h0]
          · simp [J, h0]
        · intro n _ hn
          simp [Ne.symm hn]
        · simp
      rw [e1]
      refine Submodule.sum_mem _ fun n _ => ?_
      refine der_mul_mem (comp_mem_der (hα i) (hαD i)
        (fun a => if a = n then (if n = 0 then (0 : ZMod p) else 1) else 0) ?_)
        (Submodule.sub_mem _ (hI _) (hI _))
      by_cases hn : n = 0
      · simp [hn]
      · simp [Ne.symm hn]
    have e2 : ((fun σ => if powProd g α (i :: l) σ = a then (1 : ZMod p) else 0) -
        fun _ => if (1 : G) = a then (1 : ZMod p) else 0) =
        J + ((fun σ => if powProd g α l σ = a then (1 : ZMod p) else 0) -
          fun _ => if (1 : G) = a then (1 : ZMod p) else 0) := by
      funext σ
      have hc : powProd g α (i :: l) σ = g i ^ (α i σ).val * powProd g α l σ := by simp [powProd]
      simp only [Pi.sub_apply, Pi.add_apply, J, I, hc, one_mul]
      ring
    rw [e2]
    exact Submodule.add_mem _ hJ ih

end Products

end CosetCSP
