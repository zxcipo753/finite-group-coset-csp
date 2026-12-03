/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh

/-!
# The fixpoint of cohomological `k`-consistency on a coset instance

Every set of the non-empty fixpoint of a coset instance is a left coset of a subgroup. The proof
closes every set of the fixpoint under the operation `m (a, b, c) = a b⁻¹ c` and shows that the
closed family is again a `Coh_k`-family, so that it lies in the fixpoint. The pinned `ℤ`-affine
solution of `m (a, b, c)` is the push-forward under `m` of the product of the pinned solutions of
`a`, `b`, `c`.
-/

open scoped Pointwise

namespace CosetCSP

namespace MaltsevClosure

/-! ## Push-forward of integer weights -/

section Push

variable {α β γ : Type*}

/-- The push-forward of the integer weights `w` along the map `f`: the weight of `b` is the sum of
the weights of the points of the fibre of `f` over `b`. -/
def push [Fintype α] [DecidableEq β] (f : α → β) (w : α → ℤ) (b : β) : ℤ :=
  ∑ a, if f a = b then w a else 0

/-- The push-forward vanishes at a point over whose fibre all the weights vanish. -/
theorem push_eq_zero [Fintype α] [DecidableEq β] (f : α → β) (w : α → ℤ) (b : β)
    (h : ∀ a, f a = b → w a = 0) : push f w b = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with ha
  · exact h a ha
  · rfl

/-- Pushing weights forward keeps their total sum. -/
theorem sum_push [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (w : α → ℤ) :
    ∑ b, push f w b = ∑ a, w a := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The push-forward along a composite is the composite of the push-forwards. -/
theorem push_comp [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ)
    (w : α → ℤ) : push g (push f w) = push (g ∘ f) w := by
  funext c
  unfold push
  have swap : ∀ b, (if g b = c then ∑ a, (if f a = b then w a else 0) else 0) =
      ∑ a, if f a = b then (if g b = c then w a else 0) else 0 := by
    intro b
    by_cases h : g b = c <;> simp [h]
  simp only [swap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The push-forward of the indicator of a point is the indicator of its image. -/
theorem push_indicator [Fintype α] [DecidableEq α] [DecidableEq β] (f : α → β) (a : α) :
    push f (fun x => if x = a then 1 else 0) = fun b => if b = f a then 1 else 0 := by
  funext b
  unfold push
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro x _ hx
    simp [hx]
  · simp

/-- The push-forward of a product of weights along a product of maps is the product of the
push-forwards. -/
theorem push_prod {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq β₁]
    [DecidableEq β₂] (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (w₁ : α₁ → ℤ) (w₂ : α₂ → ℤ) :
    push (Prod.map f₁ f₂) (fun p => w₁ p.1 * w₂ p.2) =
      fun q => push f₁ w₁ q.1 * push f₂ w₂ q.2 := by
  funext q
  unfold push
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : f₁ a = q.1 <;> by_cases h₂ : f₂ b = q.2 <;> simp [Prod.ext_iff, h₁, h₂]

end Push

/-! ## The closure under `a b⁻¹ c` -/

/-- The smallest set that contains `s` and is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
inductive MCl {Γ : Type*} [Group Γ] (s : Set Γ) : Γ → Prop
  | base {a : Γ} : a ∈ s → MCl s a
  | op {a b c : Γ} : MCl s a → MCl s b → MCl s c → MCl s (a * b⁻¹ * c)

/-- A group homomorphism that maps `s` into `s'` maps the closure of `s` into the closure
of `s'`. -/
theorem MCl.map {Γ Δ : Type*} [Group Γ] [Group Δ] {s : Set Γ} {s' : Set Δ} (f : Γ →* Δ)
    (hf : ∀ a ∈ s, f a ∈ s') {a : Γ} (ha : MCl s a) : MCl s' (f a) := by
  induction ha with
  | base h => exact .base (hf _ h)
  | op _ _ _ iha ihb ihc =>
    rw [map_mul, map_mul, map_inv]
    exact .op iha ihb ihc

/-- If every point of `s'` has a preimage in `s` under a group homomorphism, then every point of the
closure of `s'` has a preimage in the closure of `s`. -/
theorem MCl.lift {Γ Δ : Type*} [Group Γ] [Group Δ] {s : Set Γ} {s' : Set Δ} (f : Γ →* Δ)
    (hf : ∀ b ∈ s', ∃ a ∈ s, f a = b) {b : Δ} (hb : MCl s' b) : ∃ a, MCl s a ∧ f a = b := by
  induction hb with
  | base h =>
    obtain ⟨a, ha, e⟩ := hf _ h
    exact ⟨a, .base ha, e⟩
  | op _ _ _ iha ihb ihc =>
    obtain ⟨x, hx, ex⟩ := iha
    obtain ⟨y, hy, ey⟩ := ihb
    obtain ⟨z, hz, ez⟩ := ihc
    exact ⟨x * y⁻¹ * z, .op hx hy hz, by rw [map_mul, map_mul, map_inv, ex, ey, ez]⟩

/-- A left coset of a subgroup is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem coset_maltsev {Γ : Type*} [Group Γ] (H : Subgroup Γ) (g : Γ) {a b c : Γ}
    (ha : a ∈ g • (H : Set Γ)) (hb : b ∈ g • (H : Set Γ)) (hc : c ∈ g • (H : Set Γ)) :
    a * b⁻¹ * c ∈ g • (H : Set Γ) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at ha hb hc ⊢
  have e : g⁻¹ * (a * b⁻¹ * c) = (g⁻¹ * a) * (g⁻¹ * b)⁻¹ * (g⁻¹ * c) := by group
  rw [e]
  exact mul_mem (mul_mem ha (inv_mem hb)) hc

/-- A non-empty subset of a group that is closed under `(a, b, c) ↦ a b⁻¹ c` is a left coset of a
subgroup. -/
theorem exists_coset_of_maltsev {Γ : Type*} [Group Γ] (M : Set Γ) (hne : M.Nonempty)
    (hm : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * b⁻¹ * c ∈ M) :
    ∃ (H : Subgroup Γ) (g : Γ), M = g • (H : Set Γ) := by
  obtain ⟨g, hg⟩ := hne
  let H : Subgroup Γ :=
    { carrier := {h | g * h ∈ M}
      one_mem' := by simpa using hg
      mul_mem' := fun {x y} hx hy => by
        have h := hm _ hx _ hg _ hy
        simpa [mul_assoc] using h
      inv_mem' := fun {x} hx => by
        have h := hm _ hg _ hx _ hg
        simpa [mul_assoc] using h }
  refine ⟨H, g, ?_⟩
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  change t ∈ M ↔ g * (g⁻¹ * t) ∈ M
  rw [mul_inv_cancel_left]

/-! ## Convolution of weights along `a b⁻¹ c` -/

section Conv

variable {Γ Δ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] [Group Δ] [Fintype Δ] [DecidableEq Δ]

/-- The push-forward of the product of three systems of weights along `(a, b, c) ↦ a b⁻¹ c`. -/
def conv (u v w : Γ → ℤ) : Γ → ℤ :=
  push (fun p : Γ × Γ × Γ => p.1 * p.2.1⁻¹ * p.2.2) (fun p => u p.1 * (v p.2.1 * w p.2.2))

/-- The total sum of a convolution is the product of the three total sums. -/
theorem sum_conv (u v w : Γ → ℤ) :
    ∑ t, conv u v w t = (∑ a, u a) * ((∑ b, v b) * ∑ c, w c) := by
  have two : ∑ q : Γ × Γ, v q.1 * w q.2 = (∑ b, v b) * ∑ c, w c := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  unfold conv
  rw [sum_push, ← two, Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- A convolution of weights that vanish outside a set closed under `(a, b, c) ↦ a b⁻¹ c` vanishes
outside that set. -/
theorem conv_eq_zero (M : Set Γ) (hm : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * b⁻¹ * c ∈ M)
    (u v w : Γ → ℤ) (hu : ∀ a ∉ M, u a = 0) (hv : ∀ b ∉ M, v b = 0) (hw : ∀ c ∉ M, w c = 0)
    (t : Γ) (ht : t ∉ M) : conv u v w t = 0 := by
  refine push_eq_zero _ _ _ fun p hp => ?_
  by_cases h1 : p.1 ∈ M
  · by_cases h2 : p.2.1 ∈ M
    · by_cases h3 : p.2.2 ∈ M
      · exact absurd (hp ▸ hm _ h1 _ h2 _ h3) ht
      · simp [hw _ h3]
    · simp [hv _ h2]
  · simp [hu _ h1]

/-- Convolution commutes with the push-forward along a group homomorphism. -/
theorem push_conv (f : Γ →* Δ) (u v w : Γ → ℤ) :
    push f (conv u v w) = conv (push f u) (push f v) (push f w) := by
  have e : (f ∘ fun p : Γ × Γ × Γ => p.1 * p.2.1⁻¹ * p.2.2) =
      (fun q : Δ × Δ × Δ => q.1 * q.2.1⁻¹ * q.2.2) ∘ Prod.map f (Prod.map f f) := by
    funext p
    simp
  unfold conv
  rw [push_comp, e, ← push_comp,
    push_prod f (Prod.map f f) u (fun q : Γ × Γ => v q.1 * w q.2), push_prod f f v w]

/-- The convolution of three indicators is the indicator of `a b⁻¹ c`. -/
theorem conv_indicator (a b c : Γ) :
    conv (fun x => if x = a then 1 else 0) (fun x => if x = b then 1 else 0)
        (fun x => if x = c then 1 else 0) =
      fun t => if t = a * b⁻¹ * c then 1 else 0 := by
  have e : (fun p : Γ × Γ × Γ => (if p.1 = a then (1 : ℤ) else 0) *
        ((if p.2.1 = b then 1 else 0) * (if p.2.2 = c then 1 else 0))) =
      fun p => if p = (a, b, c) then 1 else 0 := by
    funext p
    by_cases h1 : p.1 = a <;> by_cases h2 : p.2.1 = b <;> by_cases h3 : p.2.2 = c <;>
      simp [Prod.ext_iff, h1, h2, h3]
  unfold conv
  rw [e, push_indicator]

end Conv

/-! ## Basic facts on `ℤ`-affine solutions and on the fixpoint -/

variable {J : Instance}

/-- Restriction of tuples, as a group homomorphism. -/
def restrictHom {U W : Finset J.X} (h : W ⊆ U) : J.Local U →* J.Local W where
  toFun := J.restrict h
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On a family closed under restriction, the marginal identity of a `ℤ`-affine solution holds at
every tuple, inside the family or not. -/
theorem marginal_all {k : ℕ} {T : J.Family}
    (hT : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ t ∈ T U, J.restrict h t ∈ T W)
    {w : J.Weights} (hw : J.IsAffineSol k T w) (U W : Finset J.X) (h : W ⊆ U) (hU : U.card ≤ k)
    (s : J.Local W) : push (J.restrict h) (w U) s = w W s := by
  by_cases hs : s ∈ T W
  · exact hw.marginal U W h hU s hs
  · rw [hw.support W ((Finset.card_le_card h).trans hU) s hs]
    refine push_eq_zero _ _ _ fun t ht => ?_
    exact hw.support U hU t fun htT => hs (ht ▸ hT U W h hU t htT)

/-- Extension by zero: a `ℤ`-affine solution on a `k`-consistent family is a `ℤ`-affine solution on
every larger family. -/
theorem isAffineSol_mono {k : ℕ} {T S : J.Family} (hT : J.IsConsistentFamily k T)
    (hsub : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S U) {w : J.Weights}
    (hw : J.IsAffineSol k T w) : J.IsAffineSol k S w where
  support U hU t ht := hw.support U hU t fun h => ht (hsub U hU h)
  sum_one := hw.sum_one
  marginal U W h hU s _ := marginal_all hT.restrict_mem hw U W h hU s

/-- Every `Coh_k`-family lies in the fixpoint. -/
theorem subset_cohFixpoint {k : ℕ} {S : J.Family} (hS : J.IsCohFamily k S) (U : Finset J.X)
    (hU : U.card ≤ k) : S U ⊆ J.cohFixpoint k U :=
  fun _ ht => ⟨hU, S, hS, ht⟩

/-- The fixpoint is a `Coh_k`-family. -/
theorem cohFixpoint_isCohFamily (J : Instance) (k : ℕ) : J.IsCohFamily k (J.cohFixpoint k) where
  subset_localSol U hU t ht := by
    obtain ⟨_, S, hS, htS⟩ := ht
    exact hS.subset_localSol U hU htS
  restrict_mem U W h hU t ht := by
    obtain ⟨_, S, hS, htS⟩ := ht
    exact subset_cohFixpoint hS W ((Finset.card_le_card h).trans hU)
      (hS.restrict_mem U W h hU t htS)
  exists_extension U W h hU s hs := by
    obtain ⟨_, S, hS, hsS⟩ := hs
    obtain ⟨t, ht, e⟩ := hS.exists_extension U W h hU s hsS
    exact ⟨t, subset_cohFixpoint hS U hU ht, e⟩
  exists_pinned U₀ hU₀ s₀ hs := by
    obtain ⟨_, S, hS, hsS⟩ := hs
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ s₀ hsS
    exact ⟨w, isAffineSol_mono hS.toIsConsistentFamily (subset_cohFixpoint hS) hw, hp⟩

/-! ## The closed family -/

/-- The starting sets of a coset instance are closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem localSol_maltsev (hJ : J.IsCoset) (U : Finset J.X) {a b c : J.Local U}
    (ha : a ∈ J.localSol U) (hb : b ∈ J.localSol U) (hc : c ∈ J.localSol U) :
    a * b⁻¹ * c ∈ J.localSol U := by
  intro i h
  obtain ⟨H, g, e⟩ := hJ i
  have ha' := ha i h
  have hb' := hb i h
  have hc' := hc i h
  rw [e] at ha' hb' hc' ⊢
  exact coset_maltsev H g ha' hb' hc'

/-- The family obtained from the fixpoint by closing each of its sets under
`(a, b, c) ↦ a b⁻¹ c`. -/
def closedFamily (J : Instance) (k : ℕ) : J.Family :=
  fun U => {t | MCl (J.cohFixpoint k U) t}

/-- The closed family of a coset instance is `k`-consistent. -/
theorem closedFamily_isConsistent (hJ : J.IsCoset) (k : ℕ) :
    J.IsConsistentFamily k (closedFamily J k) where
  subset_localSol U hU t ht := by
    change MCl (J.cohFixpoint k U) t at ht
    induction ht with
    | base h => exact (cohFixpoint_isCohFamily J k).subset_localSol U hU h
    | op _ _ _ iha ihb ihc => exact localSol_maltsev hJ U iha ihb ihc
  restrict_mem U W h hU _ ht :=
    MCl.map (restrictHom h)
      (fun a ha => (cohFixpoint_isCohFamily J k).restrict_mem U W h hU a ha) ht
  exists_extension U W h hU _ hs :=
    MCl.lift (restrictHom h)
      (fun b hb => (cohFixpoint_isCohFamily J k).exists_extension U W h hU b hb) hs

/-- Every tuple of the closed family of a coset instance has a pinned `ℤ`-affine solution on the
closed family. -/
theorem closedFamily_exists_pinned (hJ : J.IsCoset) (k : ℕ) (U₀ : Finset J.X) (hU₀ : U₀.card ≤ k)
    (s₀ : J.Local U₀) (hs : MCl (J.cohFixpoint k U₀) s₀) :
    ∃ w : J.Weights, J.IsAffineSol k (closedFamily J k) w ∧ J.IsPinned w U₀ s₀ := by
  induction hs with
  | base h =>
    obtain ⟨w, hw, hp⟩ := (cohFixpoint_isCohFamily J k).exists_pinned U₀ hU₀ _ h
    exact ⟨w, isAffineSol_mono (cohFixpoint_isCohFamily J k).toIsConsistentFamily
      (fun _ _ _ ht => MCl.base ht) hw, hp⟩
  | op _ _ _ iha ihb ihc =>
    obtain ⟨u, hu, pu⟩ := iha
    obtain ⟨v, hv, pv⟩ := ihb
    obtain ⟨w, hw, pw⟩ := ihc
    have hres := (closedFamily_isConsistent hJ k).restrict_mem
    refine ⟨fun U => conv (u U) (v U) (w U), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro U hU t ht
      exact conv_eq_zero (closedFamily J k U) (fun _ ha _ hb _ hc => MCl.op ha hb hc) _ _ _
        (hu.support U hU) (hv.support U hU) (hw.support U hU) t ht
    · intro U hU
      rw [sum_conv, hu.sum_one U hU, hv.sum_one U hU, hw.sum_one U hU]
      simp
    · intro U W h hU s _
      have mu : push (restrictHom h) (u U) = u W := funext (marginal_all hres hu U W h hU)
      have mv : push (restrictHom h) (v U) = v W := funext (marginal_all hres hv U W h hU)
      have mw : push (restrictHom h) (w U) = w W := funext (marginal_all hres hw U W h hU)
      have e := push_conv (restrictHom h) (u U) (v U) (w U)
      rw [mu, mv, mw] at e
      exact congrFun e s
    · intro t
      change conv (u U₀) (v U₀) (w U₀) t = _
      rw [show u U₀ = _ from funext pu, show v U₀ = _ from funext pv,
        show w U₀ = _ from funext pw, conv_indicator]

/-- The closed family of a coset instance is a `Coh_k`-family. -/
theorem closedFamily_isCohFamily (hJ : J.IsCoset) (k : ℕ) :
    J.IsCohFamily k (closedFamily J k) where
  toIsConsistentFamily := closedFamily_isConsistent hJ k
  exists_pinned U₀ hU₀ s₀ hs := closedFamily_exists_pinned hJ k U₀ hU₀ s₀ hs

/-- Every set of the fixpoint of a coset instance is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem cohFixpoint_maltsev (hJ : J.IsCoset) (k : ℕ) (U : Finset J.X) (hU : U.card ≤ k)
    {a b c : J.Local U} (ha : a ∈ J.cohFixpoint k U) (hb : b ∈ J.cohFixpoint k U)
    (hc : c ∈ J.cohFixpoint k U) : a * b⁻¹ * c ∈ J.cohFixpoint k U :=
  subset_cohFixpoint (closedFamily_isCohFamily hJ k) U hU
    (MCl.op (MCl.base ha) (MCl.base hb) (MCl.base hc))

end MaltsevClosure

open MaltsevClosure in
/-- Every set of the non-empty fixpoint of a coset instance is a left coset of a subgroup. -/
theorem thm_2_3_1_proved (J : Instance) (hJ : J.IsCoset) (k : ℕ) (hacc : J.Accepts k)
    (U : Finset J.X) (hU : U.card ≤ k) :
    ∃ (H : Subgroup (J.Local U)) (g : J.Local U),
      J.cohFixpoint k U = g • (H : Set (J.Local U)) := by
  refine exists_coset_of_maltsev _ ?_ fun a ha b hb c hc =>
    cohFixpoint_maltsev hJ k U hU ha hb hc
  obtain ⟨s, hs⟩ := hacc
  obtain ⟨t, ht, -⟩ := (cohFixpoint_isCohFamily J k).exists_extension U ∅
    (Finset.empty_subset U) hU s hs
  exact ⟨t, ht⟩

end CosetCSP
