/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# One-cocycles of a finite group: kernel stabilization and a coprime coboundary criterion
-/

namespace CosetCSP

open Subgroup

variable {H : Type*} [Group H] {V : Type*} [AddCommGroup V] [DistribMulAction H V]

/-- `Φ` is a (left) one-cocycle. -/
def IsCocycle (Φ : H → V) : Prop := ∀ g h : H, Φ (g * h) = Φ g + g • Φ h

theorem IsCocycle.map_one {Φ : H → V} (hΦ : IsCocycle Φ) : Φ 1 = 0 := by
  have h := hΦ 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

variable (H) in
/-- A subgroup of `V` that the action of `H` preserves. -/
def IsStable (U : AddSubgroup V) : Prop := ∀ (g : H), ∀ u ∈ U, g • u ∈ U

/-- The elements of `H` that act trivially on `V ⧸ U`. -/
def actKer (H : Type*) [Group H] [DistribMulAction H V] (U : AddSubgroup V) : Subgroup H where
  carrier := {g | ∀ v : V, g • v - v ∈ U}
  one_mem' v := by simp
  mul_mem' {a b} ha hb v := by
    have h : (a * b) • v - v = (a • (b • v) - b • v) + (b • v - v) := by
      rw [mul_smul]; abel
    rw [h]
    exact add_mem (ha _) (hb v)
  inv_mem' {a} ha v := by
    have h : a⁻¹ • v - v = -(a • (a⁻¹ • v) - a⁻¹ • v) := by
      rw [smul_inv_smul]; abel
    rw [h]
    exact neg_mem (ha _)

theorem mem_actKer {U : AddSubgroup V} {g : H} :
    g ∈ actKer H U ↔ ∀ v : V, g • v - v ∈ U := Iff.rfl

theorem actKer_normal (U : AddSubgroup V) (hU : IsStable H U) : (actKer H U).Normal := by
  refine ⟨fun k hk g v => ?_⟩
  have h : (g * k * g⁻¹) • v - v = g • (k • (g⁻¹ • v) - g⁻¹ • v) := by
    rw [mul_smul, mul_smul, smul_sub, smul_inv_smul]
  rw [h]
  exact hU g _ (hk _)

theorem actKer_mono {U U' : AddSubgroup V} (h : U ≤ U') : actKer H U ≤ actKer H U' :=
  fun _ hg v => h (hg v)

/-- One step of the stabilization: if every element of `U` is a value of `Φ` on the kernel of the
action on `V ⧸ U`, then the values of `Φ` on that kernel form a stable subgroup containing `U`. -/
theorem exists_next_stable {Φ : H → V} (hΦ : IsCocycle Φ) (U : AddSubgroup V)
    (hU : IsStable H U) (hsub : (U : Set V) ⊆ Φ '' (actKer H U : Set H)) :
    ∃ U' : AddSubgroup V, IsStable H U' ∧ U ≤ U' ∧
      (U' : Set V) = Φ '' (actKer H U : Set H) := by
  -- adding an element of `U` to a value keeps it a value
  have hadd : ∀ k ∈ actKer H U, ∀ u ∈ U, ∃ k' ∈ actKer H U, Φ k' = Φ k + u := by
    intro k hk u hu
    obtain ⟨h, hh, hhu⟩ := hsub (hU k⁻¹ u hu)
    refine ⟨k * h, mul_mem hk hh, ?_⟩
    rw [hΦ k h, hhu, smul_inv_smul]
  have hzero : (0 : V) ∈ Φ '' (actKer H U : Set H) :=
    ⟨1, one_mem _, hΦ.map_one⟩
  have hplus : ∀ a ∈ Φ '' (actKer H U : Set H), ∀ b ∈ Φ '' (actKer H U : Set H),
      a + b ∈ Φ '' (actKer H U : Set H) := by
    rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩
    have hu : -(k₁ • Φ k₂ - Φ k₂) ∈ U := neg_mem (hk₁ _)
    obtain ⟨k', hk', e⟩ := hadd (k₁ * k₂) (mul_mem hk₁ hk₂) _ hu
    refine ⟨k', hk', ?_⟩
    rw [e, hΦ k₁ k₂]
    abel
  have hneg : ∀ a ∈ Φ '' (actKer H U : Set H), -a ∈ Φ '' (actKer H U : Set H) := by
    rintro _ ⟨k, hk, rfl⟩
    have e : Φ k⁻¹ = -(k⁻¹ • Φ k) := by
      have h := hΦ k⁻¹ k
      rw [inv_mul_cancel, hΦ.map_one] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hu : k⁻¹ • Φ k - Φ k ∈ U := (inv_mem hk : k⁻¹ ∈ actKer H U) _
    obtain ⟨k', hk', e'⟩ := hadd k⁻¹ (inv_mem hk) _ hu
    refine ⟨k', hk', ?_⟩
    rw [e', e]
    abel
  let U' : AddSubgroup V :=
    { carrier := Φ '' (actKer H U : Set H)
      zero_mem' := hzero
      add_mem' := fun ha hb => hplus _ ha _ hb
      neg_mem' := fun ha => hneg _ ha }
  refine ⟨U', ?_, fun u hu => hsub hu, rfl⟩
  rintro g _ ⟨k, hk, rfl⟩
  have hconj : g * k * g⁻¹ ∈ actKer H U := (actKer_normal U hU).conj_mem k hk g
  have e : g • Φ k = Φ (g * k * g⁻¹) + ((g * k * g⁻¹) • Φ g - Φ g) := by
    have h1 : Φ (g * k * g⁻¹ * g) = Φ (g * k) := by rw [inv_mul_cancel_right]
    rw [hΦ (g * k * g⁻¹) g, hΦ g k] at h1
    have h2 : g • Φ k = Φ (g * k * g⁻¹) + (g * k * g⁻¹) • Φ g - Φ g := by
      rw [h1]; abel
    rw [h2]; abel
  obtain ⟨k', hk', e'⟩ := hadd _ hconj _ (hconj (Φ g))
  exact ⟨k', hk', e'.trans e.symm⟩

/-- **Iterated-kernel stabilization.** There is a stable subgroup `U` whose elements are exactly
the values of `Φ` on the kernel of the action on `V ⧸ U`. -/
theorem exists_stable_eq_image [Finite V] {Φ : H → V} (hΦ : IsCocycle Φ) :
    ∃ U : AddSubgroup V, IsStable H U ∧ (U : Set V) = Φ '' (actKer H U : Set H) := by
  let good : Set (AddSubgroup V) :=
    {U | ∃ hU : IsStable H U, (U : Set V) ⊆ Φ '' (actKer H U : Set H)}
  have hbot : (⊥ : AddSubgroup V) ∈ good := by
    refine ⟨fun g u hu => ?_, fun u hu => ?_⟩
    · rw [AddSubgroup.mem_bot] at hu ⊢
      rw [hu, smul_zero]
    · rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hu
      exact ⟨1, one_mem _, hu ▸ hΦ.map_one⟩
  obtain ⟨U, hmax⟩ := (Set.toFinite good).exists_maximal ⟨⊥, hbot⟩
  obtain ⟨hU, hsub⟩ := hmax.prop
  obtain ⟨U', hU', hle, heq⟩ := exists_next_stable hΦ U hU hsub
  have hgood : U' ∈ good := by
    refine ⟨hU', ?_⟩
    rw [heq]
    exact Set.image_mono (actKer_mono hle)
  have : U' = U := le_antisymm (hmax.le_of_ge hgood hle) hle
  exact ⟨U, hU, by rw [← heq, this]⟩

/-- A cocycle with values in a stable-subgroup quotient is constant on cosets of the kernel:
for `k` in the kernel, `Φ (g * k) - Φ g` lies in `U`. -/
theorem sub_mem_of_mem_actKer {Φ : H → V} (hΦ : IsCocycle Φ) (U : AddSubgroup V)
    (hU : IsStable H U) (heq : (U : Set V) = Φ '' (actKer H U : Set H))
    (g k : H) (hk : k ∈ actKer H U) : Φ (g * k) - Φ g ∈ U := by
  rw [hΦ g k, add_sub_cancel_left]
  have h : Φ k ∈ (U : Set V) := heq ▸ ⟨k, hk, rfl⟩
  exact hU g _ h

/-- **Coprime coboundary criterion (with Sah's lemma).** Let `F` be a finite normal subgroup of
`H` whose order is invertible on `V`, with no nonzero fixed vector. Then every cocycle on `H` is a
coboundary. -/
theorem exists_coboundary_of_normal {Φ : H → V} (hΦ : IsCocycle Φ) (F : Subgroup H) [F.Normal]
    [Finite F] (hcop : (Nat.card V).Coprime (Nat.card F))
    (hfix : ∀ v : V, (∀ f ∈ F, f • v = v) → v = 0) :
    ∃ w : V, ∀ g : H, Φ g = g • w - w := by
  classical
  have : Fintype F := Fintype.ofFinite F
  set m := Nat.card F with hm
  let e : V ≃ V := nsmulCoprime (G := V) hcop
  have he : ∀ v : V, e v = m • v := fun v => nsmulCoprime_apply hcop v
  set s : V := ∑ f : F, Φ f with hs
  have hsum : ∀ n : F, m • Φ n = s - (n : H) • s := by
    intro n
    have h1 : ∑ f : F, Φ ((n * f : F) : H) = s :=
      Equiv.sum_comp (Equiv.mulLeft n) (fun f : F => Φ f)
    have h2 : ∑ f : F, Φ ((n * f : F) : H) = m • Φ n + (n : H) • s := by
      simp only [MulMemClass.coe_mul, hΦ _ _]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Finset.smul_sum]
    exact eq_sub_of_add_eq (h1.symm.trans h2).symm
  set w : V := e.symm (-s) with hw
  have hmw : m • w = -s := by
    rw [← he]; exact e.apply_symm_apply _
  have hF : ∀ n : F, Φ n = (n : H) • w - w := by
    intro n
    apply e.injective
    rw [he, he, hsum, nsmul_sub, smul_comm, hmw, smul_neg]
    abel
  set Ψ : H → V := fun g => Φ g - (g • w - w) with hΨ
  have hΨc : IsCocycle Ψ := by
    intro g h
    simp only [hΨ, hΦ g h, mul_smul, smul_sub]
    abel
  have hΨF : ∀ n ∈ F, Ψ n = 0 := by
    intro n hn
    simp only [hΨ, hF ⟨n, hn⟩, sub_self]
  refine ⟨w, fun g => sub_eq_zero.mp (hfix (Ψ g) fun n hn => ?_)⟩
  have hconj : g⁻¹ * n * g ∈ F := by
    have h := (inferInstance : F.Normal).conj_mem n hn g⁻¹
    rwa [inv_inv] at h
  have h1 : Ψ (g * (g⁻¹ * n * g)) = Ψ g := by
    rw [hΨc, hΨF _ hconj, smul_zero, add_zero]
  have h2 : g * (g⁻¹ * n * g) = n * g := by group
  rw [h2, hΨc, hΨF n hn, zero_add] at h1
  exact h1

end CosetCSP
