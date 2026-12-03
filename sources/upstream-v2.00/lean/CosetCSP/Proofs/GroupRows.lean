/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Groups
import CosetCSP.Proofs.HallAlign
import CosetCSP.Proofs.Cocycle
import CosetCSP.Proofs.NilpotentLength

/-!
# The group-theoretic statements: alignment, kernel stabilization, subdirect products
-/

open scoped Pointwise

namespace CosetCSP

/-! ## Hall simultaneous alignment -/

theorem lem_3_1_proved (p : ℕ) [Fact p.Prime] {X : Type} [Finite X] (L : X → Type)
    [∀ x, Group (L x)]
    [∀ x, Finite (L x)] [∀ x, Group.IsSolvable (L x)] (Q R : ∀ x, Subgroup (L x))
    (hQ : ∀ x, IsSylowIn p (Q x) ⊤) (hR : ∀ x, IsHallPrimeIn p (R x) ⊤)
    (H : Subgroup (∀ x, L x)) :
    ∃ (g : ∀ x, L x) (P R' : Subgroup (∀ x, L x)),
      (P : Set (∀ x, L x)) * (R' : Set (∀ x, L x)) =
        (H.map (MulAut.conj g).toMonoidHom : Set (∀ x, L x)) ∧
      P ≤ Subgroup.pi Set.univ Q ∧ R' ≤ Subgroup.pi Set.univ R ∧
      IsSylowIn p P (H.map (MulAut.conj g).toMonoidHom) ∧
      IsHallPrimeIn p R' (H.map (MulAut.conj g).toMonoidHom) ∧
      H.map (MulAut.conj g).toMonoidHom ⊓ Subgroup.pi Set.univ Q = P := by
  have hp : p.Prime := Fact.out
  have hQindex : ∀ x, ¬ p ∣ (Q x).index := by
    intro x
    obtain ⟨-, -, m, hm, hcop⟩ := hQ x
    have h : (Q x).index = m := by
      have h1 := (Q x).card_mul_index
      rw [← Subgroup.card_top (G := L x), hm, mul_comm m] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    rw [h]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  let Qs : ∀ x, Sylow p (L x) := fun x => (hQ x).2.1.toSylow (hQindex x)
  have hRh : ∀ x, IsHallPrime p (R x) := by
    intro x
    obtain ⟨-, hcop, n, hn⟩ := hR x
    refine ⟨hp.coprime_iff_not_dvd.mp hcop.symm, n, ?_⟩
    have h1 := (R x).card_mul_index
    rw [← Subgroup.card_top (G := L x), hn, mul_comm (p ^ n)] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  obtain ⟨g, hg⟩ := exists_conj_aligned p L Qs R hRh H
  set H' := H.map (MulAut.conj g).toMonoidHom with hH'
  have hQs : Subgroup.pi Set.univ (fun x => (Qs x : Subgroup (L x))) =
      Subgroup.pi Set.univ Q := rfl
  obtain ⟨hAp, hAindex, hB⟩ := hg
  rw [hQs] at hAp hAindex
  set P := H' ⊓ Subgroup.pi Set.univ Q with hP
  set R' := H' ⊓ Subgroup.pi Set.univ R with hR'
  have hPle : P ≤ H' := inf_le_left
  have hRle : R' ≤ H' := inf_le_left
  have hcardP : Nat.card (P.subgroupOf H') = Nat.card P :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPle).toEquiv
  have hcardR : Nat.card (R'.subgroupOf H') = Nat.card R' :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRle).toEquiv
  refine ⟨g, P, R', ?_, inf_le_right, inf_le_right, ?_, ?_, rfl⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem (hPle ha) (hRle hb)
    · intro h hh
      obtain ⟨a, ha, b, hb, e⟩ := exists_mul_eq_of_sylow_hall p (hAp.toSylow hAindex) hB
        (⟨h, hh⟩ : H')
      exact ⟨(a : ∀ x, L x), ha, (b : ∀ x, L x), hb, congrArg Subtype.val e⟩
  · refine ⟨hPle, hAp.of_equiv (Subgroup.subgroupOfEquivOfLe hPle),
      (P.subgroupOf H').index, ?_, hp.coprime_iff_not_dvd.mpr hAindex |>.symm⟩
    rw [← hcardP, mul_comm, Subgroup.card_mul_index]
  · obtain ⟨n, hn⟩ := hB.index_pow
    refine ⟨hRle, ?_, n, ?_⟩
    · rw [← hcardR]
      exact (hp.coprime_iff_not_dvd.mpr hB.not_dvd).symm
    · rw [← hcardR, ← hn, mul_comm, Subgroup.card_mul_index]

/-! ## Kernel stabilization -/

section Chain

variable {H V : Type*} [Group H] [AddCommGroup V] [DistribMulAction H V] {Φ : H → V}

theorem isCocycle_of_isCocycle₁ (hΦ : groupCohomology.IsCocycle₁ Φ) : IsCocycle Φ :=
  fun g h => (hΦ g h).trans (add_comm _ _)

/-- Every term of the chain is a stable subgroup whose elements are values of `Φ` on the kernel of
the action modulo it, and the next term is the set of those values. -/
theorem kernelChain_step (hΦ : IsCocycle Φ) (r : ℕ) :
    ∃ U : AddSubgroup V, (U : Set V) = kernelChain Φ r ∧ IsStable H U ∧
      (U : Set V) ⊆ Φ '' (actKer H U : Set H) ∧
      kernelChain Φ (r + 1) = Φ '' (actKer H U : Set H) := by
  have next : ∀ (r : ℕ) (U : AddSubgroup V), (U : Set V) = kernelChain Φ r → IsStable H U →
      (U : Set V) ⊆ Φ '' (actKer H U : Set H) →
      ∃ U' : AddSubgroup V, IsStable H U' ∧ U ≤ U' ∧
        (U' : Set V) = Φ '' (actKer H U : Set H) ∧
        kernelChain Φ (r + 1) = Φ '' (actKer H U : Set H) := by
    intro r U hU hst hsub
    obtain ⟨U', hst', hle, heq⟩ := exists_next_stable hΦ U hst hsub
    have hK : actionKernelMod H (kernelChain Φ r) = (actKer H U : Set H) := by
      rw [← hU]
      rfl
    refine ⟨U', hst', hle, heq, Set.Subset.antisymm ?_ ?_⟩
    · rintro v ⟨g, hg, hv⟩
      rw [hK] at hg
      rw [← hU] at hv
      rw [← heq]
      have h1 : Φ g ∈ U' := by
        rw [← SetLike.mem_coe, heq]
        exact ⟨g, hg, rfl⟩
      have h2 := add_mem (hle hv) h1
      rwa [sub_add_cancel] at h2
    · rintro _ ⟨g, hg, rfl⟩
      refine ⟨g, hK ▸ hg, ?_⟩
      rw [sub_self, ← hU]
      exact zero_mem U
  have inv : ∀ r : ℕ, ∃ U : AddSubgroup V, (U : Set V) = kernelChain Φ r ∧ IsStable H U ∧
      (U : Set V) ⊆ Φ '' (actKer H U : Set H) := by
    intro r
    induction r with
    | zero =>
      refine ⟨⊥, by simp [kernelChain], fun g u hu => ?_, fun u hu => ?_⟩
      · rw [AddSubgroup.mem_bot] at hu ⊢
        rw [hu, smul_zero]
      · rw [SetLike.mem_coe, AddSubgroup.mem_bot] at hu
        exact ⟨1, one_mem _, hu ▸ hΦ.map_one⟩
    | succ r ih =>
      obtain ⟨U, hU, hst, hsub⟩ := ih
      obtain ⟨U', hst', hle, heq, hnext⟩ := next r U hU hst hsub
      refine ⟨U', heq.trans hnext.symm, hst', ?_⟩
      rw [heq]
      exact Set.image_mono (actKer_mono hle)
  obtain ⟨U, hU, hst, hsub⟩ := inv r
  obtain ⟨_, _, _, _, hnext⟩ := next r U hU hst hsub
  exact ⟨U, hU, hst, hsub, hnext⟩

theorem kernelChain_subset_succ (hΦ : IsCocycle Φ) (r : ℕ) :
    kernelChain Φ r ⊆ kernelChain Φ (r + 1) := by
  obtain ⟨U, hU, -, hsub, hnext⟩ := kernelChain_step hΦ r
  rw [← hU, hnext]
  exact hsub

end Chain

section Lemma34

variable {H V : Type} [Group H] [Finite H] (p : ℕ) [Fact p.Prime] [AddCommGroup V]
  [Module (ZMod p) V] [DistribMulAction H V] [SMulCommClass H (ZMod p) V] [Finite V]

theorem lem_3_4_1_proved (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    Φ '' actionKernelMod H (kernelChain Φ r) = kernelChain Φ (r + 1) := by
  obtain ⟨U, hU, -, -, hnext⟩ := kernelChain_step (isCocycle_of_isCocycle₁ hΦ) r
  rw [hnext, ← hU]
  rfl

theorem lem_3_4_2_proved (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    (∃ U : Submodule (ZMod p) V, (U : Set V) = kernelChain Φ (r + 1) ∧
      ∀ (g : H), ∀ u ∈ U, g • u ∈ U) ∧
    kernelChain Φ r ⊆ kernelChain Φ (r + 1) := by
  have hc := isCocycle_of_isCocycle₁ hΦ
  obtain ⟨U, hU, hst, -, -⟩ := kernelChain_step hc (r + 1)
  exact ⟨⟨AddSubgroup.toZModSubmodule p U, hU, hst⟩, kernelChain_subset_succ hc r⟩

theorem lem_3_4_3_proved (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) :
    ∃ (r₀ : ℕ) (N : Subgroup H) (U : Submodule (ZMod p) V),
      kernelChain Φ (r₀ + 2) = kernelChain Φ (r₀ + 1) ∧
      (U : Set V) = kernelChain Φ (r₀ + 1) ∧
      (N : Set H) = actionKernelMod H (kernelChain Φ (r₀ + 1)) ∧
      N.Normal ∧
      (∀ (g : H), ∀ u ∈ U, g • u ∈ U) ∧
      Φ '' (N : Set H) = (U : Set V) ∧
      (U : Set V) ⊆ Set.range Φ ∧
      (∀ (g : H), ∀ n ∈ N, Φ (g * n) - Φ g ∈ U) ∧
      (∀ g : H, (∀ v : V, g • v - v ∈ U) → g ∈ N) := by
  have hc := isCocycle_of_isCocycle₁ hΦ
  have hmono : Monotone fun n => kernelChain Φ (n + 1) :=
    monotone_nat_of_le_succ fun n => kernelChain_subset_succ hc (n + 1)
  obtain ⟨r₀, hr₀⟩ := WellFoundedGT.monotone_chain_condition
    (⟨fun n => kernelChain Φ (n + 1), hmono⟩ : ℕ →o Set V)
  have hstab : kernelChain Φ (r₀ + 2) = kernelChain Φ (r₀ + 1) :=
    (hr₀ (r₀ + 1) (Nat.le_succ _)).symm
  obtain ⟨U, hU, hst, -, hnext⟩ := kernelChain_step hc (r₀ + 1)
  have himage : Φ '' (actKer H U : Set H) = (U : Set V) := by
    rw [← hnext, hstab, hU]
  refine ⟨r₀, actKer H U, AddSubgroup.toZModSubmodule p U, hstab, hU, ?_, actKer_normal U hst,
    hst, himage, ?_, ?_, fun g hg => hg⟩
  · rw [← hU]
    rfl
  · change (U : Set V) ⊆ Set.range Φ
    rw [← himage]
    exact Set.image_subset_range _ _
  · intro g n hn
    exact sub_mem_of_mem_actKer hc U hst himage.symm g n hn

end Lemma34

/-! ## Subdirect products -/

section Lemma35

variable (p : ℕ) [Fact p.Prime] {A : Type} [Group A] [Finite A] [Group.IsSolvable A] [Nontrivial A]
  {T : Type} [Fintype T] (B : T → Type) [∀ j, Group (B j)]

/-- A normal subgroup of order prime to `p` that is nontrivial in every factor. -/
theorem exists_normal_of_subdirect_iso (hA : pCore p A = ⊥) (e : ∀ j, B j ≃* A)
    (Q : Subgroup (∀ j, B j))
    (hQ : ∀ j, Function.Surjective (fun q : Q => (q : ∀ j, B j) j)) :
    ∃ F : Subgroup Q, F.Normal ∧ ¬ p ∣ Nat.card F ∧ ∀ j, ∃ n ∈ F, (n : ∀ j, B j) j ≠ 1 := by
  let E : (∀ j, B j) ≃* (T → A) := MulEquiv.piCongrRight e
  set Q' : Subgroup (T → A) := Q.map E.toMonoidHom with hQ'
  let i : Q ≃* Q' := E.subgroupMap Q
  have hcore : ∀ N : Subgroup A, N.Normal → IsPGroup p N → N = ⊥ := by
    intro N hN hNp
    rw [eq_bot_iff, ← hA]
    exact le_iSup (fun N : {N : Subgroup A // N.Normal ∧ IsPGroup p N} => N.1) ⟨N, hN, hNp⟩
  have hsurj : ∀ j, Function.Surjective
      ((Pi.evalMonoidHom (fun _ : T => A) j).comp Q'.subtype) := by
    intro j a
    obtain ⟨q, hq⟩ := hQ j ((e j).symm a)
    refine ⟨i q, ?_⟩
    change e j ((q : ∀ j, B j) j) = a
    simp only at hq
    rw [hq, MulEquiv.apply_symm_apply]
  obtain ⟨F, hF, hcard, hne⟩ := exists_normal_not_dvd_of_subdirect p hcore Q' hsurj
  refine ⟨F.comap i.toMonoidHom, hF.comap _, ?_, fun j => ?_⟩
  · have h : Nat.card (F.comap i.toMonoidHom) = Nat.card F := by
      rw [show F.comap i.toMonoidHom = F.map i.symm.toMonoidHom from
        (Subgroup.map_equiv_eq_comap_symm' i.symm F).symm]
      exact Subgroup.card_map_of_injective i.symm.injective
    rwa [h]
  · obtain ⟨f, hf, hfj⟩ : ∃ f ∈ F, (f : T → A) j ≠ 1 := by
      by_contra h
      push Not at h
      apply hne j
      rw [eq_bot_iff]
      rintro _ ⟨f, hf, rfl⟩
      exact Subgroup.mem_bot.mpr (h f hf)
    refine ⟨i.symm f, by simpa using hf, fun h => hfj ?_⟩
    have h2 : (f : T → A) j = e j ((i.symm f : ∀ j, B j) j) := by
      conv_lhs => rw [← i.apply_symm_apply f]
      rfl
    rw [h2, h, map_one]

theorem lem_3_5_1_proved (hA : pCore p A = ⊥) (e : ∀ j, B j ≃* A) (Q : Subgroup (∀ j, B j))
    (hQ : ∀ j, Function.Surjective (fun q : Q => (q : ∀ j, B j) j)) (j : T) :
    ∃ n ∈ pPrimeCore p Q, (n : ∀ j, B j) j ≠ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨F, hF, hcard, hne⟩ := exists_normal_of_subdirect_iso p B hA e Q hQ
  obtain ⟨n, hn, hnj⟩ := hne j
  have hle : F ≤ pPrimeCore p Q :=
    le_iSup (fun N : {N : Subgroup Q // N.Normal ∧ (Nat.card N).Coprime p} => N.1)
      ⟨F, hF, (hp.coprime_iff_not_dvd.mpr hcard).symm⟩
  exact ⟨n, hle hn, hnj⟩

theorem lem_3_5_2_proved (hA : pCore p A = ⊥) (e : ∀ j, B j ≃* A) (Q : Subgroup (∀ j, B j))
    (hQ : ∀ j, Function.Surjective (fun q : Q => (q : ∀ j, B j) j))
    (L : T → Type) [∀ j, AddCommGroup (L j)] [∀ j, Module (ZMod p) (L j)]
    [∀ j, DistribMulAction (B j) (L j)] [∀ j, SMulCommClass (B j) (ZMod p) (L j)]
    [∀ j, Finite (L j)]
    (hfaithful : ∀ j, ∀ b : B j, (∀ v : L j, b • v = v) → b = 1)
    (hirreducible : ∀ j, Nontrivial (L j) ∧ ∀ U : Submodule (ZMod p) (L j),
      (∀ (b : B j), ∀ u ∈ U, b • u ∈ U) → U = ⊥ ∨ U = ⊤)
    (Φ : Q → ∀ j, L j) (hΦ : groupCohomology.IsCocycle₁ Φ) :
    groupCohomology.IsCoboundary₁ Φ := by
  have hp : p.Prime := Fact.out
  have : ∀ j, Finite (B j) := fun j => Finite.of_equiv A (e j).symm.toEquiv
  obtain ⟨F, hF, hcard, hne⟩ := exists_normal_of_subdirect_iso p B hA e Q hQ
  have hcop : (Nat.card (∀ j, L j)).Coprime (Nat.card F) := by
    have : Fintype (∀ j, L j) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hcard)
  have hfix : ∀ v : (∀ j, L j), (∀ f ∈ F, f • v = v) → v = 0 := by
    intro v hv
    funext j
    -- the vectors of `L j` fixed by the image of `F`
    let W : Submodule (ZMod p) (L j) :=
      { carrier := {w | ∀ f ∈ F, (f : ∀ j, B j) j • w = w}
        add_mem' := fun {a b} ha hb f hf => by rw [smul_add, ha f hf, hb f hf]
        zero_mem' := fun f _ => smul_zero _
        smul_mem' := fun c w hw f hf => by rw [smul_comm, hw f hf] }
    have hstable : ∀ (b : B j), ∀ u ∈ W, b • u ∈ W := by
      intro b u hu f hf
      obtain ⟨q, hq⟩ := hQ j b
      simp only at hq
      have hconj : q⁻¹ * f * q ∈ F := by
        have h := hF.conj_mem f hf q⁻¹
        rwa [inv_inv] at h
      have h := hu _ hconj
      have e2 : (f : ∀ j, B j) j • b • u = b • ((q⁻¹ * f * q : Q) : ∀ j, B j) j • u := by
        rw [smul_smul, smul_smul]
        congr 1
        simp [← hq, mul_assoc]
      rw [e2, h]
    rcases (hirreducible j).2 W hstable with h | h
    · have : v j ∈ W := fun f hf => congrFun (hv f hf) j
      rw [h, Submodule.mem_bot] at this
      exact this
    · exfalso
      obtain ⟨n, hn, hnj⟩ := hne j
      refine hnj (hfaithful j _ fun w => ?_)
      have : w ∈ W := h ▸ Submodule.mem_top
      exact this n hn
  obtain ⟨w, hw⟩ := exists_coboundary_of_normal (isCocycle_of_isCocycle₁ hΦ) F hcop hfix
  exact ⟨w, fun g => (hw g).symm⟩

end Lemma35

end CosetCSP
