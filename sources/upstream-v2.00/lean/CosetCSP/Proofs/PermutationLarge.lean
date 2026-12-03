/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PermutationExtensions
import CosetCSP.Proofs.SolvableOverLarge

/-!
# Extensions of permutation groups of degree at most `74` by `2`-groups

Finite groups with a normal `2`-subgroup whose quotient is a group of permutations of at most
`74` points, such as the alternating and symmetric groups of degree at most `74` and their double
covers, are solved together at every arity, given Schreier's conjecture. In every section of such
a group lifts of distinct factors commute modulo the `2`-core (Lemma 5.4(2), raised to `74`
points), there are no twenty-five independent perfect subgroups, and every top chief factor
`(A, N)` satisfies `[A, N] ≤ O_2`.

* `three_mul_le_of_spread`: `m` independent perfect subgroups need `3 m` points.
* `residual_perm`: for a group of permutations of at most `74` points, `[A, N]` is a `2`-group.
* `layered_two_by_perm74`, `thm_8_4_proved`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace PermLargeAux

open Equiv PermBoundAux SpreadAux ChiefAux FactorAux NilSectionAux PhaseAAux

/-! ## Top chief factors -/

/-- A normal subgroup either lies in `N` or contains `A`. -/
theorem le_or_le_of_topChief {K : Type} [Group K] [Finite K] (A N : Subgroup K) [A.Normal]
    [N.Normal] (htop : TopChief A N) (M : Subgroup K) [M.Normal] : M ≤ N ∨ A ≤ M := by
  set q := QuotientGroup.mk' N with hq
  have hMn : (M.map q).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  have hTn := htop.minimal.1
  by_cases h : M.map q = ⊥
  · refine Or.inl fun x hx => (QuotientGroup.eq_one_iff x).mp ?_
    have h1 : q x ∈ M.map q := Subgroup.mem_map_of_mem q hx
    rwa [h, Subgroup.mem_bot] at h1
  refine Or.inr ?_
  have hTM : A.map q ≤ M.map q := by
    rcases htop.minimal.2.2 (M.map q ⊓ A.map q) inferInstance inf_le_right with h0 | h0
    · refine absurd ?_ h
      have h1 : ⁅M.map q, A.map q⁆ = ⊥ :=
        le_bot_iff.mp ((Subgroup.commutator_le_inf _ _).trans h0.le)
      have h2 := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h1
      rw [htop.centralizer] at h2
      exact le_bot_iff.mp h2
    · exact h0.symm.le.trans inf_le_left
  let r := QuotientGroup.mk' M
  have h1 : A.map r ≤ N.map r := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, hm, e⟩ := hTM (Subgroup.mem_map_of_mem q ha)
    refine ⟨m⁻¹ * a, QuotientGroup.eq.mp e, ?_⟩
    rw [map_mul, map_inv, show r m = 1 from (QuotientGroup.eq_one_iff m).mpr hm, inv_one,
      one_mul]
  have hp : ⁅A.map r, A.map r⁆ = A.map r := by rw [← Subgroup.map_commutator, htop.perfect]
  have h2 : A.map r ≤ (A ⊓ N).map r := by
    refine hp.symm.le.trans ((Subgroup.commutator_mono le_rfl h1).trans ?_)
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono (Subgroup.commutator_le_inf A N)
  have : Group.IsSolvable ((A ⊓ N).map r) := by
    have := htop.solvable
    exact Group.isSolvable_of_surjective (f := r.subgroupMap (A ⊓ N))
      (r.subgroupMap_surjective _)
  have : Group.IsSolvable (A.map r) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h2)
  have h3 := LiftAux.eq_bot_of_perfect_solvable hp
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h3

theorem topChief_congr {K : Type} [Group K] {A N N' : Subgroup K} [A.Normal] [N.Normal]
    [N'.Normal] (e : N = N') (h : TopChief A N) : TopChief A N' := by
  subst e
  exact h

/-- A top chief factor passes to a quotient whose kernel lies in `N`. -/
theorem topChief_image {K X : Type} [Group K] [Group X] [Finite X] (ρ : K →* X)
    (hρ : Function.Surjective ρ) (A N : Subgroup K) [A.Normal] [N.Normal]
    [(A.map ρ).Normal] [(N.map ρ).Normal] (htop : TopChief A N) (hker : ρ.ker ≤ N) :
    TopChief (A.map ρ) (N.map ρ) := by
  have hle : ρ.ker ≤ (QuotientGroup.mk' N).ker := by rwa [QuotientGroup.ker_mk']
  let f : X →* K ⧸ N := ρ.liftOfSurjective hρ ⟨QuotientGroup.mk' N, hle⟩
  have hfρ : f.comp ρ = QuotientGroup.mk' N := MonoidHom.ext fun x =>
    show f (ρ x) = QuotientGroup.mk' N x from
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨ρ x, DFunLike.congr_fun hfρ x⟩
  have hfk : f.ker = N.map ρ := by
    ext y
    obtain ⟨x, rfl⟩ := hρ y
    have e : f (ρ x) = QuotientGroup.mk' N x := DFunLike.congr_fun hfρ x
    rw [MonoidHom.mem_ker, e]
    constructor
    · intro h
      exact Subgroup.mem_map_of_mem ρ ((QuotientGroup.eq_one_iff x).mp h)
    · rintro ⟨n, hn, en⟩
      have h1 : n⁻¹ * x ∈ ρ.ker := MonoidHom.mem_ker.mpr (by
        rw [map_mul, map_inv, en, inv_mul_cancel])
      have h2 := N.mul_mem hn (hker h1)
      rw [mul_inv_cancel_left] at h2
      exact (QuotientGroup.eq_one_iff x).mpr h2
  have hBf : (A.map ρ).map f = A.map (QuotientGroup.mk' N) := by
    rw [Subgroup.map_map, hfρ]
  have hsol : Group.IsSolvable (A.map ρ ⊓ f.ker : Subgroup X) := by
    have h1 : A.map ρ ⊓ f.ker ≤ (A ⊓ N).map ρ := by
      rintro y ⟨⟨a, ha, rfl⟩, hy⟩
      rw [SetLike.mem_coe, hfk] at hy
      obtain ⟨n, hn, e⟩ := hy
      have h2 : n⁻¹ * a ∈ ρ.ker := MonoidHom.mem_ker.mpr (by
        rw [map_mul, map_inv, e, inv_mul_cancel])
      have h3 := N.mul_mem hn (hker h2)
      rw [mul_inv_cancel_left] at h3
      exact ⟨a, ⟨ha, h3⟩, rfl⟩
    have : Group.IsSolvable ((A ⊓ N).map ρ) := by
      have := htop.solvable
      exact Group.isSolvable_of_surjective (f := ρ.subgroupMap (A ⊓ N))
        (ρ.subgroupMap_surjective _)
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h1)
  have hp : ⁅A.map ρ, A.map ρ⁆ = A.map ρ := by rw [← Subgroup.map_commutator, htop.perfect]
  exact topChief_congr hfk (SolvableLargeAux.topChief_of_surjective f hf (A.map ρ) hp
    (hBf.symm ▸ htop.minimal) (hBf.symm ▸ htop.nonabelian) (hBf.symm ▸ htop.centralizer)
    htop.phaseB hsol)

/-- The residual commutation passes to a quotient by a solvable kernel. -/
theorem residual_of_cover (p : ℕ) [Fact p.Prime] {U K : Type} [Group U] [Finite U] [Group K]
    [Finite K] (θ : U →* K) (hθ : Function.Surjective θ) (hθk : Group.IsSolvable θ.ker)
    (hU : ∀ (B C : Subgroup U) [B.Normal] [C.Normal], TopChief B C → ⁅B, C⁆ ≤ pCore p U)
    (B C : Subgroup K) [B.Normal] [C.Normal] (htop : TopChief B C) : ⁅B, C⁆ ≤ pCore p K := by
  set X : Subgroup U := B.comap θ with hX
  have hXn : X.Normal := Subgroup.Normal.comap inferInstance θ
  have hchar : (derivedLimit X).Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    unfold derivedLimit
    rw [Subgroup.comap_iInf]
    exact iInf_congr fun n =>
      Subgroup.characteristic_iff_comap_eq.mp (derivedSeries_characteristic _ n) φ
  set L : Subgroup U := (derivedLimit X).map X.subtype with hL
  have hLn : L.Normal := by
    rw [hL]
    exact ConjAct.normal_of_characteristic_of_normal
  have hLp : ⁅L, L⁆ = L := by
    rw [hL, ← Subgroup.map_commutator, LiftAux.derivedLimit_perfect]
  have hθL : L.map θ = B := by
    rw [hL, PGroupAux.map_derivedLimit_comap θ hθ X B hX,
      derivedLimit_of_perfect (PermBoundAux.perfect_type htop.perfect),
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  let f : U →* K ⧸ C := (QuotientGroup.mk' C).comp θ
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective C).comp hθ
  have hLf : L.map f = B.map (QuotientGroup.mk' C) := by rw [← Subgroup.map_map, hθL]
  have hfk : f.ker = C.comap θ := by
    change ((QuotientGroup.mk' C).comp θ).ker = _
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have hsol : Group.IsSolvable (L ⊓ f.ker : Subgroup U) := by
    have hle : L ⊓ f.ker ≤ (B ⊓ C).comap θ := fun x hx => by
      refine ⟨hθL ▸ Subgroup.mem_map_of_mem θ hx.1, ?_⟩
      have h1 : x ∈ C.comap θ := hfk ▸ hx.2
      exact h1
    have := PGroupAux.isSolvable_comap θ hθk _ htop.solvable
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  have htop' : TopChief L f.ker := SolvableLargeAux.topChief_of_surjective f hf L hLp
    (hLf.symm ▸ htop.minimal) (hLf.symm ▸ htop.nonabelian) (hLf.symm ▸ htop.centralizer)
    htop.phaseB hsol
  have h := hU L f.ker htop'
  have hC : f.ker.map θ = C := by rw [hfk, Subgroup.map_comap_eq_self_of_surjective hθ]
  have h1 := Subgroup.map_mono (f := θ) h
  rw [Subgroup.map_commutator, hθL, hC] at h1
  have := BlockAux.pCore_normal' (G := U) p
  exact h1.trans (CosetCSP.le_core p _ (Subgroup.Normal.map inferInstance _ hθ)
    ((BlockAux.pCore_isPGroup p).map θ))

/-! ## Automorphisms of small elementary abelian groups -/

/-- In the automorphism group of an elementary abelian group of order at most `74`, independent
perfect subgroups need two dimensions each. -/
theorem spread_mulAut (D : Type) [Group D] [Finite D] (p : ℕ) [Fact p.Prime]
    (hab : ∀ a b : D, a * b = b * a) (hp : ∀ a : D, a ^ p = 1) (hD : Nat.card D ≤ 74)
    (U : Subgroup (MulAut D)) (m : ℕ) (h : Spread U m) :
    ∃ d, Nat.card D = p ^ d ∧ 2 * m ≤ d ∧ d ≤ 6 := by
  have : Finite (MulAut D) := Finite.of_injective (fun f => (f : D → D)) DFunLike.coe_injective
  letI : CommGroup D := { (inferInstance : Group D) with mul_comm := hab }
  letI : Module (ZMod p) (Additive D) :=
    AddCommGroup.zmodModule (n := p) fun x => congrArg Additive.ofMul (hp x.toMul)
  have : Finite (Additive D) := inferInstanceAs (Finite D)
  set d := Module.finrank (ZMod p) (Additive D) with hd
  let e : Additive D ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    (Module.finBasis (ZMod p) (Additive D)).equivFun
  have h1 : Nat.card D = p ^ d := by
    have h0 : Nat.card (Additive D) = p ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact h0
  have hd6 : d ≤ 6 := by
    have h2 : 2 ^ d ≤ 74 :=
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le d).trans (h1 ▸ hD)
    by_contra h
    have h3 : 2 ^ 7 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let φ0 : MulAut D →* Perm (Additive D) :=
    { toFun := fun g => (g.toEquiv : D ≃ D)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ0 : Function.Injective φ0 := fun a b h =>
    MulEquiv.ext fun x => DFunLike.congr_fun h (Additive.ofMul x)
  let σ : U →* Perm (Fin d → ZMod p) :=
    e.toEquiv.permCongrHom.toMonoidHom.comp (φ0.comp U.subtype)
  have hσ : Function.Injective σ :=
    e.toEquiv.permCongrHom.injective.comp (hφ0.comp U.subtype_injective)
  have hsl : ∀ u, σ u ∈ semilinearGroup (ZMod p) (Fin d → ZMod p) := by
    intro u
    have hadd : ∀ x y, σ u (x + y) = σ u x + σ u y := by
      intro x y
      change e (φ0 u.1 (e.symm (x + y))) = e (φ0 u.1 (e.symm x)) + e (φ0 u.1 (e.symm y))
      rw [map_add e.symm, ← map_add e]
      exact congrArg e (map_mul (u.1 : MulAut D) _ _)
    refine ⟨hadd, RingEquiv.refl _, fun a v => ?_⟩
    exact ZMod.map_smul (AddMonoidHom.mk' (σ u) hadd) a v
  exact ⟨d, h1, semilinear p d (Or.inl (by omega)) σ hσ hsl h, hd6⟩

/-- The automorphism group of an elementary abelian group of order at most `74` is Phase A. -/
theorem phaseA_mulAut74 (hOut : SchreierConjecture) (D : Type) [Group D] [Finite D] (p : ℕ)
    [Fact p.Prime] (hab : ∀ a b : D, a * b = b * a) (hp : ∀ a : D, a ^ p = 1)
    (hD : Nat.card D ≤ 74) : IsPhaseA (MulAut D) := by
  have : Finite (MulAut D) := Finite.of_injective (fun f => (f : D → D)) DFunLike.coe_injective
  refine ResidualAux.phaseA_of_count hOut _ fun U => ?_
  obtain ⟨d, -, h2, h6⟩ := spread_mulAut D p hab hp hD U _
    (of_factors (X := U) (le_refl (Nat.card (Factors U))))
  omega

/-! ## Independent perfect subgroups of permutation groups -/

theorem three_mul_le_four_pow (m : ℕ) : 3 * m ≤ 2 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [Nat.mul_add, pow_add]
      ring
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    omega

/-- Perfect subgroups which move points, normalize each other and have solvable commutators need
three points each, on at most `74` points. -/
theorem three_mul_le_of_spread (n : ℕ) : n ≤ 74 → ∀ (α : Type) [Finite α], Nat.card α = n →
    ∀ (G : Type) [Group G] [Finite G] (f : G →* Perm α) (ι : Type) [Finite ι]
      (J : ι → Subgroup G), (∀ i, ⁅J i, J i⁆ = J i) → (∀ i, ∃ a ∈ J i, f a ≠ 1) →
      (∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i) →
      (∀ i j, i ≠ j → Group.IsSolvable ((⁅J i, J j⁆ : Subgroup G).map f)) →
      3 * Nat.card ι ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn α _ hα G0 _ _ f0 ι _ J0 hperf0 hne0 hnorm0 hsol0
    -- pass to the group of permutations generated by the images
    obtain ⟨M, hM⟩ : ∃ M : Subgroup (Perm α), M = ⨆ i, (J0 i).map f0 := ⟨_, rfl⟩
    have hle : ∀ i, (J0 i).map f0 ≤ M := fun i => hM ▸ le_iSup (fun i => (J0 i).map f0) i
    obtain ⟨J, hJ⟩ : ∃ J : ι → Subgroup M, ∀ i, J i = ((J0 i).map f0).subgroupOf M :=
      ⟨_, fun _ => rfl⟩
    have hJmap : ∀ i, (J i).map M.subtype = (J0 i).map f0 := fun i => by
      rw [hJ, Subgroup.map_subgroupOf_eq_of_le (hle i)]
    have hperf : ∀ i, ⁅J i, J i⁆ = J i := by
      intro i
      refine Subgroup.map_injective M.subtype_injective ?_
      rw [Subgroup.map_commutator, hJmap, ← Subgroup.map_commutator, hperf0]
    have hne : ∀ i, J i ≠ ⊥ := by
      intro i h
      obtain ⟨a, ha, h1⟩ := hne0 i
      have h2 : f0 a ∈ (J i).map M.subtype := (hJmap i).symm ▸ Subgroup.mem_map_of_mem f0 ha
      rw [h, Subgroup.map_bot, Subgroup.mem_bot] at h2
      exact h1 h2
    have hnormal : ∀ i, (J i).Normal := by
      intro i
      have key : M ≤ Subgroup.normalizer ((J0 i).map f0 : Set (Perm α)) := by
        rw [hM]
        refine iSup_le fun j => ?_
        rintro _ ⟨b, hb, rfl⟩
        refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨?_, ?_⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨b * a * b⁻¹, hnorm0 i j b hb a ha, by rw [map_mul, map_mul, map_inv]⟩
        · rintro ⟨a, ha, e⟩
          refine ⟨b⁻¹ * a * b, ?_, ?_⟩
          · have h := hnorm0 i j b⁻¹ (inv_mem hb) a ha
            rwa [inv_inv] at h
          · rw [map_mul, map_mul, map_inv, e]
            group
      refine ⟨fun x hx g => ?_⟩
      rw [hJ] at hx ⊢
      exact (Subgroup.mem_normalizer_iff.mp (key g.2) x.1).mp hx
    have hsol : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup M) := by
      intro i j hij
      have := hsol0 i j hij
      have e : (⁅J i, J j⁆ : Subgroup M).map M.subtype =
          (⁅J0 i, J0 j⁆ : Subgroup G0).map f0 := by
        rw [Subgroup.map_commutator, hJmap, hJmap, ← Subgroup.map_commutator]
      let g : (⁅J i, J j⁆ : Subgroup M) →* (⁅J0 i, J0 j⁆ : Subgroup G0).map f0 :=
        (M.subtype.comp (⁅J i, J j⁆ : Subgroup M).subtype).codRestrict _ fun x =>
          e ▸ Subgroup.mem_map_of_mem M.subtype x.2
      exact Group.isSolvable_of_isSolvable_injective (f := g) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    set f : M →* Perm α := M.subtype with hfdef
    have hf : Function.Injective f := M.subtype_injective
    have hmove : ∀ i, ∃ a ∈ J i, ∃ z, f a z ≠ z := by
      intro i
      obtain ⟨a, ha, h1⟩ : ∃ a ∈ J i, a ≠ 1 := by
        by_contra hc
        push Not at hc
        exact hne i ((Subgroup.eq_bot_iff_forall _).mpr hc)
      refine ⟨a, ha, ?_⟩
      by_contra hc
      push Not at hc
      exact h1 (hf (Equiv.ext fun z => by rw [map_one]; exact hc z))
    -- images in a smaller action
    have step : ∀ (β : Type) [Finite β], Nat.card β < n → ∀ (H : Type) [Group H] [Finite H]
        (g : H →* Perm β) (κ : Type) [Finite κ] (c : κ → ι), Function.Injective c →
        ∀ (e : H →* M), Function.Injective e → (∀ k, J (c k) ≤ e.range) →
        (∀ k, ∃ a ∈ (J (c k)).comap e, g a ≠ 1) → 3 * Nat.card κ ≤ Nat.card β := by
      intro β _ hlt H _ _ g κ _ c hc e he hrange hg
      have hmap : ∀ k, ((J (c k)).comap e).map e = J (c k) := fun k =>
        Subgroup.map_comap_eq_self (hrange k)
      refine ih _ hlt (by omega) β rfl H g κ (fun k => (J (c k)).comap e) (fun k => ?_) hg
        (fun k l b hb a ha => ?_) (fun k l hkl => ?_)
      · refine Subgroup.map_injective he ?_
        rw [Subgroup.map_commutator, hmap, hperf]
      · have := hnormal (c k)
        change e (b * a * b⁻¹) ∈ J (c k)
        rw [map_mul, map_mul, map_inv]
        exact (hnormal (c k)).conj_mem _ ha _
      · have := hsol _ _ (hc.ne hkl)
        have hle : (⁅(J (c k)).comap e, (J (c l)).comap e⁆ : Subgroup H).map e ≤
            ⁅J (c k), J (c l)⁆ := by
          rw [Subgroup.map_commutator, hmap, hmap]
        have : Group.IsSolvable (⁅(J (c k)).comap e, (J (c l)).comap e⁆ : Subgroup H) := by
          let u : (⁅(J (c k)).comap e, (J (c l)).comap e⁆ : Subgroup H) →*
              (⁅J (c k), J (c l)⁆ : Subgroup M) :=
            (e.comp (Subgroup.subtype _)).codRestrict _ fun x =>
              hle (Subgroup.mem_map_of_mem e x.2)
          exact Group.isSolvable_of_isSolvable_injective (f := u) fun a b h =>
            Subtype.ext (he (congrArg Subtype.val h :))
        exact Group.isSolvable_of_surjective (f := g.subgroupMap _) (g.subgroupMap_surjective _)
    by_cases ht : Trans f
    swap
    · -- sum over the orbits
      choose a ha z hz using hmove
      let s := orbSetoid f (⊤ : Subgroup M)
      have hs : ∀ (g : M) y, s y (f g y) := fun g y => ⟨g, Subgroup.mem_top g, rfl⟩
      have horb : ∀ q : Quotient s,
          3 * Nat.card {i // Quotient.mk s (z i) = q} ≤
            Nat.card {y // Quotient.mk s y = q} := by
        intro q
        have hinv : ∀ (g : M) y, Quotient.mk s y = q → Quotient.mk s (f g y) = q :=
          fun g y hy => (Quotient.sound (Setoid.symm' s (hs g y))).trans hy
        have hlt : Nat.card {y // Quotient.mk s y = q} < n := by
          obtain ⟨y, rfl⟩ := Quotient.exists_rep q
          obtain ⟨w, hw⟩ : ∃ w, Quotient.mk s w ≠ Quotient.mk s y := by
            by_contra hc
            push Not at hc
            refine ht fun x x' => ?_
            obtain ⟨g, -, hg⟩ : s x x' :=
              Quotient.exact ((hc x).trans (hc x').symm)
            exact ⟨g, hg⟩
          rw [← hα]
          exact Finite.card_subtype_lt (x := w) hw
        refine step _ hlt M (subAct f _ hinv) _ Subtype.val Subtype.val_injective
          (MonoidHom.id M) Function.injective_id (fun k x hx => ⟨x, rfl⟩) fun k => ?_
        refine ⟨a k.1, ha k.1, fun e => hz k.1 ?_⟩
        exact congrArg Subtype.val (DFunLike.congr_fun e ⟨z k.1, k.2⟩)
      have : Fintype (Quotient s) := Fintype.ofFinite _
      have e1 : Nat.card ι = ∑ q : Quotient s, Nat.card {i // Quotient.mk s (z i) = q} := by
        rw [← Nat.card_sigma]
        exact (Nat.card_congr (Equiv.sigmaFiberEquiv fun i => Quotient.mk s (z i))).symm
      have e2 : Nat.card α = ∑ q : Quotient s, Nat.card {y // Quotient.mk s y = q} := by
        rw [← Nat.card_sigma]
        exact (Nat.card_congr (Equiv.sigmaFiberEquiv fun y => Quotient.mk s y)).symm
      rw [e1, ← hα, e2, Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => horb q
    by_cases hc : ∀ i j, i ≠ j → ⁅J i, J j⁆ = ⊥
    · have h5 := PermExtAux.five_mul_card_le n α hα M f ι J hperf (fun i => by
        obtain ⟨a, ha, w, hw⟩ := hmove i
        exact ⟨a, ha, fun e => hw (by rw [e, Perm.one_apply])⟩) (fun i j hij a ha b hb => by
        have h1 : ⁅a, b⁆ ∈ (⊥ : Subgroup M) :=
          hc i j hij ▸ Subgroup.commutator_mem_commutator ha hb
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
        rw [← map_mul, ← map_mul, h1])
      omega
    push Not at hc
    obtain ⟨i0, j0, hij, hC⟩ := hc
    have := hnormal i0
    have := hnormal j0
    obtain ⟨D, hD, hDC⟩ := exists_minimalNormal_le (⁅J i0, J j0⁆ : Subgroup M) inferInstance hC
    have := hD.1
    have hDs : Group.IsSolvable D := by
      have := hsol i0 j0 hij
      exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hDC)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d0, hd0, hd01⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
    obtain ⟨y0, hy0⟩ : ∃ y, f d0 y ≠ y := by
      by_contra hc
      push Not at hc
      exact hd01 (hf (Equiv.ext fun y => by rw [map_one]; exact hc y))
    set s := orbSetoid f D with hs
    have hcount := card_eq_blocks f ht D y0
    rw [hα, ← hs] at hcount
    have hb2 : 2 ≤ Nat.card {y // s y0 y} := by
      have : Nontrivial {y // s y0 y} :=
        ⟨⟨y0, Setoid.refl' s y0⟩, ⟨f d0 y0, d0, hd0, rfl⟩,
          fun e => hy0 (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    rcases le_or_gt (Nat.card (Quotient s)) 1 with ht1 | ht2
    · -- `D` is regular
      have : Subsingleton (Quotient s) := Finite.card_le_one_iff_subsingleton.mp ht1
      have htr : ∀ x y, ∃ d ∈ D, f d x = y := fun x y =>
        Quotient.exact (Subsingleton.elim (α := Quotient s) (Quotient.mk s x) (Quotient.mk s y))
      obtain ⟨hcard, hcent⟩ := regular_data f hf D hab htr y0
      let κ : M →* MulAut D := MulAut.conjNormal
      have hker : ∀ g, κ g = 1 → g ∈ D := fun g h1 => hcent g fun d hd => by
        have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨d, hd⟩)
        rw [MulAut.conjNormal_apply] at h2
        exact mul_inv_eq_iff_eq_mul.mp h2
      have hsur : Function.Surjective κ.rangeRestrict := κ.rangeRestrict_surjective
      have hsp : Spread κ.range (Nat.card ι) := by
        have : Fintype ι := Fintype.ofFinite ι
        let c : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
        refine ⟨fun k => (J (c k)).map κ.rangeRestrict, fun k => ?_, fun k h => ?_,
          fun k l b hb a ha => ?_, fun k l hkl => ?_⟩
        · rw [← Subgroup.map_commutator, hperf]
        · refine hne (c k) ?_
          change (J (c k)).map κ.rangeRestrict = ⊥ at h
          have hle : J (c k) ≤ D := fun x hx => by
            have h1 : κ.rangeRestrict x ∈ (J (c k)).map κ.rangeRestrict :=
              Subgroup.mem_map_of_mem _ hx
            rw [h, Subgroup.mem_bot] at h1
            exact hker x (congrArg Subtype.val h1)
          refine eq_bot_iff.mpr (hperf (c k) ▸ Subgroup.commutator_le.mpr fun x hx y hy => ?_)
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact hab x (hle hx) y (hle hy)
        · have : ((J (c k)).map κ.rangeRestrict).Normal :=
            Subgroup.Normal.map (hnormal (c k)) _ hsur
          exact this.conj_mem a ha b
        · have := hsol _ _ (c.injective.ne hkl)
          rw [← Subgroup.map_commutator]
          exact Group.isSolvable_of_surjective (f := κ.rangeRestrict.subgroupMap _)
            (κ.rangeRestrict.subgroupMap_surjective _)
      obtain ⟨d, h1, h2, -⟩ := spread_mulAut D p (fun a b => Subtype.ext (hab a a.2 b b.2))
        (fun a => Subtype.ext (hpow a a.2)) (by omega) κ.range _ hsp
      have h3 : 2 ^ (2 * Nat.card ι) ≤ p ^ d :=
        (Nat.pow_le_pow_right (by norm_num) h2).trans (Nat.pow_le_pow_left hp.two_le d)
      have := three_mul_le_four_pow (Nat.card ι)
      omega
    -- several blocks
    let π := blockAct f D
    have hblocks : Nat.card (Quotient s) < n := by
      have h1 := Nat.mul_le_mul_left (Nat.card (Quotient s)) hb2
      omega
    have hblock : Nat.card {y // s y0 y} < n := by
      have h1 := Nat.mul_le_mul_right (Nat.card {y // s y0 y}) ht2
      omega
    have h1 : 3 * Nat.card {i // ∃ a ∈ J i, π a ≠ 1} ≤ Nat.card (Quotient s) :=
      step _ hblocks M π _ Subtype.val Subtype.val_injective (MonoidHom.id M)
        Function.injective_id (fun k x hx => ⟨x, rfl⟩) fun k => k.2
    have h0 : 3 * Nat.card {i // ¬ ∃ a ∈ J i, π a ≠ 1} ≤ Nat.card {y // s y0 y} := by
      have hfix : ∀ (g : π.ker) y, s y0 y → s y0 (f g.1 y) := by
        intro g y hy
        have h2 : Quotient.mk s (f g.1 y) = Quotient.mk s y :=
          DFunLike.congr_fun (MonoidHom.mem_ker.mp g.2) (Quotient.mk s y)
        exact Setoid.trans' s hy (Setoid.symm' s (Quotient.exact h2))
      refine step _ hblock π.ker (subAct (f.comp π.ker.subtype) _ hfix) _ Subtype.val
        Subtype.val_injective π.ker.subtype π.ker.subtype_injective (fun k x hx => ?_)
        fun k => ?_
      · have h2 : x ∈ π.ker := by
          by_contra h
          exact k.2 ⟨x, hx, h⟩
        exact ⟨⟨x, h2⟩, rfl⟩
      · obtain ⟨a, ha, w, hw⟩ := hmove k.1
        obtain ⟨g, hg⟩ := ht w y0
        have ha' : g * a * g⁻¹ ∈ J k.1 := (hnormal k.1).conj_mem a ha g
        have h2 : g * a * g⁻¹ ∈ π.ker := by
          by_contra h
          exact k.2 ⟨_, ha', h⟩
        refine ⟨⟨_, h2⟩, ha', fun e => hw ?_⟩
        have h3 : f (g * a * g⁻¹) y0 = y0 := by
          have h4 := DFunLike.congr_fun e (⟨y0, Setoid.refl' s y0⟩ : {y // s y0 y})
          exact congrArg Subtype.val h4
        rw [apply_mul', apply_mul', ← hg, apply_inv_apply] at h3
        exact (f g).injective h3
    have e1 : Nat.card {i // ∃ a ∈ J i, π a ≠ 1} +
        Nat.card {i // ¬ ∃ a ∈ J i, π a ≠ 1} = Nat.card ι := by
      classical
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _)
    have h2 : Nat.card (Quotient s) + Nat.card {y // s y0 y} ≤ n := by
      rw [hcount]
      exact Nat.add_le_mul ht2 hb2
    omega

/-- No group of permutations of at most `74` points has twenty-five independent perfect
subgroups. -/
theorem no_spread_perm74 {α : Type} [Finite α] (hα : Nat.card α ≤ 74) (G : Type) [Group G]
    [Finite G] (f : G →* Perm α) (hf : Function.Injective f) : ¬ Spread G 25 := by
  rintro ⟨J, h1, h2, h3, h4⟩
  have h := three_mul_le_of_spread (Nat.card α) hα α rfl G f (Fin 25) J h1 (fun i => ?_)
    (fun i j b hb a ha => h3 i j b hb a ha) (fun i j hij => ?_)
  · rw [Nat.card_fin] at h
    omega
  · obtain ⟨a, ha, ha1⟩ : ∃ a ∈ J i, a ≠ 1 := by
      by_contra hc
      push Not at hc
      exact h2 i ((Subgroup.eq_bot_iff_forall _).mpr hc)
    exact ⟨a, ha, fun e => ha1 (hf (e.trans (map_one f).symm))⟩
  · have := h4 i j hij
    exact Group.isSolvable_of_surjective (f := f.subgroupMap _) (f.subgroupMap_surjective _)

/-! ## The residual commutator on at most `74` points -/

/-- The statement for sets of `n` points. -/
def Residual (n : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (α : Type) [Finite α], Nat.card α = n →
    ∀ (f : H →* Perm α), Function.Injective f → ∀ (A N : Subgroup H) [A.Normal] [N.Normal],
      TopChief A N → IsPGroup 2 (⁅A, N⁆ : Subgroup H)

/-- An action which is not transitive: reduce to the orbits. -/
theorem residual_intransitive (n : ℕ) (ih : ∀ m < n, Residual m) (H : Type) [Group H]
    [Finite H] (α : Type) [Finite α] (hα : Nat.card α = n) (f : H →* Perm α)
    (hf : Function.Injective f) (ht : ¬ Trans f) (A N : Subgroup H) [A.Normal] [N.Normal]
    (htop : TopChief A N) : IsPGroup 2 (⁅A, N⁆ : Subgroup H) := by
  refine isPGroup_of_pointwise f hf 2 _ fun x hx z => ?_
  set ρ := orbitAct f z with hρ
  rcases le_or_le_of_topChief A N htop ρ.ker with h | h
  · have hsur : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
    have : (A.map ρ.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
    have : (N.map ρ.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
    have T := topChief_image ρ.rangeRestrict hsur A N htop (by rwa [MonoidHom.ker_rangeRestrict])
    have hlt := hα ▸ orbit_lt f ht z
    have h1 := ih _ hlt ρ.range _ rfl ρ.range.subtype ρ.range.subtype_injective _ _ T
    have hx1 : ρ.rangeRestrict x ∈
        (⁅A.map ρ.rangeRestrict, N.map ρ.rangeRestrict⁆ : Subgroup ρ.range) := by
      rw [← Subgroup.map_commutator]
      exact Subgroup.mem_map_of_mem _ hx
    obtain ⟨k, hk⟩ := h1 ⟨_, hx1⟩
    have hk' : ρ (x ^ 2 ^ k) = 1 := by
      rw [map_pow]
      exact congrArg (fun w : (⁅A.map ρ.rangeRestrict, N.map ρ.rangeRestrict⁆ :
        Subgroup ρ.range) => w.1.1) hk
    refine ⟨k, ?_⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hk' ⟨z, mem_orbit_self f z⟩)
  · have h1 : x ∈ ρ.ker :=
      Subgroup.commutator_le_left ρ.ker N (Subgroup.commutator_mono h le_rfl hx)
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    exact congrArg Subtype.val
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp h1) ⟨z, mem_orbit_self f z⟩)

/-- For a group of permutations of at most `74` points, `[A, N]` is a `2`-group for every top
chief factor `(A, N)`. -/
theorem residual_perm (hOut : SchreierConjecture) (n : ℕ) : n ≤ 74 → Residual n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn H _ _ α _ hα f hf A N _ _ htop
    have ih' : ∀ m < n, Residual m := fun m hm => ih m hm (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases ht : Trans f
    swap
    · exact residual_intransitive n ih' H α hα f hf ht A N htop
    have hAN : (⁅A, N⁆ : Subgroup H) ≤ ⁅A, A ⊓ N⁆ :=
      SolvableLargeAux.commutator_le_inf A N htop.perfect
    obtain ⟨W, hW⟩ : ∃ W : Subgroup H, W = A ⊓ N := ⟨_, rfl⟩
    have hWn : W.Normal := hW ▸ inferInstance
    have hWA : W ≤ A := hW ▸ inf_le_left
    have hWN : W ≤ N := hW ▸ inf_le_right
    have hWs : Group.IsSolvable W := hW ▸ htop.solvable
    rw [← hW] at hAN
    suffices h : IsPGroup 2 (⁅A, W⁆ : Subgroup H) from h.to_le hAN
    by_cases hW0 : W = ⊥
    · rw [hW0, Subgroup.commutator_bot_right]
      exact IsPGroup.of_bot
    obtain ⟨D, hD, hDW⟩ := exists_minimalNormal_le W hWn hW0
    have := hD.1
    have hDs : Group.IsSolvable D :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hDW)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d0, hd0, hd01⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
    obtain ⟨y0, hy0⟩ : ∃ y, f d0 y ≠ y := by
      by_contra hc
      push Not at hc
      exact hd01 (hf (Equiv.ext fun y => by rw [map_one]; exact hc y))
    set s := orbSetoid f D with hs
    have hcount : ∀ z, n = Nat.card (Quotient s) * Nat.card {y // s z y} := by
      intro z
      have h := card_eq_blocks f ht D z
      rwa [hα, ← hs] at h
    have hb2 : 2 ≤ Nat.card {y // s y0 y} := by
      have : Nontrivial {y // s y0 y} :=
        ⟨⟨y0, Setoid.refl' s y0⟩, ⟨f d0 y0, d0, hd0, rfl⟩,
          fun e => hy0 (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    have htpos : 0 < Nat.card (Quotient s) := by
      have : Nonempty (Quotient s) := ⟨Quotient.mk s y0⟩
      exact Nat.card_pos
    have hbz : ∀ z, Nat.card {y // s z y} = Nat.card {y // s y0 y} := fun z =>
      Nat.eq_of_mul_eq_mul_left htpos ((hcount z).symm.trans (hcount y0))
    set π := blockAct f D with hπ
    rcases le_or_le_of_topChief A N htop π.ker with hM | hM
    · -- the block action sees the quotient
      have hsur : Function.Surjective π.rangeRestrict := π.rangeRestrict_surjective
      have : (A.map π.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
      have : (N.map π.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
      have T := topChief_image π.rangeRestrict hsur A N htop
        (by rwa [MonoidHom.ker_rangeRestrict])
      have h25 : 25 ≤ Nat.card (Quotient s) := by
        by_contra h
        refine T.phaseB (phaseA_of_surjective (QuotientGroup.mk' _)
          (QuotientGroup.mk'_surjective _) ?_)
        exact ResidualAux.phaseA_subgroup
          (SectionsAAux.phaseA_perm hOut (Quotient s) (by omega)) _
      have hb : Nat.card {y // s y0 y} = 2 := by
        have h1 := Nat.mul_le_mul_right (Nat.card {y // s y0 y}) h25
        have := hcount y0
        omega
      have htn : Nat.card (Quotient s) < n := by
        have := hcount y0
        rw [hb] at this
        omega
      have h1 := ih' _ htn π.range _ rfl π.range.subtype π.range.subtype_injective _ _ T
      have hsq : ∀ g ∈ π.ker, g ^ 2 = 1 := by
        intro g hg
        refine hf (Equiv.ext fun z => ?_)
        have hfix : ∀ (g : π.ker) y, s z y → s z (f g.1 y) := by
          intro g y hy
          have h2 : Quotient.mk s (f g.1 y) = Quotient.mk s y :=
            DFunLike.congr_fun (MonoidHom.mem_ker.mp g.2) (Quotient.mk s y)
          exact Setoid.trans' s hy (Setoid.symm' s (Quotient.exact h2))
        let r : π.ker →* Perm {y // s z y} := subAct (f.comp π.ker.subtype) _ hfix
        have h2 : Nat.card (Perm {y // s z y}) = 2 := by
          rw [Nat.card_perm, hbz z, hb]
          rfl
        have h3 : r ⟨g, hg⟩ ^ 2 = 1 := h2 ▸ pow_card_eq_one'
        have h4 : r (⟨g, hg⟩ ^ 2) = 1 := by rw [map_pow, h3]
        rw [map_one]
        exact congrArg Subtype.val (DFunLike.congr_fun h4 ⟨z, Setoid.refl' s z⟩)
      rintro ⟨x, hx⟩
      have hx1 : π.rangeRestrict x ∈
          (⁅A.map π.rangeRestrict, N.map π.rangeRestrict⁆ : Subgroup π.range) := by
        rw [← Subgroup.map_commutator]
        exact Subgroup.mem_map_of_mem _
          (Subgroup.commutator_mono le_rfl hWN hx)
      obtain ⟨k, hk⟩ := h1 ⟨_, hx1⟩
      have hk' : x ^ 2 ^ k ∈ π.ker := by
        refine MonoidHom.mem_ker.mpr ?_
        rw [map_pow]
        exact congrArg (fun w : (⁅A.map π.rangeRestrict, N.map π.rangeRestrict⁆ :
          Subgroup π.range) => w.1.1) hk
      refine ⟨k + 1, Subtype.ext ?_⟩
      change x ^ 2 ^ (k + 1) = 1
      rw [pow_succ, pow_mul]
      exact hsq _ hk'
    -- `A` keeps every block
    rcases le_or_gt (Nat.card (Quotient s)) 1 with ht1 | ht2
    · -- one block: `D` is regular, and the quotient embeds in its automorphisms
      exfalso
      have : Subsingleton (Quotient s) := Finite.card_le_one_iff_subsingleton.mp ht1
      have htr : ∀ x y, ∃ d ∈ D, f d x = y := fun x y =>
        Quotient.exact (Subsingleton.elim (α := Quotient s) (Quotient.mk s x) (Quotient.mk s y))
      obtain ⟨hcard, hcent⟩ := regular_data f hf D hab htr y0
      let κ : H →* MulAut D := MulAut.conjNormal
      have hker : κ.ker ≤ N := fun g h1 => hWN (hDW (hcent g fun d hd => by
        have h2 := congrArg Subtype.val
          (DFunLike.congr_fun (MonoidHom.mem_ker.mp h1) ⟨d, hd⟩)
        rw [MulAut.conjNormal_apply] at h2
        exact mul_inv_eq_iff_eq_mul.mp h2))
      have haut : IsPhaseA (MulAut D) := phaseA_mulAut74 hOut D p
        (fun a b => Subtype.ext (hab a a.2 b b.2)) (fun a => Subtype.ext (hpow a a.2))
        (by omega)
      have h1 : IsPhaseA (H ⧸ κ.ker) := by
        have h2 : IsPhaseA κ.range := ResidualAux.phaseA_subgroup haut _
        exact phaseA_of_surjective (QuotientGroup.quotientKerEquivRange κ).symm.toMonoidHom
          (QuotientGroup.quotientKerEquivRange κ).symm.surjective h2
      let g := QuotientGroup.map κ.ker N (MonoidHom.id H) hker
      have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective N).comp Function.surjective_id) _
      exact htop.phaseB (phaseA_of_surjective g hg h1)
    have hkeep : ∀ (g : π.ker) z y, s z y → s z (f g.1 y) := by
      intro g z y hy
      have h2 : Quotient.mk s (f g.1 y) = Quotient.mk s y :=
        DFunLike.congr_fun (MonoidHom.mem_ker.mp g.2) (Quotient.mk s y)
      exact Setoid.trans' s hy (Setoid.symm' s (Quotient.exact h2))
    by_cases hb14 : Nat.card {y // s y0 y} ≤ 14
    · -- small blocks: `A ∩ N` is a `2`-group
      refine isPGroup_of_pointwise f hf 2 _ fun x hx z => ?_
      have hxW : x ∈ W := Subgroup.commutator_le_right A W hx
      have hxA : x ∈ A := hWA hxW
      let r : A →* Perm {y // s z y} := subAct (f.comp A.subtype) _
        fun a y hy => hkeep ⟨a.1, hM a.2⟩ z y hy
      have : Group.IsSolvable (W.subgroupOf A) := by
        let g : W.subgroupOf A →* W :=
          (A.subtype.comp (W.subgroupOf A).subtype).codRestrict W fun w => w.2
        exact Group.isSolvable_of_isSolvable_injective (f := g) fun a b e =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
      have h1 := fourteen _ A (perfect_type htop.perfect) (W.subgroupOf A) this _ rfl
        (by rw [hbz z]; exact hb14) r
      obtain ⟨k, hk⟩ := h1 ⟨r ⟨x, hxA⟩, Subgroup.mem_map_of_mem r
        (show (⟨x, hxA⟩ : A) ∈ W.subgroupOf A from hxW)⟩
      have hk' : r (⟨x, hxA⟩ ^ 2 ^ k) = 1 := by
        rw [map_pow]
        exact congrArg Subtype.val hk
      refine ⟨k, ?_⟩
      exact congrArg Subtype.val (DFunLike.congr_fun hk' ⟨z, Setoid.refl' s z⟩)
    · -- large blocks: at most four of them
      have ht4 : Nat.card (Quotient s) ≤ 4 := by
        have h1 := Nat.mul_le_mul_left (Nat.card (Quotient s))
          (show 15 ≤ Nat.card {y // s y0 y} by omega)
        have := hcount y0
        omega
      have hq : Group.IsSolvable (H ⧸ π.ker) := by
        have : Group.IsSolvable (Perm (Quotient s)) := Equiv.Perm.isSolvable ht4
        exact Group.isSolvable_of_isSolvable_injective
          (f := QuotientGroup.kerLift π) (QuotientGroup.kerLift_injective π)
      have hint : ¬ Trans (f.comp π.ker.subtype) := by
        intro h
        have : Nontrivial (Quotient s) := Finite.one_lt_card_iff_nontrivial.mp ht2
        obtain ⟨q, q', hqq⟩ := exists_pair_ne (Quotient s)
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨x', rfl⟩ := Quotient.exists_rep q'
        obtain ⟨g, hg⟩ := h x x'
        exact hqq (Quotient.sound (hg ▸ hkeep g x x (Setoid.refl' s x)))
      have hsub : ∀ (B C : Subgroup π.ker) [B.Normal] [C.Normal], TopChief B C →
          ⁅B, C⁆ ≤ pCore 2 π.ker := by
        intro B C _ _ h
        exact CosetCSP.le_core 2 _ inferInstance
          (residual_intransitive n ih' π.ker α hα (f.comp π.ker.subtype)
            (hf.comp π.ker.subtype_injective) hint B C h)
      have h0 := SolvableLargeAux.commutator_le_of_normal 2 H π.ker hq hsub A N htop hM
      have h1 : (⁅A, W⁆ : Subgroup H) ≤ (pCore 2 π.ker).map π.ker.subtype := by
        refine le_trans ?_ (Subgroup.map_mono h0)
        rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hM,
          Subgroup.subgroupOf_map_subtype]
        exact Subgroup.commutator_mono le_rfl (le_inf hWN (hWA.trans hM))
      exact ((BlockAux.pCore_isPGroup 2).map π.ker.subtype).to_le h1

/-! ## The sections -/

/-- A group which acts on at most `74` points with a `2`-group as kernel. -/
theorem cover_data (hOut : SchreierConjecture) (m : ℕ) (hm : m ≤ 74) (U : Type) [Group U]
    [Finite U] (ρ : U →* Perm (Fin m)) (hρ : IsPGroup 2 ρ.ker) :
    FactorCommutativity U (pCore 2 U) ∧ ¬ Spread U 25 ∧
      ∀ (B C : Subgroup U) [B.Normal] [C.Normal], TopChief B C → ⁅B, C⁆ ≤ pCore 2 U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsur : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
  have hker : IsPGroup 2 ρ.rangeRestrict.ker := by rwa [MonoidHom.ker_rangeRestrict]
  have hks : Group.IsSolvable ρ.rangeRestrict.ker := PGroupAux.isSolvable_of_pGroup 2 hker
  have hcard : Nat.card (Fin m) ≤ 74 := by
    rw [Nat.card_fin]
    exact hm
  refine ⟨?_, fun h => ?_, fun B C _ _ htop => ?_⟩
  · exact PGroupAux.factorCommutativity_of_pKernel 2 ρ.rangeRestrict hsur hker
      (lem_5_4_2_bound74_proved m hm ρ.range)
  · exact no_spread_perm74 hcard ρ.range ρ.range.subtype ρ.range.subtype_injective
      (spread_of_solvableKernel ρ.rangeRestrict hks h)
  · have hle : ρ.rangeRestrict.ker ≤ C := by
      rcases le_or_le_of_topChief B C htop ρ.rangeRestrict.ker with h | h
      · exact h
      have : Group.IsSolvable B :=
        Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)
      have h0 := LiftAux.eq_bot_of_perfect_solvable htop.perfect
      exact absurd (by rw [h0, Subgroup.map_bot]) htop.minimal.2.1
    have : (B.map ρ.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
    have : (C.map ρ.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hsur
    have T := topChief_image ρ.rangeRestrict hsur B C htop hle
    have h1 := residual_perm hOut m hm ρ.range (Fin m) (Nat.card_fin m) ρ.range.subtype
      ρ.range.subtype_injective _ _ T
    rw [← Subgroup.map_commutator] at h1
    exact CosetCSP.le_core 2 _ inferInstance
      ((h1.comap_of_ker_isPGroup ρ.rangeRestrict hker).to_le (Subgroup.le_comap_map _ _))

/-- The induction over sections applies to a finite group with a normal `2`-subgroup whose
quotient is a group of permutations of at most `74` points. -/
theorem layered_two_by_perm74 (hOut : SchreierConjecture) (G : Type) [Group G] [Finite G]
    (Z : Subgroup G) [Z.Normal] (hZ : IsPGroup 2 Z) (m : ℕ) (hm : m ≤ 74)
    (f : G ⧸ Z →* Equiv.Perm (Fin m)) (hf : Function.Injective f) : LargeAux.Layered G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have data : ∀ (H : Subgroup G) (K : Type) [Group K] [Finite K] (ψ : H →* K),
      Function.Surjective ψ → FactorCommutativity K (pCore 2 K) ∧ ¬ Spread K 25 ∧
        ∀ (B C : Subgroup K) [B.Normal] [C.Normal], TopChief B C → ⁅B, C⁆ ≤ pCore 2 K := by
    intro H K _ _ ψ hψ
    obtain ⟨M, hMs, hMk⟩ := OneSlotAux.exists_cover ψ hψ
    let ρ : M →* Perm (Fin m) :=
      f.comp ((QuotientGroup.mk' Z).comp (H.subtype.comp M.subtype))
    have hρ : IsPGroup 2 ρ.ker := by
      have hle : ρ.ker ≤ Z.comap (H.subtype.comp M.subtype) := fun x hx =>
        (QuotientGroup.eq_one_iff (N := Z) ((H.subtype.comp M.subtype) x)).mp
          (hf ((MonoidHom.mem_ker.mp hx).trans (map_one f).symm))
      have hinj : Function.Injective (H.subtype.comp M.subtype) :=
        H.subtype_injective.comp M.subtype_injective
      exact (hZ.comap_of_injective (H.subtype.comp M.subtype) hinj).to_le hle
    obtain ⟨h1, h2, h3⟩ := cover_data hOut m hm M ρ hρ
    have := hMk
    refine ⟨SolvableOverAux.fc_pCore_of_surjective 2 (ψ.comp M.subtype) hMs h1, fun h => ?_,
      fun B C _ _ htop => residual_of_cover 2 (ψ.comp M.subtype) hMs hMk h3 B C htop⟩
    exact h2 (of_surjective (ψ.comp M.subtype) hMs h)
  refine ⟨fun H K _ _ ψ hψ => ?_, fun s _ => (data s.H s.Grp (QuotientGroup.mk' s.N)
    (QuotientGroup.mk'_surjective s.N)).2.1, fun s B C _ _ h => ?_⟩
  · exact ⟨pCore 2 K, BlockAux.pCore_normal' 2, (BlockAux.pCore_isPGroup 2).isNilpotent,
      (data H K ψ hψ).1⟩
  · exact ⟨pCore 2 s.Grp, BlockAux.pCore_normal' 2, (BlockAux.pCore_isPGroup 2).isNilpotent,
      (data s.H s.Grp (QuotientGroup.mk' s.N) (QuotientGroup.mk'_surjective s.N)).2.2 B C h⟩

end PermLargeAux

/-- Theorem 8.4 in family form, given Schreier's conjecture: finitely many finite groups, each
with a normal `2`-subgroup whose quotient is a group of permutations of at most `74` points, are
solved together at every arity. The alternating and symmetric groups of degree at most `74` are
such groups (with trivial `2`-subgroup), and so are their double covers. -/
theorem thm_8_4_proved (hOut : SchreierConjecture) {κ : Type} [Finite κ] (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (Z : ∀ c, Subgroup (G c)) [∀ c, (Z c).Normal]
    (hZ : ∀ c, IsPGroup 2 (Z c)) (n : κ → ℕ) (hn : ∀ c, n c ≤ 74)
    (f : ∀ c, G c ⧸ Z c →* Equiv.Perm (Fin (n c))) (hf : ∀ c, Function.Injective (f c))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  have h := fun c => PermLargeAux.layered_two_by_perm74 hOut (G c) (Z c) (hZ c) (n c) (hn c)
    (f c) (hf c)
  exact NilSectionAux.solves_family_of_nilpotent_residual hOut G (fun c => (h c).factors)
    (fun c => (h c).spread) (fun c => (h c).residual) r hr

end CosetCSP
