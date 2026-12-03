/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.GroupRows

/-! # Group-theoretic ingredients of the central and radical lifting arguments -/

namespace CosetCSP

open Subgroup

/-- Lemma 4.1(1), simple intersection. -/
theorem lem_4_1_1_proved {G S : Type} [Group G] [Group S] [IsSimpleGroup S]
    (hS : ¬ ∀ a b : S, a * b = b * a) (φ : G →* S) (hφ : Function.Surjective φ) {t : ℕ}
    (N : Fin t → Subgroup G) (hN : ∀ i, (N i).Normal) (hbot : ⨅ i, N i = ⊥) :
    ∃ i, (N i).map φ = ⊥ := by
  classical
  by_contra! hn
  have htop (i : Fin t) : (N i).map φ = ⊤ := by
    have := (hN i).map φ hφ
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left (hn i)
  have hperf : commutator S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left fun he =>
      hS ((commutator_eq_bot_iff S).mp he).is_comm.comm
  have himage (s : Finset (Fin t)) : (s.inf N).Normal ∧ (s.inf N).map φ = ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp [Subgroup.map_top, φ.range_eq_top_of_surjective hφ]
    | insert i s hi ih =>
      rw [Finset.inf_insert]
      have := ih.1
      refine ⟨inferInstance, top_unique ?_⟩
      calc
        ⊤ = ⁅(N i).map φ, (s.inf N).map φ⁆ := by rw [htop, ih.2]; exact hperf.symm
        _ = (⁅N i, s.inf N⁆).map φ := (Subgroup.map_commutator _ _ _).symm
        _ ≤ _ := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  have hh := (himage Finset.univ).2
  rw [Finset.inf_univ_eq_iInf, hbot, Subgroup.map_bot] at hh
  exact bot_ne_top hh

/-- For each vector there is a group-algebra element of augmentation one that kills it.
Indeed, in the cyclic module of the vector, the augmentation ideal has trivial quotient action. -/
private theorem augmentation_one_kills {M W : Type} [Group M] {p : ℕ} [Fact p.Prime]
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction M W]
    (hW : ∀ U U' : Submodule (ZMod p) W, (∀ (g : M), ∀ u ∈ U, g • u ∈ U) →
      (∀ (g : M), ∀ u ∈ U', g • u ∈ U') → U < U' → ∃ (g : M), ∃ u ∈ U', g • u - u ∉ U)
    (ρ : Representation (ZMod p) M W) (hρ : ∀ g w, ρ g w = g • w)
    (w : W) :
    ∃ b : MonoidAlgebra (ZMod p) M,
      MonoidAlgebra.lift (ZMod p) (ZMod p) M 1 b = 1 ∧ ρ.asAlgebraHom b w = 0 := by
  let R := ZMod p
  let A := MonoidAlgebra (ZMod p) M
  let ε := MonoidAlgebra.lift R R M (1 : M →* R)
  let ev : A →ₗ[R] W := (LinearMap.applyₗ (R := R) w).comp ρ.asAlgebraHom.toLinearMap
  let U := (LinearMap.ker ε.toLinearMap).map ev
  let U' := LinearMap.range ev
  let s := MonoidAlgebra.of R M
  have aug (g : M) : ε (s g) = 1 := MonoidAlgebra.lift_of _ _
  have act (g : M) (a : A) : ev (s g * a) = g • ev a := by
    change ρ.asAlgebraHom (s g * a) w = g • ρ.asAlgebraHom a w
    rw [map_mul, Module.End.mul_apply, ρ.asAlgebraHom_of, hρ]
  have stable (g : M) (u : W) (hu : u ∈ U) : g • u ∈ U := by
    obtain ⟨a, ha, rfl⟩ := hu
    refine ⟨s g * a, ?_, act g a⟩
    change ε a = 0 at ha
    change ε _ = 0
    rw [map_mul, ha, mul_zero]
  have stable' (g : M) (u : W) (hu : u ∈ U') : g • u ∈ U' := by
    obtain ⟨a, rfl⟩ := hu
    exact ⟨s g * a, act g a⟩
  have hle : U ≤ U' := by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  have heq : U = U' := by
    by_contra hne
    obtain ⟨g, u, ⟨a, rfl⟩, hbad⟩ := hW U U' stable stable' (lt_of_le_of_ne hle hne)
    apply hbad
    refine ⟨s g * a - a, ?_, by rw [map_sub, act]⟩
    change ε _ = 0
    rw [map_sub, map_mul, aug, one_mul, sub_self]
  have hw : w ∈ U := by
    rw [heq]
    exact ⟨1, by change ρ.asAlgebraHom 1 w = w; simp⟩
  obtain ⟨a, ha, hva⟩ := hw
  change ε a = 0 at ha
  change ρ.asAlgebraHom a w = w at hva
  refine ⟨1 - a, ?_, ?_⟩
  · change ε (1 - a) = 1
    rw [map_sub, map_one, ha, sub_zero]
  · rw [map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply, hva, sub_self]

/-- Lemma 4.1(2), an augmentation element acts as the identity on the whole module. -/
theorem lem_4_1_2_proved (M : Type) [Group M] (p : ℕ) [Fact p.Prime] (W : Type)
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] [DistribMulAction M W]
    (hW : ∀ U U' : Submodule (ZMod p) W, (∀ (g : M), ∀ u ∈ U, g • u ∈ U) →
      (∀ (g : M), ∀ u ∈ U', g • u ∈ U') → U < U' → ∃ (g : M), ∃ u ∈ U', g • u - u ∉ U) :
    ∃ c : M →₀ ZMod p, ∀ w : W, (c.sum fun g a => a • (g • w - w)) = w := by
  classical
  let R := ZMod p
  have : SMulCommClass M (ZMod p) W :=
    ⟨fun g c w => ZMod.map_smul (DistribSMul.toAddMonoidHom W g) c w⟩
  let ρ := Representation.ofDistribMulAction R M W
  let ε := MonoidAlgebra.lift R R M (1 : M →* R)
  -- Multiplying on the left preserves the vectors already killed.
  have kill (s : Finset W) : ∃ b : MonoidAlgebra R M, ε b = 1 ∧
      ∀ w ∈ s, ρ.asAlgebraHom b w = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, map_one _, by simp⟩
    | insert v s _ ih =>
      obtain ⟨b, hb, hbs⟩ := ih
      obtain ⟨a, ha, hav⟩ := augmentation_one_kills hW ρ (fun _ _ => rfl) (ρ.asAlgebraHom b v)
      refine ⟨a * b, by rw [map_mul, hb, ha, mul_one], ?_⟩
      intro w hw
      rw [map_mul, Module.End.mul_apply]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hav
      · rw [hbs w hw, map_zero]
  let := Fintype.ofFinite W
  obtain ⟨b, hb, hbw⟩ := kill Finset.univ
  let c := 1 - b
  have hc : ε c = 0 := by simp [c, hb]
  have hcact (w : W) : ρ.asAlgebraHom c w = w := by simp [c, hbw w (Finset.mem_univ w)]
  refine ⟨c.coeff, fun w => ?_⟩
  have hsum : c.coeff.sum (fun _ a => a) = 0 := by
    simpa [ε, MonoidAlgebra.lift_apply] using hc
  have hact := hcact w
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply] at hact
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
    Representation.ofDistribMulAction_apply_apply, ρ] at hact
  simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  change (∑ g ∈ c.coeff.support, c.coeff g • (g • w)) - c.coeff.sum (fun _ a => a) • w = w
  rw [hsum, zero_smul, sub_zero]
  exact hact


/-- Corollary 4.5, perfect-centralizer lifting. -/
theorem cor_4_5_proved {K : Type} [Group K] (L Z : Subgroup K) [L.Normal] [Z.Normal]
    (hL : ⁅L, L⁆ = L) (h : ⁅L, L ⊓ Z⁆ = ⊥) :
    ⁅L, Z⁆ ≤ L ⊓ Z ∧ ⁅L, ⁅L, Z⁆⁆ = ⊥ ∧ ⁅L, Z⁆ = ⊥ := by
  have hle := Subgroup.commutator_le_inf L Z
  have htwo : ⁅L, ⁅L, Z⁆⁆ = ⊥ := eq_bot_iff.mpr ((commutator_mono_right hle).trans h.le)
  have hrotate : ⁅⁅L, Z⁆, L⁆ = ⊥ := (commutator_comm _ _).trans htwo
  refine ⟨hle, htwo, ?_⟩
  conv_lhs => lhs; rw [← hL]
  exact commutator_commutator_eq_bot_of_rotate hrotate (by rwa [commutator_comm Z L])

/-- With trivial p-core, a normal nilpotent subgroup has order prime to p. Its Sylow
p-subgroup is characteristic and hence its image is normal in the ambient group. -/
private theorem nilpotent_le_prime_core (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (h : pCore p G = ⊥) (D : Subgroup G) [D.Normal] [Group.IsNilpotent D] :
    D ≤ pPrimeCore p G := by
  have hp : p.Prime := Fact.out
  have hprime : ¬ p ∣ Nat.card D := by
    intro hdvd
    let P : Sylow p D := Classical.choice inferInstance
    have hn := Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent P
    have := P.characteristic_of_normal hn
    let A := (P : Subgroup D).map D.subtype
    have hA : A ≤ pCore p G := le_iSup
      (fun N : {N : Subgroup G // N.Normal ∧ IsPGroup p N} => N.val)
      ⟨A, inferInstance, P.isPGroup'.map D.subtype⟩
    rw [h, le_bot_iff] at hA
    exact P.ne_bot_of_dvd_card hdvd ((map_eq_bot_iff_of_injective _ D.subtype_injective).mp hA)
  exact le_iSup (fun N : {N : Subgroup G // N.Normal ∧ (Nat.card N).Coprime p} => N.val)
    ⟨D, inferInstance, (hp.coprime_iff_not_dvd.mpr hprime).symm⟩

/-- Lemma 4.6(1), Hall–Higman centralizer. -/
theorem lem_4_6_1_proved (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] (h : pCore p G = ⊥) :
    Subgroup.centralizer (pPrimeCore p G : Set G) ≤ pPrimeCore p G := by
  let O := pPrimeCore p G
  have hO : O.Normal := by
    let I := {N : Subgroup G // N.Normal ∧ (Nat.card N).Coprime p}
    have : ∀ i : I, i.val.Normal := fun i => i.property.1
    exact Subgroup.iSup_normal (fun i : I => i.val)
  let C := Subgroup.centralizer (O : Set G)
  have : C.Normal := inferInstance
  let D (n : ℕ) := (derivedSeries C n).map C.subtype
  have hstep (n : ℕ) (hd : D (n + 1) ≤ O) : D n ≤ O := by
    have hcomm : ⁅D n, D n⁆ ≤ O := by
      simpa only [D, derivedSeries_succ, map_commutator] using hd
    have hnil : Group.IsNilpotent (D n) := by
      apply Subgroup.isNilpotent_of_ker_le_center (Abelianization.of (G := D n))
      rw [Abelianization.ker_of]
      intro z hz
      have hz' : (z : G) ∈ O := hcomm ((D n).map_subtype_commutator ▸ mem_map_of_mem _ hz)
      apply Subgroup.mem_center_iff.mpr
      intro a
      have ha : (a : G) ∈ C := (C.map_subtype_le (derivedSeries C n)) a.property
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp ha (z : G) hz').symm)
    exact nilpotent_le_prime_core p h (D n)
  have back (n : ℕ) : D n ≤ O → C ≤ O := by
    induction n with
    | zero => simp [D, Subgroup.map_top]
    | succ n ih => exact fun hd => ih (hstep n hd)
  obtain ⟨n, hn⟩ := (Group.IsSolvable.solvable : ∃ n, derivedSeries C n = ⊥)
  exact back n (by simp [D, hn])


/-- Lemma 4.6(2), a subdirect power of a nontrivial solvable group with trivial p-core. -/
theorem lem_4_6_2_proved (p : ℕ) [Fact p.Prime] (T : Type) [Group T] [Finite T]
    [Group.IsSolvable T] [Nontrivial T] (hT : pCore p T = ⊥) (n : ℕ) (M : Subgroup (Fin n → T))
    (hM : ∀ x : Fin n, ∀ a : T, ∃ m ∈ M, m x = a) :
    ∀ x : Fin n, ∃ m : M, m ∈ pPrimeCore p M ∧ (m : Fin n → T) x ≠ 1 := by
  apply lem_3_5_1_proved p (fun _ : Fin n => T) hT (fun _ => MulEquiv.refl T) M
  intro x a
  obtain ⟨m, hm, hma⟩ := hM x a
  exact ⟨⟨m, hm⟩, hma⟩

end CosetCSP
