/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Unique

/-!
# Uniqueness of the obstruction, product form (Theorem 1.2(2))

Let `L` be a finite perfect subgroup of a product of general linear groups of degrees at most
`19` modulo a central subgroup of order prime to `p`, in which factor-commutativity modulo `O_p`
fails. Then `p` is odd, and a finite perfect lift of `L` to the product has a composition factor of
dimension `16` on one coordinate through which it acts as an irreducible group of the form of
Theorem 5.2(2).
-/

open scoped commutatorElement

namespace CosetCSP

namespace ProductAux

open PermBoundAux LinearFCAux FactorAux LiftAux PhaseAAux Module

/-! ## A violating pair passes to every image which keeps its commutator -/

/-- A non-abelian simple subgroup normal in a normal subgroup lies in the socle and is normalized
by it, when the solvable radical is trivial. -/
theorem factor_of_subnormal {H : Type} [Group H] [Finite H] (hrad : solvRadical H = ⊥)
    (N E : Subgroup H) [N.Normal] (hEN : E ≤ N) (hnorm : ∀ x ∈ N, ∀ e ∈ E, x * e * x⁻¹ ∈ E)
    [IsSimpleGroup E] (hperf : ⁅E, E⁆ = E) : E ∈ socleFactors H := by
  have hEne : E ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot E).mp inferInstance
  -- a minimal normal subgroup of `H` normalizes `E`
  have hnor : socle H ≤ Subgroup.normalizer (E : Set H) := by
    refine iSup_le fun ⟨Q, hQ⟩ => ?_
    have : Q.Normal := hQ.1
    rcases hQ.2.2 (Q ⊓ N) inferInstance inf_le_left with h | h
    · intro q hq
      have hcomm : ∀ e ∈ E, q * e = e * q := by
        intro e he
        have h1 : ⁅q, e⁆ ∈ Q ⊓ N := by
          have h2 := Subgroup.commutator_le_inf Q N
          exact h2 (Subgroup.commutator_mem_commutator hq (hEN he))
        rw [h, Subgroup.mem_bot] at h1
        exact commutatorElement_eq_one_iff_mul_comm.mp h1
      refine Subgroup.mem_normalizer_iff.mpr fun e => ⟨fun he => ?_, fun he => ?_⟩
      · rwa [hcomm e he, mul_inv_cancel_right]
      · have h1 : q * (q * e * q⁻¹) * q⁻¹ = q * e * q⁻¹ := by
          rw [hcomm _ he, mul_inv_cancel_right]
        have h2 : q * e * q⁻¹ = e := (MulAut.conj q).injective h1
        rwa [h2] at he
    · have hQN : Q ≤ N := h ▸ inf_le_right
      intro q hq
      refine Subgroup.mem_normalizer_iff.mpr fun e => ⟨fun he => hnorm q (hQN hq) e he,
        fun he => ?_⟩
      have h1 := hnorm q⁻¹ (inv_mem (hQN hq)) _ he
      have h2 : q⁻¹ * (q * e * q⁻¹) * q⁻¹⁻¹ = e := by group
      rwa [h2] at h1
  -- `E` lies in the socle
  have hEsoc : E ≤ socle H := by
    let R := Subgroup.normalClosure (E : Set H)
    have hRN : R ≤ N := Subgroup.normalClosure_le_normal hEN
    have hRne : R ≠ ⊥ := fun h =>
      hEne (eq_bot_iff.mpr (Subgroup.le_normalClosure.trans h.le))
    obtain ⟨Q, hQ, hQR⟩ := PhaseAAux.exists_minimalNormal_le R inferInstance hRne
    have : Q.Normal := hQ.1
    have hQsoc : Q ≤ socle H := le_iSup (fun Z : {Z : Subgroup H // IsMinimalNormal Z} => Z.1)
      ⟨Q, hQ⟩
    by_cases hEQ : E ≤ Q
    · exact hEQ.trans hQsoc
    exfalso
    have hint : Q ⊓ E = ⊥ := by
      have hn : ((Q ⊓ E).subgroupOf E).Normal := by
        refine ⟨fun x hx e => ⟨?_, ?_⟩⟩
        · exact hQ.1.conj_mem _ hx.1 _
        · exact E.mul_mem (E.mul_mem e.2 x.2) (E.inv_mem e.2)
      rcases hn.eq_bot_or_eq_top with h | h
      · refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
        have h1 : (⟨x, hx.2⟩ : E) ∈ (Q ⊓ E).subgroupOf E := hx
        rw [h, Subgroup.mem_bot] at h1
        exact congrArg Subtype.val h1
      · refine absurd (fun e he => ?_) hEQ
        have h1 : (⟨e, he⟩ : E) ∈ (Q ⊓ E).subgroupOf E := h ▸ Subgroup.mem_top _
        exact h1.1
    have hcent : E ≤ Subgroup.centralizer (Q : Set H) := by
      intro e he
      refine Subgroup.mem_centralizer_iff.mpr fun q hq => ?_
      have h1 : ⁅q, e⁆ ∈ Q ⊓ E := by
        refine ⟨?_, E.mul_mem (hnorm q (hRN (hQR hq)) e he) (inv_mem he)⟩
        have h2 : q * (e * q⁻¹ * e⁻¹) ∈ Q := Q.mul_mem hq (hQ.1.conj_mem _ (inv_mem hq) _)
        have h3 : ⁅q, e⁆ = q * (e * q⁻¹ * e⁻¹) := by
          rw [commutatorElement_def]
          group
        rwa [h3]
      rw [hint, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    have hRc : R ≤ Subgroup.centralizer (Q : Set H) :=
      Subgroup.normalClosure_le_normal hcent
    have hab : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := fun a ha b hb =>
      Subgroup.mem_centralizer_iff.mp (hRc (hQR hb)) a ha
    have : Group.IsSolvable Q :=
      Group.isSolvable_of_comm fun a b => Subtype.ext (hab a.1 a.2 b.1 b.2)
    have h1 : Q ≤ solvRadical H := le_solvRadical Q inferInstance this
    rw [hrad] at h1
    exact hQ.2.1 (eq_bot_iff.mpr h1)
  exact ⟨hEsoc, fun s hs e he => (Subgroup.mem_normalizer_iff.mp (hnor hs) e).mp he, ‹_›⟩

/-- If a surjection does not kill an element of the commutator of two distinct perfect lifts, then
factor-commutativity fails in the image. -/
theorem not_factorCommutativity_image {G M : Type} [Group G] [Finite G] [Group M] [Finite M]
    (f : G →* M) (hf : Function.Surjective f) (i j : Factors G) (hij : i ≠ j) (g : G)
    (hg : g ∈ ⁅lift i, lift j⁆) (hfg : f g ≠ 1) : ¬ FactorCommutativity M ⊥ := by
  intro hFC
  set J : Subgroup M := (lift i).map f with hJ
  set K : Subgroup M := (lift j).map f with hK
  have hJp : ⁅J, J⁆ = J := map_perfect (lift_perfect i) f
  have hKp : ⁅K, K⁆ = K := map_perfect (lift_perfect j) f
  have hfgm : f g ∈ ⁅J, K⁆ := by
    rw [hJ, hK, ← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem f hg
  have hJKr : ⁅J, K⁆ ≤ solvRadical M := by
    rw [hJ, hK, ← Subgroup.map_commutator]
    refine le_trans (Subgroup.map_mono ?_) (solvRadical_map_le f hf)
    exact Subgroup.commutator_le.mpr fun a ha b hb => comm_mem_radical hij ha hb
  let π := QuotientGroup.mk' (solvRadical M)
  have hcomm : ⁅J.map π, K.map π⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hJKr
  have hle : solvRadical G ≤ (solvRadical M).comap f :=
    Subgroup.map_le_iff_le_comap.mp (solvRadical_map_le f hf)
  let fb := QuotientGroup.map (solvRadical G) (solvRadical M) f hle
  have hfb : Function.Surjective fb := QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective _).comp hf) _
  -- each of the two images is a simple direct factor
  have side : ∀ (c : Factors G), ((lift c).map f).map π ≠ ⊥ →
      ((lift c).map f).map π ∈ socleFactors (M ⧸ solvRadical M) := by
    intro c hne
    have heq : ((lift c).map f).map π = c.1.map fb := by
      conv_rhs => rw [← map_lift c]
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    have : IsSimpleGroup c.1 := c.2.2.2
    let h := fb.subgroupMap c.1
    have hs : Function.Surjective h := fb.subgroupMap_surjective c.1
    have hi : Function.Injective h := by
      refine (MonoidHom.ker_eq_bot_iff h).mp ?_
      refine (inferInstance : h.ker.Normal).eq_bot_or_eq_top.resolve_right fun htop => hne ?_
      rw [heq]
      refine (Subgroup.eq_bot_iff_forall _).mpr fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 : (⟨x, hx⟩ : c.1) ∈ h.ker := htop ▸ Subgroup.mem_top _
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp h1)
    have : IsSimpleGroup (c.1.map fb) := (MulEquiv.ofBijective h ⟨hi, hs⟩).symm.isSimpleGroup
    have : IsSimpleGroup (((lift c).map f).map π) := by
      rw [heq]
      infer_instance
    have : ((socle (G ⧸ solvRadical G)).map fb).Normal :=
      Subgroup.Normal.map inferInstance fb hfb
    refine factor_of_subnormal (solvRadical_quotient_eq_bot M)
      ((socle (G ⧸ solvRadical G)).map fb) _ ?_ ?_
      (map_perfect (map_perfect (lift_perfect c) f) π)
    · rw [heq]
      exact Subgroup.map_mono c.2.1
    · rintro _ ⟨s, hs', rfl⟩ e he
      rw [heq] at he ⊢
      obtain ⟨e0, he0, rfl⟩ := he
      exact ⟨s * e0 * s⁻¹, c.2.2.1 s hs' e0 he0, by rw [map_mul, map_mul, map_inv]⟩
  have hnon : ∀ A : Subgroup M, ⁅A, A⁆ = A → A.map π = ⊥ → A = ⊥ := by
    intro A hA h
    have h1 : A ≤ solvRadical M := by
      have h2 := (Subgroup.map_eq_bot_iff _).mp h
      rwa [QuotientGroup.ker_mk'] at h2
    have := (text_solvRadical_proved M).1
    have : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion h1) (Subgroup.inclusion_injective h1)
    exact eq_bot_of_perfect_solvable hA
  have hne1 : f g ∈ (⊥ : Subgroup M) → False := fun h => hfg (Subgroup.mem_bot.mp h)
  have hJne : J.map π ≠ ⊥ := fun h => by
    rw [hnon J hJp h, Subgroup.commutator_bot_left] at hfgm
    exact hne1 hfgm
  have hKne : K.map π ≠ ⊥ := fun h => by
    rw [hnon K hKp h, Subgroup.commutator_bot_right] at hfgm
    exact hne1 hfgm
  have hJf := side i hJne
  have hKf := side j hKne
  have hJK : J.map π ≠ K.map π := fun h => by
    rw [← h, map_perfect hJp π] at hcomm
    exact hJne hcomm
  have h1 := hFC _ hJf _ hKf hJK
  have h2 : ⁅J, K⁆ ≤ ⁅perfectLift M (J.map π), perfectLift M (K.map π)⁆ :=
    Subgroup.commutator_mono (le_lift hJp (Subgroup.le_comap_map π J))
      (le_lift hKp (Subgroup.le_comap_map π K))
  exact hne1 (h1 (h2 hfgm))

/-! ## An irreducible subquotient on which a given element acts non-trivially -/

theorem exists_irreducible_subquotient {p : ℕ} [Fact p.Prime] {k V G : Type} [Field k]
    [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group G]
    (ρ : Representation k G V) (g : G) (hg : (orderOf g).Coprime p) (hne : ρ g ≠ 1) :
    ∃ W W' : Submodule k V, (∀ h, ∀ w ∈ W, ρ h w ∈ W) ∧ (∀ h, ∀ w ∈ W', ρ h w ∈ W') ∧
      W' ≤ W ∧ (∃ w ∈ W, ρ g w - w ∉ W') ∧
      ∀ U : Submodule k V, (∀ h, ∀ u ∈ U, ρ h u ∈ U) → W' ≤ U → U ≤ W → U = W' ∨ U = W := by
  classical
  -- invariant pairs on whose quotient `g` acts non-trivially
  let P : ℕ → Prop := fun n => ∃ W W' : Submodule k V, (∀ h, ∀ w ∈ W, ρ h w ∈ W) ∧
    (∀ h, ∀ w ∈ W', ρ h w ∈ W') ∧ W' ≤ W ∧ (∃ w ∈ W, ρ g w - w ∉ W') ∧
    finrank k W = finrank k W' + n
  have hex : ∃ n, P n := by
    refine ⟨finrank k V, ⊤, ⊥, fun _ _ _ => trivial, fun h w hw => ?_, bot_le, ?_, ?_⟩
    · rw [(Submodule.mem_bot k).mp hw, map_zero]
      exact zero_mem _
    · by_contra hc
      push Not at hc
      refine hne (LinearMap.ext fun v => ?_)
      exact sub_eq_zero.mp ((Submodule.mem_bot k).mp (hc v trivial))
    · rw [finrank_top, finrank_bot, zero_add]
  obtain ⟨W, W', hW, hW', hle, hact, hrank⟩ := Nat.find_spec hex
  refine ⟨W, W', hW, hW', hle, hact, fun U hU h1 h2 => ?_⟩
  by_contra hc
  push Not at hc
  have l1 : finrank k W' < finrank k U :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h1 hc.1.symm)
  have l2 : finrank k U < finrank k W :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h2 hc.2)
  -- by minimality `g` is trivial on both halves
  have low : ∀ u ∈ U, ρ g u - u ∈ W' := by
    intro u hu
    by_contra hbad
    have hP : P (finrank k U - finrank k W') :=
      ⟨U, W', hU, hW', h1, ⟨u, hu, hbad⟩, by omega⟩
    exact Nat.find_min hex (by omega) hP
  have high : ∀ w ∈ W, ρ g w - w ∈ U := by
    intro w hw
    by_contra hbad
    have hP : P (finrank k W - finrank k U) :=
      ⟨W, U, hW, hU, h2, ⟨w, hw, hbad⟩, by omega⟩
    exact Nat.find_min hex (by omega) hP
  -- so `g` acts as a unipotent element of square zero, hence trivially
  obtain ⟨w, hw, hbad⟩ := hact
  have hpow : ∀ m : ℕ, ρ (g ^ m) w - w - (m : k) • (ρ g w - w) ∈ W' := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : ρ (g ^ (m + 1)) w = ρ g (ρ (g ^ m) w) := by
        rw [pow_succ', map_mul]
        rfl
      have h3 := hW' g _ ih
      have h4 := W'.smul_mem (m : k) (low _ (high w hw))
      have e2 : ρ (g ^ (m + 1)) w - w - ((m + 1 : ℕ) : k) • (ρ g w - w) =
          ρ g (ρ (g ^ m) w - w - (m : k) • (ρ g w - w)) +
            (m : k) • (ρ g (ρ g w - w) - (ρ g w - w)) := by
        rw [e1, map_sub, map_sub, map_smul, Nat.cast_add, Nat.cast_one]
        module
      rw [e2]
      exact add_mem h3 h4
  have h5 := hpow (orderOf g)
  rw [pow_orderOf_eq_one, map_one, Module.End.one_apply, sub_self, zero_sub, neg_mem_iff] at h5
  have hm : (orderOf g : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hg.symm
  refine hbad ?_
  have h6 := W'.smul_mem (orderOf g : k)⁻¹ h5
  rwa [inv_smul_smul₀ hm] at h6

/-! ## The subquotient as a matrix group -/

/-- An irreducible subquotient of a representation, written in a basis. -/
theorem exists_matrix_subquotient {k V G : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Group G] (ρ : Representation k G V) (W W' : Submodule k V)
    (hW : ∀ h, ∀ w ∈ W, ρ h w ∈ W) (hW' : ∀ h, ∀ w ∈ W', ρ h w ∈ W') (hle : W' ≤ W)
    (hirr : ∀ U : Submodule k V, (∀ h, ∀ u ∈ U, ρ h u ∈ U) → W' ≤ U → U ≤ W → U = W' ∨ U = W) :
    ∃ (e : ℕ) (_ : e ≤ finrank k V) (ψ : G →* Matrix.GeneralLinearGroup (Fin e) k)
      (q : W →ₗ[k] (Fin e → k)), Function.Surjective q ∧
      (∀ w : W, q w = 0 ↔ (w : V) ∈ W') ∧
      (∀ (g : G) (w : W), q ⟨ρ g w, hW g _ w.2⟩ =
        Matrix.mulVec (ψ g : Matrix (Fin e) (Fin e) k) (q w)) ∧
      ∀ U : Submodule k (Fin e → k),
        (∀ g, ∀ u ∈ U, Matrix.mulVec (ψ g : Matrix (Fin e) (Fin e) k) u ∈ U) → U = ⊥ ∨ U = ⊤ := by
  let N : Submodule k W := W'.comap W.subtype
  let e := finrank k (W ⧸ N)
  let b : (W ⧸ N) ≃ₗ[k] (Fin e → k) := (Module.finBasis k (W ⧸ N)).equivFun
  let q : W →ₗ[k] (Fin e → k) := b.toLinearMap.comp N.mkQ
  have hq : Function.Surjective q := b.surjective.comp (Submodule.mkQ_surjective N)
  have hker : ∀ w : W, q w = 0 ↔ (w : V) ∈ W' := by
    intro w
    change b (N.mkQ w) = 0 ↔ _
    rw [b.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  let σ : Representation k G W := ρ.subrepresentation W fun g w hw => hW g w hw
  let τ : Representation k G (W ⧸ N) := σ.quotient N fun g w hw => hW' g _ hw
  let τm : G →* Matrix (Fin e) (Fin e) k :=
    { toFun := fun g => Matrix.toLinAlgEquiv'.symm (b.conj (τ g))
      map_one' := by
        rw [map_one, show b.conj (1 : Module.End k (W ⧸ N)) = 1 from b.conj_id]
        exact map_one _
      map_mul' := fun x y => by
        rw [map_mul, show b.conj (τ x * τ y) = b.conj (τ x) * b.conj (τ y) from
          b.conj_comp _ _]
        exact map_mul _ _ _ }
  let ψ := τm.toHomUnits
  have hmul : ∀ (g : G) (v : Fin e → k),
      Matrix.mulVec (ψ g : Matrix (Fin e) (Fin e) k) v = b (τ g (b.symm v)) := by
    intro g v
    change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (b.conj (τ g))) v = _
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.conj_apply_apply]
  have heq : ∀ (g : G) (w : W), q ⟨ρ g w, hW g _ w.2⟩ =
      Matrix.mulVec (ψ g : Matrix (Fin e) (Fin e) k) (q w) := by
    intro g w
    rw [hmul]
    change _ = b (τ g (b.symm (b (N.mkQ w))))
    rw [b.symm_apply_apply]
    rfl
  have he : e ≤ finrank k V :=
    (Submodule.finrank_quotient_le N).trans (Submodule.finrank_le W)
  refine ⟨e, he, ψ, q, hq, hker, heq, fun U hU => ?_⟩
  let U2 : Submodule k V := (U.comap q).map W.subtype
  have hU2 : ∀ h, ∀ u ∈ U2, ρ h u ∈ U2 := by
    rintro h _ ⟨w, hw, rfl⟩
    refine ⟨⟨ρ h w, hW h _ w.2⟩, ?_, rfl⟩
    change q _ ∈ U
    rw [heq]
    exact hU h _ hw
  have h1 : W' ≤ U2 := by
    intro x hx
    refine ⟨⟨x, hle hx⟩, ?_, rfl⟩
    change q _ ∈ U
    rw [(hker ⟨x, hle hx⟩).mpr hx]
    exact zero_mem _
  rcases hirr U2 hU2 h1 (Submodule.map_subtype_le W _) with h | h
  · refine Or.inl ((Submodule.eq_bot_iff U).mpr fun u hu => ?_)
    obtain ⟨w, rfl⟩ := hq u
    refine (hker w).mpr ?_
    rw [← h]
    exact ⟨w, hu, rfl⟩
  · refine Or.inr (eq_top_iff.mpr fun u _ => ?_)
    obtain ⟨w, rfl⟩ := hq u
    obtain ⟨w2, hw2, hww⟩ : (w : V) ∈ U2 := h.symm ▸ w.2
    have : w2 = w := Subtype.ext hww
    exact this ▸ hw2

end ProductAux

/-! ## The theorem -/

open PermBoundAux LinearFCAux FactorAux ProductAux in
/-- Uniqueness of the obstruction in dimensions at most `19`, product form. -/
theorem thm_1_2_2_unique_proved (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ)
    (hn : ∀ j, n j ≤ 19)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) (hJ : ¬ FactorCommutativity L (pCore p L)) :
    p ≠ 2 ∧ ∃ (j : Fin m)
      (Lh : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
      (M : Subgroup (Matrix.GeneralLinearGroup (Fin 16) (AlgebraicClosure (ZMod p))))
      (_ : Finite M) (f : Lh →* M)
      (W : Submodule (AlgebraicClosure (ZMod p)) (Fin (n j) → AlgebraicClosure (ZMod p)))
      (q : W →ₗ[AlgebraicClosure (ZMod p)] (Fin 16 → AlgebraicClosure (ZMod p))),
      Lh.map (QuotientGroup.mk' Z₀) = L ∧ commutator Lh = ⊤ ∧ Function.Surjective f ∧
      Function.Surjective q ∧
      (∀ (g : Lh) (w : W), ∃ hw : Matrix.mulVec
          (((g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) (AlgebraicClosure (ZMod p))) j :
            Matrix (Fin (n j)) (Fin (n j)) (AlgebraicClosure (ZMod p))))
          (w : Fin (n j) → AlgebraicClosure (ZMod p)) ∈ W,
        q (Subtype.mk _ hw) = Matrix.mulVec
          (((f g : Matrix.GeneralLinearGroup (Fin 16) (AlgebraicClosure (ZMod p))) :
            Matrix (Fin 16) (Fin 16) (AlgebraicClosure (ZMod p)))) (q w)) ∧
      (∀ U : Submodule (AlgebraicClosure (ZMod p)) (Fin 16 → AlgebraicClosure (ZMod p)),
        (∀ g ∈ M, ∀ u ∈ U, Matrix.mulVec
          (g : Matrix (Fin 16) (Fin 16) (AlgebraicClosure (ZMod p))) u ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      commutator M = ⊤ ∧ pCore p M = ⊥ ∧ ¬ FactorCommutativity M ⊥ ∧
      ∃ (E : Subgroup M) (_ : E.Normal),
        Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧
        commutator E = Subgroup.center E ∧ (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
        (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
          Nat.card A = 2 ^ 5) ∧
        E ⊓ Subgroup.center M = (Subgroup.center E).map E.subtype ∧
        Nonempty (M ⧸ (E ⊔ Subgroup.center M) ≃* A5 × A5) := by
  have hp : p.Prime := Fact.out
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨Lh, _, hLh, hmap, hiff⟩ := exists_perfect_lift p m n Z₀ hZc hZp L hL
  have hJh : ¬ FactorCommutativity Lh (pCore p Lh) := fun h => hJ (hiff.mpr h)
  obtain ⟨E1, hE1, E2, hE2, h12, hviol⟩ : ∃ E ∈ socleFactors (Lh ⧸ solvRadical Lh),
      ∃ E' ∈ socleFactors (Lh ⧸ solvRadical Lh), E ≠ E' ∧
        ¬ ⁅perfectLift Lh E, perfectLift Lh E'⁆ ≤ pCore p Lh := by
    by_contra h
    push Not at h
    exact hJh fun E hE E' hE' hne => h E hE E' hE' hne
  let i1 : Factors Lh := ⟨E1, hE1⟩
  let i2 : Factors Lh := ⟨E2, hE2⟩
  have h12' : i1 ≠ i2 := fun e => h12 (congrArg Subtype.val e)
  -- an element of the commutator of order prime to `p`
  obtain ⟨g, hg, hg1, hgp⟩ : ∃ g ∈ ⁅lift i1, lift i2⁆, g ≠ 1 ∧ (orderOf g).Coprime p := by
    by_contra h
    push Not at h
    refine hviol (lifts_commutator_le_pCore p i1 i2 ?_)
    rintro ⟨g, hg⟩
    obtain ⟨a, q, hq, hoq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
    refine ⟨a, Subtype.ext ?_⟩
    change g ^ p ^ a = 1
    have hord : (orderOf (g ^ p ^ a)).Coprime p := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
      exact (hp.coprime_iff_not_dvd.mpr hq).symm
    by_contra h1
    exact h _ (pow_mem hg _) h1 hord
  -- a coordinate on which it acts non-trivially
  obtain ⟨c, hc⟩ : ∃ c, (g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) k) c ≠ 1 := by
    by_contra h
    push Not at h
    exact hg1 (Subtype.ext (funext h))
  let ρ : Representation k Lh (Fin (n c) → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin (n c)) (Fin (n c)) k ≃ₐ[k] _).toAlgHom.toRingHom
      |>.toMonoidHom.comp ((Units.coeHom _).comp ((Pi.evalMonoidHom
        (fun c => Matrix.GeneralLinearGroup (Fin (n c)) k) c).comp Lh.subtype))
  have hρg : ρ g ≠ 1 := fun h => hc (Units.ext
    (Matrix.toLinAlgEquiv'.injective (h.trans (map_one Matrix.toLinAlgEquiv').symm)))
  obtain ⟨W, W', hW, hW', hle, ⟨w0, hw0, hbad⟩, hirr⟩ :=
    exists_irreducible_subquotient (p := p) ρ g hgp hρg
  obtain ⟨e, he, ψ, q, hq, hker, heq, hirrψ⟩ :=
    exists_matrix_subquotient ρ W W' hW hW' hle hirr
  have hψg : ψ g ≠ 1 := by
    intro h
    have h1 := heq g ⟨w0, hw0⟩
    rw [h, Units.val_one, Matrix.one_mulVec] at h1
    have h2 : q (⟨ρ g w0, hW g _ hw0⟩ - ⟨w0, hw0⟩) = 0 := by rw [map_sub, h1, sub_self]
    exact hbad ((hker _).mp h2)
  -- the image group
  set M : Subgroup (Matrix.GeneralLinearGroup (Fin e) k) := ψ.range with hM
  let f : Lh →* M := ψ.rangeRestrict
  have hf : Function.Surjective f := ψ.rangeRestrict_surjective
  have : Finite M := Finite.of_surjective f hf
  have hMirr : ∀ U : Submodule k (Fin e → k),
      (∀ g ∈ M, ∀ u ∈ U, Matrix.mulVec (g : Matrix (Fin e) (Fin e) k) u ∈ U) →
      U = ⊥ ∨ U = ⊤ := fun U hU => hirrψ U fun x u hu => hU _ ⟨x, rfl⟩ u hu
  have hMperf : commutator M = ⊤ := by
    have h1 := congrArg (Subgroup.map f) hLh
    rwa [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf,
      ← commutator_def] at h1
  have hMcore : pCore p M = ⊥ := by
    let σ : Representation k M (Fin e → k) :=
      (Matrix.toLinAlgEquiv' : Matrix (Fin e) (Fin e) k ≃ₐ[k] _).toAlgHom.toRingHom
        |>.toMonoidHom.comp ((Units.coeHom _).comp M.subtype)
    have hσ : Function.Injective σ := fun a b h =>
      Subtype.ext (Units.ext (Matrix.toLinAlgEquiv'.injective h))
    have : (pCore p M).Normal := BlockAux.pCore_normal' p
    exact normal_pgroup_eq_bot σ hσ (fun U hU => hMirr U fun x hx u hu => hU ⟨x, hx⟩ u hu)
      (pCore p M) (BlockAux.pCore_isPGroup p)
  have hMviol : ¬ FactorCommutativity M ⊥ :=
    not_factorCommutativity_image f hf i1 i2 h12' g hg fun h =>
      hψg (congrArg Subtype.val h)
  have he19 : e ≤ 19 := by
    have h1 := he
    rw [Module.finrank_fin_fun] at h1
    exact h1.trans (hn c)
  obtain ⟨hp2, h16, hE⟩ := thm_5_2_2_proved p e he19 M hMirr hMperf hMcore hMviol
  refine ⟨hp2, c, Lh, ?_⟩
  subst h16
  exact ⟨M, inferInstance, f, W, q, hmap, hLh, hf, hq, fun x w => ⟨hW x _ w.2, heq x w⟩,
    hMirr, hMperf, hMcore, hMviol, hE⟩

end CosetCSP
