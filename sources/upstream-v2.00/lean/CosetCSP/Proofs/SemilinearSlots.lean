/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.NilpotentSections

/-!
# Extensions by `p`-groups of semilinear groups of dimension at most `24` in characteristic `2`

* `topChief_quotient`: chief data on top of the Phase-A residual pass to the quotient by a
  solvable normal subgroup.
* `solves_family_semilinear_pExt`: finitely many extensions by `p`-groups of semilinear groups,
  each of dimension at most `15`, or at most `24` in characteristic `2`, in any characteristics.
* `thm_8_3_2_proved`: one such extension.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SemilinearExtAux

open SpreadAux ChiefAux FactorAux RadicalAux NilSectionAux OneSlotAux

/-- Chief data pass to the quotient by a solvable normal subgroup, which lies in the slot
kernel. -/
theorem topChief_quotient {K : Type} [Group K] [Finite K] (A N R : Subgroup K) [A.Normal]
    [N.Normal] [R.Normal] (h : TopChief A N) (hR : Group.IsSolvable R)
    [(A.map (QuotientGroup.mk' R)).Normal] [(N.map (QuotientGroup.mk' R)).Normal] :
    TopChief (A.map (QuotientGroup.mk' R)) (N.map (QuotientGroup.mk' R)) := by
  -- `R` lies in `N`, whose quotient has no solvable normal subgroup
  have hRN : R ≤ N := by
    intro z hz
    refine (QuotientGroup.eq_one_iff z).mp ?_
    have himn : (R.map (QuotientGroup.mk' N)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
    have hbot : R.map (QuotientGroup.mk' N) = ⊥ := by
      by_contra hne
      obtain ⟨W, hW, hWR⟩ := PhaseAAux.exists_minimalNormal_le _ himn hne
      have hWs : Group.IsSolvable W := by
        have : Group.IsSolvable (R.map (QuotientGroup.mk' N)) :=
          Group.isSolvable_of_surjective (f := (QuotientGroup.mk' N).subgroupMap R)
            ((QuotientGroup.mk' N).subgroupMap_surjective R)
        exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hWR)
          (Subgroup.inclusion_injective hWR)
      have : W.Normal := hW.1
      have : (A.map (QuotientGroup.mk' N)).Normal := h.minimal.1
      rcases h.minimal.2.2 (W ⊓ A.map (QuotientGroup.mk' N)) inferInstance inf_le_right
        with e | e
      · refine hW.2.1 (le_bot_iff.mp (h.centralizer ▸ fun w hw => ?_))
        refine Subgroup.mem_centralizer_iff.mpr fun a ha => ?_
        have h2 : ⁅a, w⁆ ∈ W ⊓ A.map (QuotientGroup.mk' N) := by
          rw [inf_comm]
          exact Subgroup.commutator_le_inf _ _ (Subgroup.commutator_mem_commutator ha hw)
        rw [e, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
        exact h2
      · have hle : A.map (QuotientGroup.mk' N) ≤ W := e ▸ inf_le_left
        have : Group.IsSolvable (A.map (QuotientGroup.mk' N)) :=
          Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
            (Subgroup.inclusion_injective hle)
        exact h.nonabelian (PermBoundAux.minimal_solvable h.minimal this).1
    exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem _ hz)
  set π := QuotientGroup.mk' R with hπ
  let e : (K ⧸ R) ⧸ N.map π ≃* K ⧸ N := QuotientGroup.quotientQuotientEquivQuotient R N hRN
  have heq : (e.toMonoidHom.comp (QuotientGroup.mk' (N.map π))).comp π = QuotientGroup.mk' N :=
    MonoidHom.ext fun _ => rfl
  set T := (A.map π).map (QuotientGroup.mk' (N.map π)) with hT
  have hTe : T.map e.toMonoidHom = A.map (QuotientGroup.mk' N) := by
    rw [hT, Subgroup.map_map, Subgroup.map_map, heq]
  have hmem : ∀ x, x ∈ T ↔ e x ∈ A.map (QuotientGroup.mk' N) := by
    intro x
    rw [← hTe]
    exact (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm
  have hTn : T.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  refine ⟨by rw [← Subgroup.map_commutator, h.perfect], ⟨hTn, fun hb => ?_, fun W hW hle => ?_⟩,
    fun hab => ?_, ?_, fun hA => ?_, ?_⟩
  · refine h.minimal.2.1 ?_
    rw [← hTe, show T = ⊥ from hb, Subgroup.map_bot]
  · have : (W.map e.toMonoidHom).Normal := Subgroup.Normal.map hW _ e.surjective
    rcases h.minimal.2.2 _ this (hTe ▸ Subgroup.map_mono hle) with h1 | h1
    · exact Or.inl ((Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h1)
    · exact Or.inr (Subgroup.map_injective (f := e.toMonoidHom) e.injective
        (h1.trans hTe.symm))
  · refine h.nonabelian fun a ha b hb => ?_
    have ha' : e.symm a ∈ T := (hmem _).mpr (by rwa [e.apply_symm_apply])
    have hb' : e.symm b ∈ T := (hmem _).mpr (by rwa [e.apply_symm_apply])
    have h1 := congrArg e (hab _ ha' _ hb')
    rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h1
  · refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    have h1 : e x ∈ Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) := by
      refine Subgroup.mem_centralizer_iff.mpr fun a ha => ?_
      have ha' : e.symm a ∈ T := (hmem _).mpr (by rwa [e.apply_symm_apply])
      have h2 := congrArg e (Subgroup.mem_centralizer_iff.mp hx _ ha')
      rwa [map_mul, map_mul, e.apply_symm_apply] at h2
    rw [h.centralizer, Subgroup.mem_bot] at h1
    exact e.injective (h1.trans (map_one e).symm)
  · exact h.phaseB (phaseA_of_surjective e.toMonoidHom e.surjective hA)
  · have hle : A.map π ⊓ N.map π ≤ (A ⊓ N).map π := by
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e1⟩
      have h1 : b⁻¹ * a ∈ R := QuotientGroup.eq.mp e1
      have h2 : a ∈ N := by
        have := N.mul_mem hb (hRN h1)
        rwa [mul_inv_cancel_left] at this
      exact ⟨a, ⟨ha, h2⟩, rfl⟩
    have := h.solvable
    have : Group.IsSolvable ((A ⊓ N).map π) :=
      Group.isSolvable_of_surjective (f := π.subgroupMap (A ⊓ N)) (π.subgroupMap_surjective _)
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)

/-! ## Extensions by `p`-groups -/

section Extension

variable (p : ℕ) [Fact p.Prime] {Γ G : Type} [Group Γ] [Finite Γ] [Group G] [Finite G]
  (π : G →* Γ) (hker : IsPGroup p π.ker)

include hker in
omit [Fact (Nat.Prime p)] [Finite Γ] [Finite G] in
/-- A quotient of a subgroup of `G` is, modulo a normal `p`-subgroup, a quotient of a subgroup of
`Γ`. -/
theorem section_image (H : Subgroup G) {K : Type} [Group K] [Finite K] (ψ : H →* K)
    (hψ : Function.Surjective ψ) :
    ∃ (R : Subgroup K) (_ : R.Normal), IsPGroup p R ∧
      ∃ (U : Subgroup Γ) (θ : U →* K ⧸ R), Function.Surjective θ := by
  set f : H →* Γ := π.comp H.subtype with hf
  set R : Subgroup K := f.ker.map ψ with hR
  have hRn : R.Normal := Subgroup.Normal.map inferInstance ψ hψ
  have hfk : IsPGroup p f.ker := by
    rw [hf, ← MonoidHom.comap_ker]
    exact hker.comap_of_injective H.subtype H.subtype_injective
  have hle : f.rangeRestrict.ker ≤ ((QuotientGroup.mk' R).comp ψ).ker := by
    intro x hx
    have h1 : x ∈ f.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_map_of_mem ψ h1))
  let θ : f.range →* K ⧸ R := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(QuotientGroup.mk' R).comp ψ, hle⟩
  refine ⟨R, hRn, hfk.map ψ, f.range, θ, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective R).comp hψ y
  exact ⟨f.rangeRestrict x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩

variable {F : Type} [Field F] [Finite F] [CharP F p] (d : ℕ)
  (φ : Γ →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
  (hsl : ∀ g, φ g ∈ semilinearGroup F (Fin d → F))

include hker hφ hsl in
/-- The factors in a section commute modulo a nilpotent normal subgroup. -/
theorem commute_sections (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (H : Subgroup G) (K : Type) [Group K]
    [Finite K] (ψ : H →* K) (hψ : Function.Surjective ψ) :
    ∃ (E : Subgroup K) (_ : E.Normal), Group.IsNilpotent E ∧ FactorCommutativity K E := by
  obtain ⟨R, hRn, hRp, U, θ, hθ⟩ := section_image p π hker H ψ hψ
  have h1 := fc_semilinear p d hd (φ.comp U.subtype) (hφ.comp U.subtype_injective)
    (fun u => hsl _) θ.ker
  have h2 : FactorCommutativity (K ⧸ R) (pCore p (K ⧸ R)) :=
    ImmunityAux.factorCommutativity_of_equiv p
      (QuotientGroup.quotientKerEquivOfSurjective θ hθ) h1
  have h3 := PGroupAux.factorCommutativity_of_pKernel p (QuotientGroup.mk' R)
    (QuotientGroup.mk'_surjective R) (by rwa [QuotientGroup.ker_mk']) h2
  exact ⟨pCore p K, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent, h3⟩

include hker hφ hsl in
/-- No section has twenty-five independent perfect subgroups. -/
theorem no_spread_sections (hd : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24))
    (s : Sec G (⊤ : Subgroup G)) : ¬ Spread s.Grp 25 := by
  intro h
  have h1 : Spread s.H 25 := of_surjective (QuotientGroup.mk' s.N)
    (QuotientGroup.mk'_surjective s.N) h
  set f : s.H →* Γ := π.comp s.H.subtype with hf
  have hfk : IsPGroup p f.ker := by
    rw [hf, ← MonoidHom.comap_ker]
    exact hker.comap_of_injective s.H.subtype s.H.subtype_injective
  have hk : Group.IsSolvable f.rangeRestrict.ker := by
    have : Group.IsSolvable f.ker := PGroupAux.isSolvable_of_pGroup p hfk
    rw [MonoidHom.ker_rangeRestrict]
    exact this
  have h2 : Spread f.range 25 := spread_of_solvableKernel f.rangeRestrict hk h1
  have := semilinear p d hd (φ.comp f.range.subtype) (hφ.comp f.range.subtype_injective)
    (fun u => hsl _) h2
  omega

include hker hφ hsl in
/-- On top of the Phase-A residual of a section, the commutator with the slot kernel lies in a
nilpotent normal subgroup. -/
theorem residual_sections (hOut : SchreierConjecture) (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24))
    (s : Sec G (⊤ : Subgroup G)) (A N : Subgroup s.Grp) [A.Normal] [N.Normal]
    (htop : TopChief A N) :
    ∃ (E : Subgroup s.Grp) (_ : E.Normal), Group.IsNilpotent E ∧ ⁅A, N⁆ ≤ E := by
  obtain ⟨R, hRn, hRp, U, θ, hθ⟩ := section_image p π hker s.H (QuotientGroup.mk' s.N)
    (QuotientGroup.mk'_surjective s.N)
  have : (A.map (QuotientGroup.mk' R)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective R)
  have : (N.map (QuotientGroup.mk' R)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective R)
  have hQ := topChief_quotient A N R htop (PGroupAux.isSolvable_of_pGroup p hRp)
  obtain ⟨M, hMs, hMk⟩ := exists_cover θ hθ
  let φM : M →* Equiv.Perm (Fin d → F) := φ.comp (U.subtype.comp M.subtype)
  have hφM : Function.Injective φM :=
    hφ.comp (U.subtype_injective.comp M.subtype_injective)
  have hfcM : ∀ L : Subgroup M, ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L) := by
    intro L _ _
    exact ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
      (fc_semilinear p d hd (φM.comp L.subtype) (hφM.comp L.subtype_injective)
        (fun u => hsl _) ⊥)
  have hres := residual_section hOut p d (hd.imp (fun h => by omega) id) φM hφM (fun u => hsl _)
    hfcM (θ.comp M.subtype) hMs hMk _ _ hQ.perfect hQ.minimal hQ.nonabelian hQ.centralizer
    hQ.phaseB hQ.solvable
  have hEp : IsPGroup p ((pCore p (s.Grp ⧸ R)).comap (QuotientGroup.mk' R)) :=
    (BlockAux.pCore_isPGroup p).comap_of_ker_isPGroup (QuotientGroup.mk' R)
      (by rwa [QuotientGroup.ker_mk'])
  have := BlockAux.pCore_normal' (G := s.Grp ⧸ R) p
  refine ⟨_, inferInstance, hEp.isNilpotent, Subgroup.map_le_iff_le_comap.mp ?_⟩
  rw [Subgroup.map_commutator]
  exact hres

end Extension

end SemilinearExtAux

open SemilinearExtAux NilSectionAux in
/-- Finitely many extensions by `p`-groups of semilinear groups, in any characteristics, each of
dimension at most `15`, or at most `24` in characteristic `2`, are solved together at every
arity, given Schreier's conjecture. -/
theorem solves_family_semilinear_pExt (hOut : SchreierConjecture) {κ : Type} [Finite κ]
    (p : κ → ℕ) [∀ c, Fact (p c).Prime] (d : κ → ℕ)
    (hd : ∀ c, d c ≤ 15 ∨ (p c = 2 ∧ d c ≤ 24)) (F : κ → Type) [∀ c, Field (F c)]
    [∀ c, Finite (F c)] [∀ c, CharP (F c) (p c)]
    (Γ : ∀ c, Subgroup (semilinearGroup (F c) (Fin (d c) → F c))) (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (P : ∀ c, Subgroup (G c)) [∀ c, (P c).Normal]
    (hP : ∀ c, IsPGroup (p c) (P c)) (hquot : ∀ c, Nonempty (G c ⧸ P c ≃* Γ c)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  have : ∀ c, Finite (semilinearGroup (F c) (Fin (d c) → F c)) := fun c => Subtype.finite
  let e : ∀ c, G c ⧸ P c ≃* Γ c := fun c => (hquot c).some
  let π : ∀ c, G c →* Γ c := fun c => (e c).toMonoidHom.comp (QuotientGroup.mk' (P c))
  have hker : ∀ c, IsPGroup (p c) (π c).ker := by
    intro c
    refine (hP c).to_le fun x hx => (QuotientGroup.eq_one_iff x).mp ((e c).injective ?_)
    rw [map_one]
    exact hx
  let φ : ∀ c, Γ c →* Equiv.Perm (Fin (d c) → F c) := fun c =>
    (semilinearGroup (F c) (Fin (d c) → F c)).subtype.comp (Γ c).subtype
  have hφ : ∀ c, Function.Injective (φ c) := fun c =>
    (semilinearGroup (F c) (Fin (d c) → F c)).subtype_injective.comp (Γ c).subtype_injective
  have hsl : ∀ c g, φ c g ∈ semilinearGroup (F c) (Fin (d c) → F c) := fun c g => g.1.2
  exact solves_family_of_nilpotent_residual hOut G
    (fun c H K _ _ ψ hψ => commute_sections (p c) (π c) (hker c) (d c) (φ c) (hφ c) (hsl c)
      (hd c) H K ψ hψ)
    (fun c s _ => no_spread_sections (p c) (π c) (hker c) (d c) (φ c) (hφ c) (hsl c)
      ((hd c).imp (fun h => by omega) id) s)
    (fun c s A N _ _ h => residual_sections (p c) (π c) (hker c) (d c) (φ c) (hφ c) (hsl c)
      hOut (hd c) s A N h) r hr

/-- Theorem 8.3(2) for `p`-group extensions of semilinear groups, given Schreier's conjecture:
dimension at most `15`, or at most `24` in characteristic `2`. -/
theorem thm_8_3_2_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (Γ : Subgroup (semilinearGroup F (Fin d → F))) (G : Type) [Group G] [Finite G]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  obtain ⟨k, hk⟩ := solves_family_semilinear_pExt hOut (fun _ : Unit => p) (fun _ => d)
    (fun _ => hd) (fun _ => F) (fun _ => Γ) (fun _ => G) (fun _ => P) (fun _ => hP)
    (fun _ => hquot) r hr
  exact ⟨k, ClassInductionAux.cohSolves_mono (fun K _ hK => ⟨(), hK⟩) hk⟩

end CosetCSP
