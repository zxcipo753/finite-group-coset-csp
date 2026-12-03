/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.RadicalSetup
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.ExactLift
import CosetCSP.Proofs.CentralizerInduction
import CosetCSP.Proofs.CentralizerLift
import CosetCSP.Proofs.LiftGroups

/-!
# Lifting through a solvable radical under factor commutativity

`thm_4_7_proved`: the quotients `H / N` of subgroups of `Γ` by normal subgroups inside the solvable
normal subgroup are adjoined to the family one at a time, in the order of their size. A solvable
one, or one whose minimal normal subgroup is centralized by the derived limit, is adjoined by the
lifting theorem for centralized subgroups; the others by the instance step.
-/

open scoped commutatorElement Pointwise

namespace CosetCSP

namespace RadicalAux

open PhaseAAux SocleStructureAux LiftAux FactorAux SupportAux ClassInductionAux
  SectionInductionAux

/-! ## Adjoining one group with commuting factors -/

/-- A group with a minimal normal elementary abelian subgroup which the derived limit does not
centralize and on which the factors commute can be added to a solved class which contains its
proper subgroups and its quotient by that subgroup. -/
theorem solves_adjoin_commuting (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsub : ∀ (K : Type) [Group K], 𝒦 K → ∀ H : Subgroup K, 𝒦 H)
    (hPA : ∀ (K : Type) [Group K], 𝒦 K → IsPhaseA K)
    (hfin : ∀ (K : Type) [Group K], 𝒦 K → Finite K) (hsolve : Solved 𝒦)
    (Γ : Type) [Group Γ] [Finite Γ] (hΓA : IsPhaseA Γ) (p : ℕ) [Fact p.Prime]
    (Z : Subgroup Γ) [Z.Normal] (hZmin : IsMinimalNormal Z)
    (hZab : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hZp : ∀ a ∈ Z, a ^ p = 1)
    (hnc : ⁅derivedLimit Γ, Z⁆ ≠ ⊥)
    (hfc : FactorCommutativity Γ (Subgroup.centralizer (Z : Set Γ)))
    (hq : 𝒦 (Γ ⧸ Z)) (hprop : ∀ M : Subgroup Γ, M ≠ ⊤ → 𝒦 M) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r k := by
  classical
  classical
  obtain ⟨V, hV1, hV2, hV3, ρ, c, hcadd, hρ, hirr, hV4⟩ :=
    exists_minimalModule Γ p Z hZmin hZab hZp
  have hQA : IsPhaseA (Γ ⧸ Z) := phaseA_of_surjective (QuotientGroup.mk' Z)
    (QuotientGroup.mk'_surjective Z) hΓA
  have hnt : ∃ g ∈ derivedLimit (Γ ⧸ Z), ρ g ≠ 1 := by
    have h1 : ¬ derivedLimit Γ ≤ Subgroup.centralizer (Z : Set Γ) := fun h =>
      hnc (Subgroup.commutator_eq_bot_iff_le_centralizer.mpr h)
    obtain ⟨d, hd, hdc⟩ := SetLike.not_le_iff_exists.mp h1
    refine ⟨QuotientGroup.mk' Z d, ?_, fun h => hdc ?_⟩
    · rw [← LiftAux.map_derivedLimit (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)]
      exact Subgroup.mem_map_of_mem _ hd
    · refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      have h2 := hρ d ⟨z, hz⟩
      rw [h, Module.End.one_apply] at h2
      have h3 : z = d * z * d⁻¹ := congrArg Subtype.val (c.injective h2)
      conv_lhs => rw [h3]
      rw [inv_mul_cancel_right]
  have hcomm : Projectors.Commuting ρ := by
    intro i j hij a ha b hb
    obtain ⟨i0, hi0⟩ := exists_map_lift (QuotientGroup.mk' Z)
      (QuotientGroup.mk'_surjective Z) hΓA i
    obtain ⟨j0, hj0⟩ := exists_map_lift (QuotientGroup.mk' Z)
      (QuotientGroup.mk'_surjective Z) hΓA j
    have hne : i0.1 ≠ j0.1 := by
      intro h
      have : i0 = j0 := Subtype.ext h
      have e : lift i = lift j := by rw [← hi0, ← hj0, this]
      refine hij (Subtype.ext ?_)
      rw [← map_lift i, ← map_lift j, e]
    rw [← hi0] at ha
    rw [← hj0] at hb
    obtain ⟨a0, ha0, rfl⟩ := ha
    obtain ⟨b0, hb0, rfl⟩ := hb
    have h1 : ⁅a0, b0⁆ ∈ Subgroup.centralizer (Z : Set Γ) :=
      hfc i0.1 i0.2 j0.1 j0.2 hne (Subgroup.commutator_mem_commutator ha0 hb0)
    rw [← map_commutatorElement]
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := c.surjective v
    rw [hρ, Module.End.one_apply]
    refine congrArg c (Subtype.ext ?_)
    change ⁅a0, b0⁆ * z.1 * ⁅a0, b0⁆⁻¹ = z.1
    rw [← Subgroup.mem_centralizer_iff.mp h1 _ z.2, mul_inv_cancel_right]
  exact solves_adjoin_shifted 𝒦 hiso hsub hsolve Γ p Z hZab hZp hq hprop ρ c hcadd hρ r hr
    fun R k₀ k hR hk hsolveR D har S hS hmal hrel hscopes _ _ hbar new θ ψ hψ hold hQK holdK
      hnewK hstart => shifted_sol R k₀ k hR hk 𝒦 hiso hsolveR D har S hS hmal hrel hscopes
        hbar hQA ρ hirr hcomm hnt new θ ψ hψ hold hQK (fun x => hPA _ (hQK x)) holdK hnewK
        hstart

/-! ## Sections -/

/-- A quotient `H / N` of a subgroup `H` of `Γ` by a normal subgroup `N` of `H` inside `R`. -/
structure Sec (Γ : Type) [Group Γ] (R : Subgroup Γ) where
  H : Subgroup Γ
  N : Subgroup H
  normal : N.Normal
  le : N ≤ R.subgroupOf H

attribute [instance] Sec.normal

section Sections

variable {Γ : Type} [Group Γ] {R : Subgroup Γ}

/-- The group of a section. -/
abbrev Sec.Grp (s : Sec Γ R) : Type := s.H ⧸ s.N

instance [Finite Γ] : Finite (Sec Γ R) :=
  Finite.of_injective (fun s : Sec Γ R => (⟨s.H, s.N⟩ : Σ H : Subgroup Γ, Subgroup H))
    fun s t h => by
      obtain ⟨H, N, n, l⟩ := s
      obtain ⟨H', N', n', l'⟩ := t
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq h2
      rfl

/-- A subgroup of a section is a section. -/
theorem exists_sec_subgroup (s : Sec Γ R) (W : Subgroup s.Grp) :
    ∃ t : Sec Γ R, Nonempty (W ≃* t.Grp) := by
  set Hw : Subgroup s.H := W.comap (QuotientGroup.mk' s.N) with hHw
  set e := Hw.equivMapOfInjective s.H.subtype s.H.subtype_injective with he
  set f : Hw.map s.H.subtype →* W :=
    ((QuotientGroup.mk' s.N).subgroupComap W).comp e.symm.toMonoidHom with hf
  have hsurj : Function.Surjective f :=
    (MonoidHom.subgroupComap_surjective_of_surjective _ _
      (QuotientGroup.mk'_surjective _)).comp e.symm.surjective
  have hle : f.ker ≤ R.subgroupOf (Hw.map s.H.subtype) := by
    intro x hx
    have h1 : ((e.symm x : Hw) : s.H) ∈ s.N :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    have h2 : (((e.symm x : Hw) : s.H) : Γ) = (x : Γ) := by
      have h3 : e (e.symm x) = x := e.apply_symm_apply x
      exact congrArg Subtype.val h3
    have h4 := s.le h1
    change (x : Γ) ∈ R
    rw [← h2]
    exact h4
  exact ⟨⟨Hw.map s.H.subtype, f.ker, inferInstance, hle⟩,
    ⟨(QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm⟩⟩

/-- A quotient of a section by a normal subgroup inside the image of `R` is a section. -/
theorem exists_sec_quotient (s : Sec Γ R) (Z : Subgroup s.Grp) [Z.Normal]
    (hZ : Z ≤ (R.subgroupOf s.H).map (QuotientGroup.mk' s.N)) :
    ∃ t : Sec Γ R, Nonempty (s.Grp ⧸ Z ≃* t.Grp) := by
  set f : s.H →* s.Grp ⧸ Z := (QuotientGroup.mk' Z).comp (QuotientGroup.mk' s.N) with hf
  have hsurj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective Z).comp (QuotientGroup.mk'_surjective s.N)
  have hle : f.ker ≤ R.subgroupOf s.H := by
    intro x hx
    have h1 : QuotientGroup.mk' s.N x ∈ Z :=
      (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hx)
    obtain ⟨y, hy, e⟩ := hZ h1
    have h2 : y⁻¹ * x ∈ s.N := QuotientGroup.eq.mp e
    have h3 := mul_mem hy (s.le h2)
    rwa [mul_inv_cancel_left] at h3
  exact ⟨⟨s.H, f.ker, inferInstance, hle⟩,
    ⟨(QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm⟩⟩

variable {ι : Type} (G : ι → Type) [∀ i, Group (G i)]

/-- The family together with the groups of the sections in `A`. -/
def secClass (A : Set (Sec Γ R)) : GroupClass := fun K _ =>
  familyClass G K ∨ ∃ s ∈ A, Nonempty (K ≃* s.Grp)

theorem secClass_iso (A : Set (Sec Γ R)) (K K' : Type) [Group K] [Group K']
    (h : secClass G A K) (e : Nonempty (K ≃* K')) : secClass G A K' := by
  rcases h with h | ⟨s, hs, ⟨f⟩⟩
  · exact Or.inl (familyClass_iso G K K' h e)
  · obtain ⟨e⟩ := e
    exact Or.inr ⟨s, hs, ⟨e.symm.trans f⟩⟩

theorem secClass_subgroup (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    [Finite Γ] (A : Set (Sec Γ R))
    (hA : ∀ s ∈ A, ∀ t : Sec Γ R, Nat.card t.Grp < Nat.card s.Grp → t ∈ A) (K : Type)
    [Group K] (h : secClass G A K) (M : Subgroup K) : secClass G A M := by
  rcases h with h | ⟨s, hs, ⟨f⟩⟩
  · exact Or.inl (familyClass_subgroup G hsub K h M)
  set W : Subgroup s.Grp := M.map f.toMonoidHom with hW
  have eM : M ≃* W := f.subgroupMap M
  by_cases htop : W = ⊤
  · exact Or.inr ⟨s, hs, ⟨eM.trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)⟩⟩
  obtain ⟨t, ⟨g⟩⟩ := exists_sec_subgroup s W
  have hlt : Nat.card t.Grp < Nat.card s.Grp := by
    rw [← Nat.card_congr g.toEquiv]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group W) fun h =>
      htop (Subgroup.eq_top_of_card_eq W h)
  exact Or.inr ⟨t, hA s hs t hlt, ⟨eM.trans g⟩⟩

end Sections

end RadicalAux

open RadicalAux PhaseAAux SocleStructureAux LiftAux ClassInductionAux SectionInductionAux in
/-- Theorem 4.7. -/
theorem thm_4_7_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hA : ∀ i, IsPhaseA (G i))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (R : Subgroup Γ) [R.Normal] (hR : Group.IsSolvable R)
    (hquot : ∃ i, Nonempty (Γ ⧸ R ≃* G i))
    (hsection : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ¬ Group.IsSolvable (H ⧸ N) →
      (R.subgroupOf H).map (QuotientGroup.mk' N) ≠ ⊥ →
      IsPhaseA (H ⧸ N) ∧
        ∃ (p : ℕ) (Z : Subgroup (H ⧸ N)), p.Prime ∧ IsMinimalNormal Z ∧
          Z ≤ (R.subgroupOf H).map (QuotientGroup.mk' N) ∧
          (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) ∧
          (⁅derivedLimit (H ⧸ N), Z⁆ = ⊥ ∨
            FactorCommutativity (H ⧸ N) (Subgroup.centralizer (Z : Set (H ⧸ N)))))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype (Sec Γ R) := Fintype.ofFinite _
  -- the groups of the family and the sections whose image of `R` is trivial
  have hfam : ∀ s : Sec Γ R, (R.subgroupOf s.H).map (QuotientGroup.mk' s.N) = ⊥ →
      familyClass G s.Grp := by
    intro s h
    set f : s.H →* Γ ⧸ R := (QuotientGroup.mk' R).comp s.H.subtype with hf
    have hker : s.N = f.ker := by
      have h1 : f.ker = R.subgroupOf s.H := by
        rw [hf, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
        rfl
      rw [h1]
      refine le_antisymm s.le ?_
      have h2 := (Subgroup.map_eq_bot_iff _).mp h
      rwa [QuotientGroup.ker_mk'] at h2
    obtain ⟨i, ⟨e⟩⟩ := hquot
    have h1 : familyClass G (Γ ⧸ R) := ⟨i, ⟨e⟩⟩
    exact familyClass_iso G _ _ (familyClass_subgroup G hsub _ h1 f.range)
      ⟨((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivRange f)).symm⟩
  have hfamPA : ∀ (K : Type) [Group K], familyClass G K → IsPhaseA K := by
    intro K _ ⟨i, ⟨e⟩⟩
    exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective (hA i)
  have hsecPA : ∀ s : Sec Γ R, IsPhaseA s.Grp := by
    intro s
    by_cases hs : Group.IsSolvable s.Grp
    · intro U
      change Group.IsSolvable (U ⧸ socleLift U)
      infer_instance
    by_cases h : (R.subgroupOf s.H).map (QuotientGroup.mk' s.N) = ⊥
    · exact hfamPA _ (hfam s h)
    · exact (hsection s.H s.N hs h).1
  set m : ℕ := ∑ i, Nat.card (G i) + Nat.card Γ with hm
  have hbound : ∀ (A : Set (Sec Γ R)) (K : Type) [Group K], secClass G A K →
      Finite K ∧ Nat.card K ≤ m := by
    intro A K _ h
    rcases h with ⟨i, ⟨e⟩⟩ | ⟨s, -, ⟨e⟩⟩
    · exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans_le
        ((Finset.single_le_sum (f := fun j => Nat.card (G j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (Nat.le_add_right _ _))⟩
    · refine ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans_le ?_⟩
      have h1 : Nat.card s.Grp ≤ Nat.card s.H :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective s.N)
      exact (h1.trans (Subgroup.card_le_card_group s.H)).trans (Nat.le_add_left _ _)
  have key : ∀ n : ℕ, Solved (secClass G {s : Sec Γ R | Nat.card s.Grp < n}) := by
    intro n
    induction n with
    | zero =>
      intro r' hr'
      obtain ⟨k, hk⟩ := hsolve r' hr'
      refine ⟨k, cohSolves_mono (fun K _ h => ?_) hk⟩
      rcases h with h | ⟨s, hs, -⟩
      · exact h
      · exact absurd (show Nat.card s.Grp < 0 from hs) (Nat.not_lt_zero _)
    | succ n ih =>
      have step : ∀ T : Finset (Sec Γ R), (∀ s ∈ T, Nat.card s.Grp = n) →
          Solved (secClass G ({s : Sec Γ R | Nat.card s.Grp < n} ∪ ↑T)) := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro _
          rw [Finset.coe_empty, Set.union_empty]
          exact ih
        | insert s T _ ihT =>
          intro hT r' hr'
          have hT' : ∀ t ∈ T, Nat.card t.Grp = n := fun t ht =>
            hT t (Finset.mem_insert_of_mem ht)
          have hsn : Nat.card s.Grp = n := hT s (Finset.mem_insert_self _ _)
          set A : Set (Sec Γ R) := {s : Sec Γ R | Nat.card s.Grp < n} ∪ ↑T with hAdef
          have hlow : ∀ u ∈ A, ∀ t : Sec Γ R, Nat.card t.Grp < Nat.card u.Grp → t ∈ A := by
            intro u hu t ht
            refine Or.inl (show Nat.card t.Grp < n from lt_of_lt_of_le ht ?_)
            rcases hu with hu | hu
            · exact le_of_lt hu
            · exact (hT' u hu).le
          have hQs : Solved (secClass G A) := ihT hT'
          have hiso := secClass_iso G A
          have hsubA := fun (K : Type) [Group K] (h : secClass G A K) (M : Subgroup K) =>
            secClass_subgroup G hsub A hlow K h M
          suffices h : ∃ k, CohSolves (fun (K : Type) [Group K] =>
              secClass G A K ∨ Nonempty (K ≃* s.Grp)) r' k by
            obtain ⟨k, hk⟩ := h
            refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
            rcases hK with hK | ⟨u, hu, e⟩
            · exact Or.inl (Or.inl hK)
            rcases hu with hu | hu
            · exact Or.inl (Or.inr ⟨u, Or.inl hu, e⟩)
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Or.inr e
            · exact Or.inl (Or.inr ⟨u, Or.inr hu, e⟩)
          -- a section of smaller size belongs to the class
          have hsmall : ∀ (K : Type) [Group K] (t : Sec Γ R), Nonempty (K ≃* t.Grp) →
              Nat.card K < n → secClass G A K := by
            intro K _ t ⟨e⟩ hlt
            exact Or.inr ⟨t, Or.inl (show Nat.card t.Grp < n by
              rwa [← Nat.card_congr e.toEquiv]), ⟨e⟩⟩
          by_cases hsolv : Group.IsSolvable s.Grp
          · refine solves_adjoin_central
              (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
              (secClass G A) hiso hsubA m (hbound A) s.Grp ⊤ inferInstance ?_ ?_ r' hr'
              (hQs r' hr')
            · have h1 : derivedLimit s.Grp = ⊥ := by
                have h2 : Group.IsSolvable (derivedLimit s.Grp) := inferInstance
                have h3 := eq_bot_of_perfect_solvable (R := derivedLimit s.Grp)
                  (derivedLimit_perfect _)
                exact h3
              rw [h1, Subgroup.commutator_bot_left]
            · obtain ⟨i, -⟩ := hquot
              have h1 : familyClass G (⊥ : Subgroup (G i)) :=
                familyClass_subgroup G hsub (G i) ⟨i, ⟨MulEquiv.refl _⟩⟩ ⊥
              have : Subsingleton (s.Grp ⧸ (⊤ : Subgroup s.Grp)) :=
                QuotientGroup.subsingleton_quotient_top
              let := uniqueOfSubsingleton (1 : s.Grp ⧸ (⊤ : Subgroup s.Grp))
              exact Or.inl (familyClass_iso G _ _ h1 ⟨MulEquiv.ofUnique⟩)
          by_cases hRs : (R.subgroupOf s.H).map (QuotientGroup.mk' s.N) = ⊥
          · obtain ⟨k, hk⟩ := hQs r' hr'
            refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
            rcases hK with hK | e
            · exact hK
            · obtain ⟨e⟩ := e
              exact Or.inl (familyClass_iso G _ _ (hfam s hRs) ⟨e.symm⟩)
          obtain ⟨hPA, p, Z, hp, hZmin, hZR, hZab, hZp, halt⟩ := hsection s.H s.N hsolv hRs
          have : Z.Normal := hZmin.1
          have : Fact p.Prime := ⟨hp⟩
          -- the quotient by `Z` is a smaller section
          have hq : secClass G A (s.Grp ⧸ Z) := by
            obtain ⟨t, ht⟩ := exists_sec_quotient s Z hZR
            refine hsmall _ t ht ?_
            rw [← hsn, Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
            have h1 : 1 < Nat.card Z := (Subgroup.one_lt_card_iff_ne_bot Z).mpr hZmin.2.1
            exact lt_mul_of_one_lt_right Nat.card_pos h1
          rcases halt with hcen | hfc
          · have hZs : Group.IsSolvable Z := by
              refine Group.isSolvable_of_comm fun a b => ?_
              exact Subtype.ext (hZab a.1 a.2 b.1 b.2)
            exact solves_adjoin_central
              (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
              (secClass G A) hiso hsubA m (hbound A) s.Grp Z hZs hcen hq r' hr' (hQs r' hr')
          by_cases hnc : ⁅derivedLimit s.Grp, Z⁆ = ⊥
          · have hZs : Group.IsSolvable Z := by
              refine Group.isSolvable_of_comm fun a b => ?_
              exact Subtype.ext (hZab a.1 a.2 b.1 b.2)
            exact solves_adjoin_central
              (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
              (secClass G A) hiso hsubA m (hbound A) s.Grp Z hZs hnc hq r' hr' (hQs r' hr')
          refine solves_adjoin_commuting (secClass G A) hiso hsubA (fun K _ hK => ?_)
            (fun K _ hK => (hbound A K hK).1) hQs s.Grp hPA p Z hZmin hZab hZp hnc hfc hq
            (fun M hM => ?_) r' hr'
          · rcases hK with hK | ⟨t, -, ⟨e⟩⟩
            · exact hfamPA K hK
            · exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective (hsecPA t)
          · obtain ⟨t, ht⟩ := exists_sec_subgroup s M
            refine hsmall _ t ht ?_
            rw [← hsn]
            exact lt_of_le_of_ne (Subgroup.card_le_card_group M) fun h =>
              hM (Subgroup.eq_top_of_card_eq M h)
      have h := step (Finset.univ.filter fun s : Sec Γ R => Nat.card s.Grp = n)
        fun s hs => (Finset.mem_filter.mp hs).2
      have e : {s : Sec Γ R | Nat.card s.Grp < n} ∪
          ↑(Finset.univ.filter fun s : Sec Γ R => Nat.card s.Grp = n) =
          {s : Sec Γ R | Nat.card s.Grp < n + 1} := by
        ext s
        simp only [Set.mem_union, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ,
          true_and]
        omega
      rwa [e] at h
  obtain ⟨k, hk⟩ := key (Nat.card Γ + 1) r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  rcases hK with hK | ⟨⟨e⟩⟩
  · exact Or.inl hK
  let s : Sec Γ R := ⟨⊤, ⊥, inferInstance, bot_le⟩
  have es : s.Grp ≃* Γ := (QuotientGroup.quotientBot (G := (⊤ : Subgroup Γ))).trans
    Subgroup.topEquiv
  refine Or.inr ⟨s, ?_, ⟨e.trans es.symm⟩⟩
  change Nat.card s.Grp < Nat.card Γ + 1
  rw [Nat.card_congr es.toEquiv]
  exact Nat.lt_succ_self _

end CosetCSP
