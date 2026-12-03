/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Spread
import CosetCSP.Proofs.PhaseASections

/-!
# Non-abelian chief factors inside the Phase-A residual

Given Schreier's conjecture: if a non-abelian minimal normal subgroup `T` with trivial centralizer
sits in a Phase-B group, then `T` has five independent perfect subgroups. Hence in a group without
ten of them, only one non-abelian chief factor lies at the top of the Phase-A residual: everything
below it is solvable.
-/

open scoped commutatorElement

namespace CosetCSP

namespace ChiefAux

open SpreadAux FactorAux

/-- The data of a non-abelian minimal normal subgroup. -/
theorem minimal_data {Q : Type} [Group Q] [Finite Q] (T : Subgroup Q) (hT : IsMinimalNormal T)
    (hna : ¬ ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) :
    ⁅T, T⁆ = T ∧ solvRadical T = ⊥ ∧ socle T = ⊤ := by
  have : T.Normal := hT.1
  have hp : ⁅T, T⁆ = T := by
    refine (hT.2.2 _ inferInstance (Subgroup.commutator_le_left T T)).resolve_left fun h =>
      hna fun a ha b hb => ?_
    have h1 : ⁅a, b⁆ ∈ ⁅T, T⁆ := Subgroup.commutator_mem_commutator ha hb
    rwa [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
  refine ⟨hp, ?_, ?_⟩
  · have hn : ((solvRadical T).map T.subtype).Normal := by
      refine ⟨fun x hx q => ?_⟩
      obtain ⟨r, hr, rfl⟩ := hx
      let c : T ≃* T := MulAut.conjNormal q
      have h1 : (solvRadical T).map c.toMonoidHom ≤ solvRadical T :=
        solvRadical_map_le c.toMonoidHom c.surjective
      exact ⟨c r, h1 ⟨r, hr, rfl⟩, MulAut.conjNormal_apply q r⟩
    rcases hT.2.2 _ hn (Subgroup.map_subtype_le _) with h | h
    · exact (Subgroup.map_eq_bot_iff_of_injective _ T.subtype_injective).mp h
    exfalso
    have htop : solvRadical T = ⊤ := by
      refine Subgroup.map_injective T.subtype_injective ?_
      rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have h1 := (text_solvRadical_proved T).1
    rw [htop] at h1
    have : Group.IsSolvable T := Group.isSolvable_of_surjective
      (f := (⊤ : Subgroup T).subtype) fun x => ⟨⟨x, trivial⟩, rfl⟩
    exact hT.2.1 (LiftAux.eq_bot_of_perfect_solvable hp)
  · have hn : ((socle T).map T.subtype).Normal := by
      refine ⟨fun x hx q => ?_⟩
      obtain ⟨r, hr, rfl⟩ := hx
      let c : T ≃* T := MulAut.conjNormal q
      have h1 : c r ∈ socle T := by
        rw [← PGroupAux.socle_map_equiv c]
        exact ⟨r, hr, rfl⟩
      exact ⟨c r, h1, MulAut.conjNormal_apply q r⟩
    have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT.2.1
    have htop : (⊤ : Subgroup T) ≠ ⊥ := top_ne_bot
    obtain ⟨M, hM, -⟩ := PhaseAAux.exists_minimalNormal_le (⊤ : Subgroup T) inferInstance htop
    have hne : (socle T).map T.subtype ≠ ⊥ := fun h => by
      have h1 := (Subgroup.map_eq_bot_iff_of_injective _ T.subtype_injective).mp h
      have h2 : M ≤ socle T :=
        le_iSup (fun N : {N : Subgroup T // IsMinimalNormal N} => N.1) ⟨M, hM⟩
      exact hM.2.1 (le_bot_iff.mp (h1 ▸ h2))
    have h := (hT.2.2 _ hn (Subgroup.map_subtype_le _)).resolve_left hne
    refine Subgroup.map_injective T.subtype_injective ?_
    rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- The simple factors of a group with trivial radical which equals its socle. -/
theorem factors_data {X : Type} [Group X] [Finite X] (hr : solvRadical X = ⊥)
    (hs : socle X = ⊤) :
    (∀ i : Factors X, IsSimpleGroup (lift i) ∧ ¬ ∀ a ∈ lift i, ∀ b ∈ lift i, a * b = b * a) ∧
    ⨆ i : Factors X, lift i = ⊤ ∧
    ∀ i j : Factors X, i ≠ j → ∀ a ∈ lift i, ∀ b ∈ lift j, a * b = b * a := by
  have hinj : Function.Injective (rad X) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hr]
  let e : X ≃* X ⧸ solvRadical X :=
    MulEquiv.ofBijective (rad X) ⟨hinj, QuotientGroup.mk'_surjective _⟩
  have hr0 := PhaseAAux.solvRadical_quotient_eq_bot X
  refine ⟨fun i => ?_, ?_, fun i j hij a ha b hb => ?_⟩
  · let f : lift i ≃* i.1 := ((lift i).equivMapOfInjective (rad X) hinj).trans
      (MulEquiv.subgroupCongr (map_lift i))
    have : IsSimpleGroup i.1 := i.2.2.2
    refine ⟨f.isSimpleGroup, fun hab => ?_⟩
    refine SocleStructureAux.factor_nonab hr0 i.2 fun a ha b hb => ?_
    rw [← map_lift i] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    rw [← map_mul, ← map_mul, hab x hx y hy]
  · refine Subgroup.map_injective (f := rad X) hinj ?_
    rw [Subgroup.map_iSup, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    refine eq_top_iff.mpr ?_
    have h1 : socle (X ⧸ solvRadical X) = ⊤ := by
      rw [← PGroupAux.socle_map_equiv e, hs]
      exact Subgroup.map_top_of_surjective _ e.surjective
    rw [← h1]
    refine (SocleStructureAux.socle_le_iSup_factors hr0).trans (iSup_le fun E => ?_)
    refine le_trans ?_ (le_iSup (fun i : Factors X => (lift i).map (rad X)) ⟨E.1, E.2⟩)
    exact (map_lift (⟨E.1, E.2⟩ : Factors X)).ge
  · have h := comm_mem_radical hij ha hb
    rwa [hr, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h

/-- A group embedding into a Phase-A group has a solvable outer-socle quotient. -/
theorem outer_of_embedding {V A : Type} [Group V] [Group A] [Finite V] (hA : IsPhaseA A)
    (g : V →* A) (hg : Function.Injective g) : OuterSocleQuotientSolvable V :=
  PhaseAAux.outer_of_surjective' (MonoidHom.ofInjective hg).symm.toMonoidHom
    (MonoidHom.ofInjective hg).symm.surjective (hA g.range)

theorem phaseA_mulAut (hOut : SchreierConjecture) (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a) (hA : IsPhaseA S) :
    IsPhaseA (MulAut S) := by
  intro U
  have : Finite (MulAut S) := Finite.of_injective (fun f => (f : S → S)) DFunLike.coe_injective
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    rw [hI]
    infer_instance
  have hq : Group.IsSolvable (MulAut S ⧸ I) := hOut S
  set V : Subgroup U := I.subgroupOf U with hV
  have : V.Normal := inferInstanceAs (I.subgroupOf U).Normal
  have hUV : Group.IsSolvable (U ⧸ V) := by
    let g : U ⧸ V →* MulAut S ⧸ I := QuotientGroup.map V I U.subtype le_rfl
    refine Group.isSolvable_of_isSolvable_injective (f := g) ?_
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective V x
    exact (QuotientGroup.eq_one_iff u).mpr ((QuotientGroup.eq_one_iff (u : MulAut S)).mp hx)
  have hcen : Subgroup.center S = ⊥ := by
    rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
    · exact h
    refine absurd (fun a b : S => ?_) hna
    have : b ∈ Subgroup.center S := h ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp this a
  have hconj : Function.Injective (MulAut.conj : S →* MulAut S) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    have h1 : x ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun y => by
      have h2 : x * y * x⁻¹ = y := DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y
      exact (mul_inv_eq_iff_eq_mul.mp h2).symm
    rwa [hcen, Subgroup.mem_bot] at h1
  have hIA : IsPhaseA I := phaseA_of_surjective
    (MonoidHom.ofInjective hconj).toMonoidHom (MonoidHom.ofInjective hconj).surjective hA
  have hVo : OuterSocleQuotientSolvable V := by
    refine outer_of_embedding hIA ((U.subtype.comp V.subtype).codRestrict I fun v => v.2) ?_
    intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : I => (z : MulAut S)) e))
  exact TowerAux.outer_of_solvable_quotient V hUV hVo

/-- A criterion for Phase A: simple Phase-A subgroups with trivial common centralizer which are
permuted through a solvable group. -/
theorem phaseA_of_factors (hOut : SchreierConjecture) {Q ι : Type} [Group Q] [Finite Q]
    [Finite ι] (E : ι → Subgroup Q) (hS : ∀ i, IsSimpleGroup (E i))
    (hna : ∀ i, ¬ ∀ a b : E i, a * b = b * a) (hA : ∀ i, IsPhaseA (E i))
    (hC : ∀ q : Q, (∀ i, ∀ x ∈ E i, q * x = x * q) → q = 1) (σ : Q →* Equiv.Perm ι)
    (hσ : ∀ q i, (E i).map (MulAut.conj q).toMonoidHom = E (σ q i))
    (hsol : Group.IsSolvable σ.range) : IsPhaseA Q := by
  intro U
  set V : Subgroup U := (σ.comp U.subtype).ker with hV
  have : V.Normal := inferInstanceAs (σ.comp U.subtype).ker.Normal
  have hUV : Group.IsSolvable (U ⧸ V) := by
    let g : U ⧸ V →* σ.range := QuotientGroup.lift V
      ((σ.comp U.subtype).codRestrict σ.range fun u => ⟨u.1, rfl⟩) fun u hu =>
        Subtype.ext (MonoidHom.mem_ker.mp hu)
    refine Group.isSolvable_of_isSolvable_injective (f := g) ?_
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective V x
    exact (QuotientGroup.eq_one_iff u).mpr (MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hx) :))
  have hn : ∀ (v : V) (i : ι), ((v : U) : Q) ∈ Subgroup.normalizer (E i : Set Q) := by
    intro v i
    have h1 : (E i).map (MulAut.conj ((v : U) : Q)).toMonoidHom = E i := by
      rw [hσ]
      have h2 : σ ((v : U) : Q) = 1 := v.2
      rw [h2]
      rfl
    refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => ?_, fun hh => ?_⟩
    · exact h1.le ⟨h, hh, rfl⟩
    · obtain ⟨y, hy, e⟩ := h1.ge hh
      have : y = h := (MulAut.conj ((v : U) : Q)).injective e
      exact this ▸ hy
  let g : V →* ∀ i, MulAut (E i) := Pi.monoidHom fun i =>
    (E i).normalizerMonoidHom.comp ((U.subtype.comp V.subtype).codRestrict _ fun v => hn v i)
  have hg : Function.Injective g := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro v hv
    have h1 : ((v : U) : Q) = 1 := by
      refine hC _ fun i x hx => ?_
      have h2 := congrFun (MonoidHom.mem_ker.mp hv) i
      have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 ⟨x, hx⟩)
      change ((v : U) : Q) * x * ((v : U) : Q)⁻¹ = x at h3
      exact mul_inv_eq_iff_eq_mul.mp h3
    exact Subtype.ext (Subtype.ext h1)
  have hP : ∀ i, IsPhaseA (MulAut (E i)) := fun i => by
    have := hS i
    exact phaseA_mulAut hOut (E i) (hna i) (hA i)
  have : ∀ i, Finite (MulAut (E i)) := fun i =>
    Finite.of_injective (fun f => (f : E i → E i)) DFunLike.coe_injective
  have hprod : IsPhaseA g.range := lem_4_9_subdirect_proved _ hP g.range
  have hVo : OuterSocleQuotientSolvable V := outer_of_embedding hprod g.rangeRestrict
    fun a b e => hg (congrArg Subtype.val e)
  exact TowerAux.outer_of_solvable_quotient V hUV hVo

/-- A non-abelian minimal normal subgroup with trivial centralizer in a Phase-B group has five
independent perfect subgroups. -/
theorem spread_of_heavy (hOut : SchreierConjecture) {Q : Type} [Group Q] [Finite Q]
    (T : Subgroup Q) [T.Normal] (hT : IsMinimalNormal T)
    (hna : ¬ ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hC : Subgroup.centralizer (T : Set Q) = ⊥) (hB : ¬ IsPhaseA Q) : Spread T 5 := by
  obtain ⟨-, hr, hs⟩ := minimal_data T hT hna
  by_cases h5 : 5 ≤ Nat.card (Factors T)
  · exact of_factors h5
  obtain ⟨hsimp, hgen, -⟩ := factors_data hr hs
  by_cases hA : ∀ i : Factors T, IsPhaseA (lift i)
  · exfalso
    refine hB ?_
    obtain ⟨π, hπ⟩ := ResidualAux.factor_action (MulAut.conjNormal (H := T))
    let E : Factors T → Subgroup Q := fun i => (lift i).map T.subtype
    let f : ∀ i : Factors T, lift i ≃* E i := fun i =>
      (lift i).equivMapOfInjective T.subtype T.subtype_injective
    refine phaseA_of_factors hOut E (fun i => ?_) (fun i hab => ?_) (fun i => ?_)
      (fun q hq => ?_) π (fun q i => ?_) ?_
    · have := (hsimp i).1
      exact (f i).symm.isSimpleGroup
    · refine (hsimp i).2 fun a ha b hb => ?_
      have h1 := congrArg (f i).symm (hab (f i ⟨a, ha⟩) (f i ⟨b, hb⟩))
      rw [map_mul, map_mul, (f i).symm_apply_apply, (f i).symm_apply_apply] at h1
      exact congrArg Subtype.val h1
    · exact phaseA_of_surjective (f i).toMonoidHom (f i).surjective (hA i)
    · have h1 : q ∈ Subgroup.centralizer (T : Set Q) := by
        refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
        have h2 : T ≤ Subgroup.centralizer ({q} : Set Q) := by
          have e : T = ⨆ i, E i := by
            rw [← Subgroup.map_iSup, hgen, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
          conv_lhs => rw [e]
          refine iSup_le fun i y hy => Subgroup.mem_centralizer_iff.mpr ?_
          rintro _ rfl
          exact hq i y hy
        exact (Subgroup.mem_centralizer_iff.mp (h2 hx) q rfl).symm
      rwa [hC, Subgroup.mem_bot] at h1
    · change ((lift i).map T.subtype).map (MulAut.conj q).toMonoidHom =
        (lift (π q i)).map T.subtype
      rw [← hπ, Subgroup.map_map, Subgroup.map_map]
      congr 1
    · have h4 : Nat.card (Factors T) ≤ 4 := by omega
      have : Group.IsSolvable (Equiv.Perm (Factors T)) := Equiv.Perm.isSolvable h4
      infer_instance
  · obtain ⟨i, hi⟩ := not_forall.mp hA
    obtain ⟨H, hH⟩ : ∃ H : Subgroup (lift i), 5 ≤ Nat.card (Factors H) := by
      by_contra h
      push Not at h
      exact hi (ResidualAux.phaseA_of_count hOut _ fun H => Nat.le_of_lt_succ (h H))
    exact map (lift i).subtype (lift i).subtype_injective
      (map H.subtype H.subtype_injective (of_factors hH))

/-- A non-abelian chief factor `X / Y` inside the Phase-A residual, seen in the quotient by its
centralizer. -/
theorem chief (hOut : SchreierConjecture) {K : Type} [Group K] [Finite K] (X Y : Subgroup K)
    [X.Normal] [Y.Normal] (hYX : Y ≤ X) (hne : Y ≠ X)
    (hmax : ∀ M : Subgroup K, M.Normal → Y ≤ M → M ≤ X → M = Y ∨ M = X) (hX : ⁅X, X⁆ = X)
    (hres : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → X ≤ N) :
    ∃ (C : Subgroup K) (_ : C.Normal), X ⊓ C = Y ∧ IsMinimalNormal (X.map (QuotientGroup.mk' C)) ∧
      (¬ ∀ a ∈ X.map (QuotientGroup.mk' C), ∀ b ∈ X.map (QuotientGroup.mk' C), a * b = b * a) ∧
      Subgroup.centralizer (X.map (QuotientGroup.mk' C) : Set (K ⧸ C)) = ⊥ ∧
      ¬ IsPhaseA (K ⧸ C) ∧ Spread (X.map (QuotientGroup.mk' C)) 5 := by
  obtain ⟨C, hCd⟩ : ∃ C : Subgroup K, C = (Subgroup.centralizer
      (X.map (QuotientGroup.mk' Y) : Set (K ⧸ Y))).comap (QuotientGroup.mk' Y) := ⟨_, rfl⟩
  have memC : ∀ c, c ∈ C ↔ ∀ x ∈ X, ⁅c, x⁆ ∈ Y := by
    intro c
    have key : ∀ x, ⁅c, x⁆ ∈ Y ↔ QuotientGroup.mk' Y x * QuotientGroup.mk' Y c =
        QuotientGroup.mk' Y c * QuotientGroup.mk' Y x := by
      intro x
      rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).symm
    rw [hCd]
    constructor
    · intro h x hx
      exact (key x).mpr (Subgroup.mem_centralizer_iff.mp h _ ⟨x, hx, rfl⟩)
    · intro h
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (key x).mp (h x hx)
  have hCn : C.Normal := by
    refine ⟨fun c hc g => (memC _).mpr fun x hx => ?_⟩
    have h1 : g⁻¹ * x * g ∈ X := by
      have := (inferInstance : X.Normal).conj_mem x hx g⁻¹
      rwa [inv_inv] at this
    have h2 := (inferInstance : Y.Normal).conj_mem _ ((memC c).mp hc _ h1) g
    have e : ⁅g * c * g⁻¹, x⁆ = g * ⁅c, g⁻¹ * x * g⁆ * g⁻¹ := by
      simp only [commutatorElement_def]
      group
    rwa [e]
  have hint : X ⊓ C = Y := by
    have hYC : Y ≤ X ⊓ C := by
      refine fun y hy => ⟨hYX hy, (memC y).mpr fun x _ => ?_⟩
      have h1 := Y.mul_mem hy ((inferInstance : Y.Normal).conj_mem _ (Y.inv_mem hy) x)
      have e : ⁅y, x⁆ = y * (x * y⁻¹ * x⁻¹) := by
        simp only [commutatorElement_def]
        group
      rwa [e]
    refine (hmax _ inferInstance hYC inf_le_left).resolve_right fun h => hne ?_
    have h1 : ⁅X, X⁆ ≤ Y := by
      refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
      have : a ∈ X ⊓ C := h.symm ▸ ha
      exact (memC a).mp this.2 b hb
    exact le_antisymm hYX (hX ▸ h1)
  have hXC : ¬ X ≤ C := fun h => hne (hint.symm.trans (inf_of_le_left h))
  have hTn : (X.map (QuotientGroup.mk' C)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective C)
  have hmin : IsMinimalNormal (X.map (QuotientGroup.mk' C)) := by
    refine ⟨hTn, fun h => hXC ?_, fun M hM hMT => ?_⟩
    · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
      exact h
    have := hM
    have hY' : Y ≤ M.comap (QuotientGroup.mk' C) ⊓ X := by
      refine fun y hy => ⟨?_, hYX hy⟩
      have hyC : y ∈ C := (hint.ge hy).2
      have h1 : QuotientGroup.mk' C y = 1 := (QuotientGroup.eq_one_iff y).mpr hyC
      change QuotientGroup.mk' C y ∈ M
      rw [h1]
      exact one_mem M
    rcases hmax _ inferInstance hY' inf_le_right with h | h
    · refine Or.inl ((Subgroup.eq_bot_iff_forall _).mpr fun m hm => ?_)
      obtain ⟨x, hx, rfl⟩ := hMT hm
      have h1 : x ∈ Y := h ▸ ⟨hm, hx⟩
      exact (QuotientGroup.eq_one_iff x).mpr (hint.ge h1).2
    · refine Or.inr (le_antisymm hMT ?_)
      rintro _ ⟨x, hx, rfl⟩
      have h1 : x ∈ M.comap (QuotientGroup.mk' C) ⊓ X := h.symm ▸ hx
      exact h1.1
  have hna : ¬ ∀ a ∈ X.map (QuotientGroup.mk' C), ∀ b ∈ X.map (QuotientGroup.mk' C),
      a * b = b * a := by
    intro hab
    refine hne (le_antisymm hYX (hX.symm.le.trans
      (Subgroup.commutator_le.mpr fun a ha b hb => ?_)))
    have h1 : ⁅a, b⁆ ∈ C := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' C ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hab _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h2 : ⁅a, b⁆ ∈ X := hX.le (Subgroup.commutator_mem_commutator ha hb)
    exact hint.le ⟨h2, h1⟩
  have hcen : Subgroup.centralizer (X.map (QuotientGroup.mk' C) : Set (K ⧸ C)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun q hq => ?_
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C q
    refine (QuotientGroup.eq_one_iff c).mpr ((memC c).mpr fun x hx => ?_)
    have h1 : ⁅c, x⁆ ∈ C := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' C ⁅c, x⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_centralizer_iff.mp hq _ ⟨x, hx, rfl⟩).symm
    have h2 : ⁅c, x⁆ ∈ X := by
      have h3 := X.mul_mem ((inferInstance : X.Normal).conj_mem x hx c) (X.inv_mem hx)
      rwa [commutatorElement_def]
    exact hint.le ⟨h2, h1⟩
  have hB : ¬ IsPhaseA (K ⧸ C) := fun h => hXC (hres C h)
  exact ⟨C, hCn, hint, hmin, hna, hcen, hB, spread_of_heavy hOut _ hmin hna hcen hB⟩

theorem exists_below {K : Type} [Group K] [Finite K] (X : Subgroup K) (hX : X ≠ ⊥) :
    ∃ (Y : Subgroup K) (_ : Y.Normal), Y ≤ X ∧ Y ≠ X ∧
      ∀ M : Subgroup K, M.Normal → Y ≤ M → M ≤ X → M = Y ∨ M = X := by
  obtain ⟨Y, ⟨hYn, hYX, hne⟩, hmax⟩ := Set.exists_max_image
    {Y : Subgroup K | Y.Normal ∧ Y ≤ X ∧ Y ≠ X} (fun Y => Nat.card Y) (Set.toFinite _)
    ⟨⊥, inferInstance, bot_le, hX.symm⟩
  refine ⟨Y, hYn, hYX, hne, fun M hM h1 h2 => ?_⟩
  by_cases h : M = X
  · exact Or.inr h
  exact Or.inl (Subgroup.eq_of_le_of_card_ge h1 (hmax M ⟨hM, h2, h⟩)).symm

/-- Inner on each of commuting generating factors implies inner. -/
theorem conj_of_parts {T ι : Type} [Group T] [Finite ι] (E : ι → Subgroup T)
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ E i, ∀ b ∈ E j, a * b = b * a) (hgen : ⨆ i, E i = ⊤)
    (α : T →* T) (h : ∀ i, ∃ e ∈ E i, ∀ x ∈ E i, α x = e * x * e⁻¹) :
    ∃ t : T, ∀ x, α x = t * x * t⁻¹ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have main : ∀ s : Finset ι, ∃ t ∈ ⨆ i ∈ s, E i, ∀ i ∈ s, ∀ x ∈ E i, α x = t * x * t⁻¹ := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, one_mem _, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j s hj ih =>
      obtain ⟨t, ht, hts⟩ := ih
      obtain ⟨e, he, hej⟩ := h j
      have hle : (⨆ i ∈ s, E i) ≤ ⨆ i ∈ insert j s, E i :=
        iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ insert j s) => E i) i
          (Finset.mem_insert_of_mem hi)
      refine ⟨t * e, mul_mem (hle ht) (le_iSup₂ (f := fun i (_ : i ∈ insert j s) => E i) j
        (Finset.mem_insert_self j s) he), fun i hi x hx => ?_⟩
      have e1 : t * e * x * (t * e)⁻¹ = t * (e * x * e⁻¹) * t⁻¹ := by group
      rw [e1]
      rcases Finset.mem_insert.mp hi with hij | hi
      · subst hij
        have hy : e * x * e⁻¹ ∈ E i := mul_mem (mul_mem he hx) (inv_mem he)
        have hc : (⨆ l ∈ s, E l) ≤ Subgroup.centralizer ({e * x * e⁻¹} : Set T) := by
          refine iSup₂_le fun l hl a ha => Subgroup.mem_centralizer_iff.mpr ?_
          rintro _ rfl
          exact (hcomm l i (fun h => hj (h ▸ hl)) a ha _ hy).symm
        have h1 := Subgroup.mem_centralizer_iff.mp (hc ht) _ rfl
        rw [← h1, mul_inv_cancel_right]
        exact hej x hx
      · have h1 : e * x * e⁻¹ = x := by
          rw [← hcomm i j (fun h => hj (h ▸ hi)) x hx e he, mul_inv_cancel_right]
        rw [h1]
        exact hts i hi x hx
  obtain ⟨t, -, ht⟩ := main Finset.univ
  refine ⟨t, fun x => ?_⟩
  have hle : (⨆ i, E i) ≤ α.eqLocus (MulAut.conj t).toMonoidHom :=
    iSup_le fun i y hy => ht i (Finset.mem_univ i) y hy
  exact hle (hgen ▸ Subgroup.mem_top x)

/-- Below the top chief factor of the Phase-A residual everything is solvable. -/
theorem solvable_below (hOut : SchreierConjecture) {K : Type} [Group K] [Finite K]
    (A D : Subgroup K) [A.Normal] [D.Normal] (hDA : D ≤ A) (hne : D ≠ A)
    (hmax : ∀ M : Subgroup K, M.Normal → D ≤ M → M ≤ A → M = D ∨ M = A) (hA : ⁅A, A⁆ = A)
    (hres : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → A ≤ N)
    (h10 : ¬ Spread K 10) : Group.IsSolvable D := by
  by_contra hD
  obtain ⟨D1, hD1⟩ : ∃ D1 : Subgroup K, D1 = (derivedLimit D).map D.subtype := ⟨_, rfl⟩
  have hD1n : D1.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hD1] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    let c : D ≃* D := MulAut.conjNormal g
    exact ⟨c y, PGroupAux.derivedLimit_map_le c.toMonoidHom ⟨y, hy, rfl⟩,
      MulAut.conjNormal_apply g y⟩
  have hD1p : ⁅D1, D1⁆ = D1 := by
    rw [hD1]
    exact LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
  have hD1D : D1 ≤ D := hD1 ▸ Subgroup.map_subtype_le _
  have hD1ne : D1 ≠ ⊥ := by
    intro h
    rw [hD1, Subgroup.map_eq_bot_iff_of_injective _ D.subtype_injective] at h
    obtain ⟨n, hn⟩ := exists_derivedLimit_eq D
    exact hD ⟨⟨n, hn.symm.trans h⟩⟩
  obtain ⟨Y, hYn, hYX, hYne, hYmax⟩ := exists_below D1 hD1ne
  obtain ⟨B, hBn, hint1, hmin1, hna1, hcen1, -, hS1⟩ := chief hOut D1 Y hYX hYne hYmax hD1p
    (fun N _ h => (hD1D.trans hDA).trans (hres N h))
  obtain ⟨N, hNn, hint2, -, -, -, -, hS2⟩ := chief hOut A D hDA hne hmax hA hres
  have hDN : D ≤ N := hint2.ge.trans inf_le_right
  have hD1A : D1 ≤ A := hD1D.trans hDA
  by_cases hcase : (A ⊓ B) ⊔ D = A
  · -- the two chief factors are independent
    set M0 : Subgroup K := D1 ⊔ (A ⊓ B) with hM0
    have h1 : ∀ m : M0, QuotientGroup.mk' B (m : K) ∈ D1.map (QuotientGroup.mk' B) := by
      intro m
      have h : M0.map (QuotientGroup.mk' B) ≤ D1.map (QuotientGroup.mk' B) := by
        rw [hM0, Subgroup.map_sup]
        refine sup_le le_rfl ?_
        have : (A ⊓ B).map (QuotientGroup.mk' B) = ⊥ := by
          rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
          exact inf_le_right
        rw [this]
        exact bot_le
      exact h ⟨m, m.2, rfl⟩
    have h2 : ∀ m : M0, QuotientGroup.mk' N (m : K) ∈ A.map (QuotientGroup.mk' N) := fun m =>
      ⟨m, (sup_le hD1A inf_le_left : M0 ≤ A) m.2, rfl⟩
    let g : M0 →* D1.map (QuotientGroup.mk' B) × A.map (QuotientGroup.mk' N) :=
      (((QuotientGroup.mk' B).comp M0.subtype).codRestrict _ h1).prod
        (((QuotientGroup.mk' N).comp M0.subtype).codRestrict _ h2)
    have hg : Function.Surjective g := by
      rintro ⟨⟨_, d, hd, rfl⟩, ⟨_, a, ha, rfl⟩⟩
      obtain ⟨c, hc, e, he, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hcase.ge ha)
      have hm : d * c ∈ M0 := Subgroup.mul_mem_sup hd hc
      have one : ∀ (X : Subgroup K) [X.Normal], ∀ x ∈ X, QuotientGroup.mk' X x = 1 :=
        fun X _ x hx => (QuotientGroup.eq_one_iff x).mpr hx
      refine ⟨⟨d * c, hm⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change QuotientGroup.mk' B (d * c) = QuotientGroup.mk' B d
        rw [map_mul, one B c hc.2, mul_one]
      · change QuotientGroup.mk' N (d * c) = QuotientGroup.mk' N (c * e)
        rw [map_mul, map_mul, one N d (hDN (hD1D hd)), one N e (hDN he), one_mul, mul_one]
    exact h10 (map M0.subtype M0.subtype_injective (of_surjective g hg (prod hS1 hS2)))
  · -- the lower chief factor sees the upper one through the permutation of its factors
    have hAB : A ⊓ B ≤ D := by
      have h := (hmax _ inferInstance le_sup_right (sup_le inf_le_left hDA)).resolve_right hcase
      exact le_sup_left.trans h.le
    obtain ⟨-, hr, hs⟩ := minimal_data _ hmin1 hna1
    obtain ⟨hsimp, hgen, hcomm⟩ := factors_data hr hs
    set T1 : Subgroup (K ⧸ B) := D1.map (QuotientGroup.mk' B) with hT1
    have : T1.Normal := hmin1.1
    let α : K →* MulAut T1 := (MulAut.conjNormal (H := T1)).comp (QuotientGroup.mk' B)
    obtain ⟨π, hπ⟩ := ResidualAux.factor_action α
    have hs9 : Nat.card (Factors T1) ≤ 9 := by
      by_contra h
      have h1 : Spread T1 10 := of_factors (by omega)
      exact h10 (map D1.subtype D1.subtype_injective
        (of_surjective ((QuotientGroup.mk' B).subgroupMap D1)
          ((QuotientGroup.mk' B).subgroupMap_surjective D1) h1))
    set A0 : Subgroup K := π.ker ⊓ A with hA0
    have hA0D : A0 ≤ D := by
      rcases hmax (A0 ⊔ D) inferInstance le_sup_right (sup_le inf_le_right hDA) with h | h
      · exact le_sup_left.trans h.le
      exfalso
      have hkeep : ∀ (a : A0) (i : Factors T1),
          (lift i).map (α a.1).toMonoidHom = lift i := by
        intro a i
        have h1 : π a.1 = 1 := a.2.1
        rw [hπ, h1]
        rfl
      let res : ∀ i : Factors T1, A0 →* MulAut (lift i) := fun i =>
        { toFun := fun a => ((α a.1).subgroupMap (lift i)).trans
            (MulEquiv.subgroupCongr (hkeep a i))
          map_one' := MulEquiv.ext fun x => Subtype.ext (by
            change α ((1 : A0) : K) x.1 = x.1
            rw [OneMemClass.coe_one, map_one]
            rfl)
          map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
            change α ((a * b : A0) : K) x.1 = α a.1 (α b.1 x.1)
            rw [MulMemClass.coe_mul, map_mul]
            rfl) }
      have hfin : ∀ i : Factors T1, Finite (MulAut (lift i)) := fun i =>
        Finite.of_injective (fun f => (f : lift i → lift i)) DFunLike.coe_injective
      have hOutn : ∀ i : Factors T1, (MulAut.conj : lift i →* MulAut (lift i)).range.Normal :=
        fun i => inferInstance
      let θ : A0 →* ∀ i : Factors T1,
          MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range :=
        Pi.monoidHom fun i => (QuotientGroup.mk' _).comp (res i)
      have hsolOut : ∀ i : Factors T1, Group.IsSolvable
          (MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range) := fun i => by
        have := (hsimp i).1
        exact hOut (lift i)
      have hθsol : Group.IsSolvable θ.range :=
        PhaseAAux.solvable_of_separating (fun i : Factors T1 =>
          MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range)
          (fun i => (Pi.evalMonoidHom (fun i : Factors T1 =>
            MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range) i).comp
              θ.range.subtype) fun y hy => Subtype.ext (funext hy)
      have hker : θ.ker ≤ D.comap A0.subtype := by
        intro a ha
        have hinner : ∀ i : Factors T1, ∃ e ∈ lift i, ∀ x ∈ lift i,
            (α a.1).toMonoidHom x = e * x * e⁻¹ := by
          intro i
          have h1 := congrFun (MonoidHom.mem_ker.mp ha) i
          obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff (res i a)).mp h1
          refine ⟨e.1, e.2, fun x hx => ?_⟩
          exact (congrArg Subtype.val (DFunLike.congr_fun he ⟨x, hx⟩)).symm
        obtain ⟨t, ht⟩ := conj_of_parts (fun i : Factors T1 => lift i) hcomm hgen _ hinner
        obtain ⟨d, hd, hdt⟩ := t.2
        have h2 : QuotientGroup.mk' B (d⁻¹ * a.1) = 1 := by
          have h3 : QuotientGroup.mk' B (d⁻¹ * a.1) ∈
              Subgroup.centralizer (T1 : Set (K ⧸ B)) := by
            refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
            have h4 := congrArg Subtype.val (ht ⟨x, hx⟩)
            change QuotientGroup.mk' B a.1 * x * (QuotientGroup.mk' B a.1)⁻¹ =
              (t : K ⧸ B) * x * (t : K ⧸ B)⁻¹ at h4
            rw [← hdt] at h4
            rw [map_mul, map_inv]
            have h5 : (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1 * x *
                (QuotientGroup.mk' B a.1)⁻¹ * QuotientGroup.mk' B d = x := by
              have e5 : (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1 * x *
                  (QuotientGroup.mk' B a.1)⁻¹ * QuotientGroup.mk' B d =
                  (QuotientGroup.mk' B d)⁻¹ * (QuotientGroup.mk' B a.1 * x *
                  (QuotientGroup.mk' B a.1)⁻¹) * QuotientGroup.mk' B d := by group
              rw [e5, h4]
              group
            calc x * ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1)
                = ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1 * x *
                    (QuotientGroup.mk' B a.1)⁻¹ * QuotientGroup.mk' B d) *
                    ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1) := by rw [h5]
              _ = (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a.1 * x := by group
          rwa [hcen1, Subgroup.mem_bot] at h3
        have h6 : d⁻¹ * a.1 ∈ D :=
          hAB ⟨A.mul_mem (A.inv_mem (hD1A hd)) a.2.2, (QuotientGroup.eq_one_iff _).mp h2⟩
        have h7 := D.mul_mem (hD1D hd) h6
        rwa [mul_inv_cancel_left] at h7
      -- so `A / D` is solvable and perfect
      let q := QuotientGroup.mk' D
      let φ : A0 ⧸ θ.ker →* K ⧸ D := QuotientGroup.lift θ.ker (q.comp A0.subtype)
        fun a ha => (QuotientGroup.eq_one_iff _).mpr (hker ha)
      have hsolq : Group.IsSolvable (A0 ⧸ θ.ker) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (QuotientGroup.quotientKerEquivRange θ).toMonoidHom)
          (QuotientGroup.quotientKerEquivRange θ).injective
      have hmap : A.map q = φ.range := by
        have e1 : A.map q = A0.map q := by
          conv_lhs => rw [← h]
          rw [Subgroup.map_sup]
          have : D.map q = ⊥ := by
            rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
          rw [this, sup_bot_eq]
        rw [e1]
        refine le_antisymm ?_ ?_
        · rintro _ ⟨a, ha, rfl⟩
          exact ⟨QuotientGroup.mk' θ.ker ⟨a, ha⟩, rfl⟩
        · rintro _ ⟨z, rfl⟩
          obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective θ.ker z
          exact ⟨a.1, a.2, rfl⟩
      have : Group.IsSolvable (A.map q) := by
        rw [hmap]
        exact Group.isSolvable_of_surjective (f := φ.rangeRestrict) φ.rangeRestrict_surjective
      have h8 : A.map q = ⊥ := LiftAux.eq_bot_of_perfect_solvable (LiftAux.map_perfect hA q)
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h8
      exact hne (le_antisymm hDA h8)
    let πA : A →* Equiv.Perm (Factors T1) := π.comp A.subtype
    have hkerN : πA.ker ≤ ((QuotientGroup.mk' N).comp A.subtype).ker := fun a ha =>
      (QuotientGroup.eq_one_iff _).mpr (hDN (hA0D ⟨ha, a.2⟩))
    let f : A ⧸ πA.ker →* A.map (QuotientGroup.mk' N) :=
      QuotientGroup.lift πA.ker ((QuotientGroup.mk' N).subgroupMap A) fun a ha =>
        Subtype.ext (hkerN ha)
    have hf : Function.Surjective f := fun y => by
      obtain ⟨a, ha⟩ := (QuotientGroup.mk' N).subgroupMap_surjective A y
      exact ⟨QuotientGroup.mk' πA.ker a, ha⟩
    have h5 : Spread (Equiv.Perm (Factors T1)) 5 :=
      map (QuotientGroup.kerLift πA) (QuotientGroup.kerLift_injective πA)
        (of_surjective f hf hS2)
    let ε := (Finite.equivFin (Factors T1)).permCongrHom
    exact perm _ hs9 (map ε.toMonoidHom ε.injective h5)

end ChiefAux

end CosetCSP
