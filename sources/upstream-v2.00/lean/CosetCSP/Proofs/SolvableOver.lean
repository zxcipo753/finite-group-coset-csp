/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.ClassicalExtensions
import CosetCSP.Proofs.PhaseASections

/-!
# Solvable extensions of quotients of semilinear groups

Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group of
semilinear permutations of dimension at most `19` all of whose subquotients satisfy
factor-commutativity modulo `O_p`. Then `Γ` is solved at every arity. The automorphism group of a
finite simple quotient of such a group is the case `N = Inn(S)`, by Schreier's conjecture.

Every perfect subgroup of `Γ` lies in `N`. Hence the derived limit of a section of `Γ` is the
image, with solvable kernel, of a group of semilinear permutations, and the properties used by the
one-slot induction pass from the derived limit to the section.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SolvableOverAux

open SpreadAux ChiefAux OneSlotAux FactorAux

/-! ## From the derived limit to the group -/

/-- The socle of the derived limit, taken modulo the solvable radicals, lies in the socle of the
group. -/
theorem socleLift_derivedLimit_le (G : Type) [Group G] [Finite G] :
    (socleLift (derivedLimit G)).map (derivedLimit G).subtype ≤ socleLift G := by
  set D : Subgroup G := derivedLimit G with hD
  have hRD : solvRadical D = (solvRadical G).subgroupOf D := by
    refine le_antisymm ?_ ?_
    · have hn : ((solvRadical D).map D.subtype).Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        let c : D ≃* D := MulAut.conjNormal g
        have hc := solvRadical_map_le c.toMonoidHom c.surjective
        exact ⟨c y, hc ⟨y, hy, rfl⟩, MulAut.conjNormal_apply g y⟩
      have hs : Group.IsSolvable ((solvRadical D).map D.subtype) := by
        have := (text_solvRadical_proved D).1
        exact Group.isSolvable_of_surjective
          (D.subtype.subgroupMap_surjective (solvRadical D))
      intro y hy
      exact (text_solvRadical_proved G).2 _ hn hs ⟨y, hy, rfl⟩
    · have := (text_solvRadical_proved G).1
      have hs : Group.IsSolvable ((solvRadical G).subgroupOf D) := by
        let f : (solvRadical G).subgroupOf D →* solvRadical G :=
          (D.subtype.comp (Subgroup.subtype _)).codRestrict _ fun x => x.2
        have hf : Function.Injective f := fun x y e =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
        exact Group.isSolvable_of_isSolvable_injective hf
      exact (text_solvRadical_proved D).2 _ inferInstance hs
  have hle : solvRadical D ≤ (solvRadical G).comap D.subtype := hRD.le
  let ψ : D ⧸ solvRadical D →* G ⧸ solvRadical G :=
    QuotientGroup.map (solvRadical D) (solvRadical G) D.subtype hle
  have hψ : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical D) x
    refine (QuotientGroup.eq_one_iff d).mpr ?_
    rw [hRD]
    exact (QuotientGroup.eq_one_iff (d : G)).mp hx
  have hQ0 := PhaseAAux.solvRadical_quotient_eq_bot G
  have hrange : ψ.range = derivedLimit (G ⧸ solvRadical G) := by
    have h1 : ψ.range = D.map (rad G) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical D) x
        exact ⟨d, d.2, rfl⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact ⟨QuotientGroup.mk' (solvRadical D) ⟨d, hd⟩, rfl⟩
    rw [h1, hD, LiftAux.map_derivedLimit (rad G) (QuotientGroup.mk'_surjective _)]
  have hsocD : socle (G ⧸ solvRadical G) ≤ ψ.range := by
    rw [hrange]
    exact LiftAux.perfect_le_derivedLimit socle_perfect
  have hsocle : socle (D ⧸ solvRadical D) ≤ (socle (G ⧸ solvRadical G)).comap ψ := by
    refine iSup_le fun ⟨M, hM⟩ => ?_
    obtain ⟨hMn, hM0, hMmin⟩ := hM
    have hmeet : M ⊓ (socle (G ⧸ solvRadical G)).comap ψ ≠ ⊥ := by
      intro h0
      refine hM0 ((Subgroup.eq_bot_iff_forall M).mpr fun m hm => hψ ?_)
      rw [map_one]
      refine SocleStructureAux.eq_one_of_centralizes hQ0 (ψ m) fun s hs => ?_
      obtain ⟨y, rfl⟩ := hsocD hs
      have hn : ((socle (G ⧸ solvRadical G)).comap ψ).Normal := inferInstance
      have hc := Subgroup.commute_of_normal_of_disjoint M _ hMn hn (disjoint_iff.mpr h0)
        m y hm hs
      rw [← map_mul, ← map_mul, hc.eq]
    have : M.Normal := hMn
    rcases hMmin (M ⊓ (socle (G ⧸ solvRadical G)).comap ψ) inferInstance inf_le_left with
      h | h
    · exact absurd h hmeet
    · exact h.ge.trans inf_le_right
  rintro _ ⟨d, hd, rfl⟩
  exact hsocle hd

/-- The outer-socle quotient is solvable if that of the derived limit is. -/
theorem outer_of_derivedLimit (G : Type) [Group G] [Finite G]
    (h : OuterSocleQuotientSolvable (derivedLimit G)) : OuterSocleQuotientSolvable G := by
  have hperf : ⁅(⊤ : Subgroup (derivedLimit G)), (⊤ : Subgroup (derivedLimit G))⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect G)
  have h1 : Group.IsSolvable (derivedLimit G ⧸ socleLift (derivedLimit G)) := h
  have htop : socleLift (derivedLimit G) = ⊤ := by
    have hq : ⁅(⊤ : Subgroup (derivedLimit G ⧸ socleLift (derivedLimit G))),
        (⊤ : Subgroup (derivedLimit G ⧸ socleLift (derivedLimit G)))⁆ = ⊤ := by
      have h2 := congrArg
        (Subgroup.map (QuotientGroup.mk' (socleLift (derivedLimit G)))) hperf
      rwa [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h2
    have : Subsingleton (derivedLimit G ⧸ socleLift (derivedLimit G)) := by
      rw [← not_nontrivial_iff_subsingleton]
      intro hn
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial
        (derivedLimit G ⧸ socleLift (derivedLimit G))).ne hq
    exact QuotientGroup.subgroup_eq_top_of_subsingleton _ this
  have hle : derivedLimit G ≤ socleLift G := fun x hx =>
    socleLift_derivedLimit_le G ⟨⟨x, hx⟩, htop ▸ Subgroup.mem_top _, rfl⟩
  have : Group.IsSolvable (G ⧸ derivedLimit G) := by
    obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
    refine ⟨n, ?_⟩
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedLimit G)), ← hn]
    exact QuotientGroup.map_mk'_self _
  exact Group.isSolvable_of_surjective
    (f := QuotientGroup.map (derivedLimit G) (socleLift G) (MonoidHom.id G) hle)
    (QuotientGroup.map_surjective_of_surjective _ _ _
      (show Function.Surjective (QuotientGroup.mk ∘ (MonoidHom.id G) : G → G ⧸ socleLift G)
        from QuotientGroup.mk_surjective) hle)

/-- A group which embeds into a Phase-A group is Phase A. -/
theorem phaseA_of_injective {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Injective f) (hY : IsPhaseA Y) : IsPhaseA X :=
  phaseA_of_surjective (MonoidHom.ofInjective hf).symm.toMonoidHom
    (MonoidHom.ofInjective hf).symm.surjective (ResidualAux.phaseA_subgroup hY f.range)

/-- A finite group whose derived limit is Phase A is Phase A. -/
theorem phaseA_of_derivedLimit (X : Type) [Group X] [Finite X] (h : IsPhaseA (derivedLimit X)) :
    IsPhaseA X := by
  intro U
  refine outer_of_derivedLimit U ?_
  let f : derivedLimit U →* derivedLimit X :=
    (U.subtype.comp (derivedLimit U).subtype).codRestrict (derivedLimit X) fun x =>
      PGroupAux.derivedLimit_map_le U.subtype ⟨x.1, x.2, rfl⟩
  have hf : Function.Injective f := fun x y e =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  have h1 : IsPhaseA (derivedLimit U) := phaseA_of_injective f hf h
  exact PhaseAAux.outer_of_surjective' (Subgroup.topEquiv (G := derivedLimit U)).toMonoidHom
    (Subgroup.topEquiv (G := derivedLimit U)).surjective (h1 ⊤)

/-- Factor-commutativity modulo `O_p` passes along a surjection with solvable kernel. -/
theorem fc_pCore_of_surjective {M D : Type} [Group M] [Finite M] [Group D] [Finite D]
    (p : ℕ) [Fact p.Prime] (g : M →* D) (hg : Function.Surjective g)
    [Group.IsSolvable g.ker] (h : FactorCommutativity M (pCore p M)) :
    FactorCommutativity D (pCore p D) := by
  intro E hE E' hE' hne
  obtain ⟨j, hj⟩ := ImmunityAux.factor_of_surjective g hg ⟨E, hE⟩
  obtain ⟨j', hj'⟩ := ImmunityAux.factor_of_surjective g hg ⟨E', hE'⟩
  have hjj : j ≠ j' := by
    intro h0
    apply hne
    have h1 : FactorAux.lift (⟨E, hE⟩ : Factors D) = FactorAux.lift ⟨E', hE'⟩ := by
      rw [← hj, ← hj', h0]
    have h3 := congrArg (Subgroup.map (FactorAux.rad D)) h1
    rwa [FactorAux.map_lift, FactorAux.map_lift] at h3
  have hle : ⁅FactorAux.lift j, FactorAux.lift j'⁆ ≤ pCore p M :=
    h j.1 j.2 j'.1 j'.2 fun h0 => hjj (Subtype.ext h0)
  have h1 := Subgroup.map_mono (f := g) hle
  rw [Subgroup.map_commutator, hj, hj'] at h1
  refine h1.trans (CosetCSP.le_core p _ (Subgroup.Normal.map inferInstance _ hg) ?_)
  exact (BlockAux.pCore_isPGroup p).map g

/-- `O_p` of the derived limit is a normal `p`-subgroup of the group. -/
theorem map_pCore_derivedLimit_le (p : ℕ) [Fact p.Prime] (K : Type) [Group K] [Finite K] :
    ((pCore p (derivedLimit K)).map (derivedLimit K).subtype).Normal ∧
      (pCore p (derivedLimit K)).map (derivedLimit K).subtype ≤ pCore p K := by
  have hn : ((pCore p (derivedLimit K)).map (derivedLimit K).subtype).Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h3 : MulAut.conjNormal a y ∈ pCore p (derivedLimit K) :=
      BlockAux.map_pCore_le p (MulAut.conjNormal a : MulAut (derivedLimit K)) ⟨y, hy, rfl⟩
    exact ⟨_, h3, MulAut.conjNormal_apply a y⟩
  exact ⟨hn, CosetCSP.le_core p _ hn ((BlockAux.pCore_isPGroup p).map _)⟩

/-- Factor-commutativity modulo `O_p` passes from the derived limit to the group. -/
theorem fc_of_derivedLimit (p : ℕ) [Fact p.Prime] (K : Type) [Group K] [Finite K]
    (h : FactorCommutativity (derivedLimit K) (pCore p (derivedLimit K))) :
    FactorCommutativity K (pCore p K) := by
  intro E hE E' hE' hne
  obtain ⟨d, hd⟩ := ImmunityAux.factor_of_derived K ⟨E, hE⟩
  obtain ⟨d', hd'⟩ := ImmunityAux.factor_of_derived K ⟨E', hE'⟩
  have hdd : d ≠ d' := by
    intro h0
    apply hne
    have h1 : FactorAux.lift (⟨E, hE⟩ : Factors K) = FactorAux.lift ⟨E', hE'⟩ := by
      rw [← hd, ← hd', h0]
    have h3 := congrArg (Subgroup.map (FactorAux.rad K)) h1
    rwa [FactorAux.map_lift, FactorAux.map_lift] at h3
  have hle : ⁅FactorAux.lift d, FactorAux.lift d'⁆ ≤ pCore p (derivedLimit K) :=
    h d.1 d.2 d'.1 d'.2 fun h0 => hdd (Subtype.ext h0)
  have h1 := Subgroup.map_mono (f := (derivedLimit K).subtype) hle
  rw [Subgroup.map_commutator, hd, hd'] at h1
  exact h1.trans (map_pCore_derivedLimit_le p K).2

/-- Given Schreier's conjecture, a perfect group induces only inner automorphisms on a simple
normal subgroup. -/
theorem inner_of_perfect (hOut : SchreierConjecture) {D : Type} [Group D] [Finite D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (S : Subgroup D) [S.Normal]
    [IsSimpleGroup S] (d : D) : ∃ s : S, ∀ x : S, d * x.1 * d⁻¹ = s.1 * x.1 * s.1⁻¹ := by
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  have : Finite (MulAut S) := Finite.of_injective (fun e : MulAut S => (e : S → S))
    DFunLike.coe_injective
  have hsol : Group.IsSolvable (MulAut S ⧸ I) := hOut S
  set χ : D →* MulAut S ⧸ I := (QuotientGroup.mk' I).comp MulAut.conjNormal with hχ
  have h1 : ⁅χ.range, χ.range⁆ = χ.range := by
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, hD]
  have h2 : χ.range = ⊥ := by
    by_contra hne
    have := hsol
    exact (Group.IsSolvable.commutator_lt_of_ne_bot hne).ne h1
  have h3 : χ d = 1 := Subgroup.mem_bot.mp (h2 ▸ ⟨d, rfl⟩)
  obtain ⟨s, hs⟩ : MulAut.conjNormal (H := S) d ∈ I := (QuotientGroup.eq_one_iff _).mp h3
  refine ⟨s, fun x => ?_⟩
  have h4 := congrArg (fun a : MulAut S => (a x).1) hs
  rw [← MulAut.conjNormal_apply d x]
  exact h4.symm

/-- In a Phase-B group without ten independent perfect subgroups, a non-abelian minimal normal
subgroup with trivial centralizer is a minimal normal subgroup of the derived limit. -/
theorem minimal_in_derivedLimit (hOut : SchreierConjecture) {Q : Type} [Group Q] [Finite Q]
    (T : Subgroup Q) [T.Normal] (hT : IsMinimalNormal T)
    (hna : ¬ ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hC : Subgroup.centralizer (T : Set Q) = ⊥) (hB : ¬ IsPhaseA Q) (h10 : ¬ Spread Q 10) :
    IsMinimalNormal (T.subgroupOf (derivedLimit Q)) := by
  classical
  obtain ⟨hTp, hr, hs⟩ := minimal_data T hT hna
  obtain ⟨hsimp, hgen, hcomm⟩ := factors_data hr hs
  set D : Subgroup Q := derivedLimit Q with hDd
  have hTD : T ≤ D := LiftAux.perfect_le_derivedLimit hTp
  have hDperf : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect Q)
  have hTperf : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ := PermBoundAux.perfect_type hTp
  obtain ⟨σ, hσ⟩ := ResidualAux.factor_action (MulAut.conjNormal (H := T))
  have htr := transitive T hT hna σ hσ
  have hln : ∀ i : Factors T, (FactorAux.lift i).Normal := ResidualAux.lift_normal hgen
  have hcenter : ∀ t : T, (∀ i : Factors T, ∀ x ∈ FactorAux.lift i, t * x = x * t) →
      t = 1 := by
    intro t ht
    have h1 : (⨆ i : Factors T, FactorAux.lift i) ≤ Subgroup.centralizer ({t} : Set T) :=
      iSup_le fun i x hx => Subgroup.mem_centralizer_singleton_iff.mpr (ht i x hx).symm
    rw [hgen] at h1
    have h2 : t ∈ solvRadical T := by
      have hz : t ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun g =>
        Subgroup.mem_centralizer_singleton_iff.mp (h1 (Subgroup.mem_top g))
      have : IsMulCommutative (Subgroup.center T) := inferInstance
      exact (text_solvRadical_proved T).2 _ inferInstance inferInstance hz
    rwa [hr, Subgroup.mem_bot] at h2
  have hDtr : ∀ i j : Factors T, ∃ d ∈ D, σ d i = j := by
    by_cases hfix : ∀ d ∈ D, ∀ i, σ d i = i
    · -- `D` normalizes every factor: then `D = T` and there is only one factor
      have hDT : D ≤ T := by
        intro d hd
        have hin : ∀ i : Factors T, ∃ e ∈ FactorAux.lift i, ∀ x ∈ FactorAux.lift i,
            MulAut.conjNormal (H := T) d x = e * x * e⁻¹ := by
          intro i
          set E : Subgroup Q := (FactorAux.lift i).map T.subtype with hE
          have hED : E ≤ D := (Subgroup.map_subtype_le _).trans hTD
          have hEn : (E.subgroupOf D).Normal := by
            refine ⟨fun x hx g => ?_⟩
            obtain ⟨t, ht, e⟩ := hx
            have h1 : MulAut.conjNormal (H := T) (g : Q) t ∈ FactorAux.lift i := by
              have h2 := hσ (g : Q) i
              rw [hfix g g.2 i] at h2
              exact h2 ▸ ⟨t, ht, rfl⟩
            refine ⟨_, h1, ?_⟩
            change ((MulAut.conjNormal (H := T) (g : Q) t : T) : Q) =
              (g : Q) * (x : Q) * (g : Q)⁻¹
            rw [MulAut.conjNormal_apply, show ((t : T) : Q) = (x : Q) from e]
          let eE : FactorAux.lift i ≃* E.subgroupOf D :=
            ((FactorAux.lift i).equivMapOfInjective T.subtype T.subtype_injective).trans
              (Subgroup.subgroupOfEquivOfLe hED).symm
          have : IsSimpleGroup (FactorAux.lift i) := (hsimp i).1
          have : IsSimpleGroup (E.subgroupOf D) := eE.symm.isSimpleGroup
          obtain ⟨s, hs'⟩ := inner_of_perfect hOut hDperf (E.subgroupOf D) ⟨d, hd⟩
          refine ⟨eE.symm s, (eE.symm s).2, fun x hx => Subtype.ext ?_⟩
          have hv : ∀ y : FactorAux.lift i, (((eE y).1 : D) : Q) = ((y : T) : Q) := fun y =>
            congrArg Subtype.val ((Subgroup.subgroupOfEquivOfLe hED).apply_symm_apply
              ((FactorAux.lift i).equivMapOfInjective T.subtype T.subtype_injective y))
          have hs2 : ((s.1 : D) : Q) = (((eE.symm s : FactorAux.lift i) : T) : Q) := by
            rw [← hv, eE.apply_symm_apply]
          have h3 := congrArg (fun z : D => (z : Q)) (hs' (eE ⟨x, hx⟩))
          change d * (((eE ⟨x, hx⟩).1 : D) : Q) * d⁻¹ =
            ((s.1 : D) : Q) * (((eE ⟨x, hx⟩).1 : D) : Q) * ((s.1 : D) : Q)⁻¹ at h3
          rw [hv, hs2] at h3
          rw [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
          exact h3
        obtain ⟨t, ht⟩ := conj_of_parts (fun i : Factors T => FactorAux.lift i)
          hcomm hgen (MulAut.conjNormal (H := T) d).toMonoidHom hin
        have hmem : (t : Q)⁻¹ * d ∈ Subgroup.centralizer (T : Set Q) := by
          refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
          have h1 := congrArg Subtype.val (ht ⟨x, hx⟩)
          have h2 : d * x * d⁻¹ = (t : Q) * x * (t : Q)⁻¹ := by
            rw [← MulAut.conjNormal_apply (H := T) d ⟨x, hx⟩]
            exact h1
          calc x * ((t : Q)⁻¹ * d) = (t : Q)⁻¹ * ((t : Q) * x * (t : Q)⁻¹) * d := by group
            _ = (t : Q)⁻¹ * (d * x * d⁻¹) * d := by rw [h2]
            _ = (t : Q)⁻¹ * d * x := by group
        rw [hC, Subgroup.mem_bot, inv_mul_eq_one] at hmem
        exact hmem ▸ t.2
      have hex : ∃ i : Factors T, ¬ IsPhaseA (FactorAux.lift i) := by
        by_contra hall
        push Not at hall
        have hTA : IsPhaseA T := by
          refine phaseA_of_factors hOut (fun i : Factors T => FactorAux.lift i)
            (fun i => (hsimp i).1) (fun i h => (hsimp i).2 fun a ha b hb =>
              congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩)) hall
            (fun q hq => hcenter q hq) (1 : T →* Equiv.Perm (Factors T)) (fun q i => ?_) ?_
          · have := hln i
            exact Subgroup.Normal.map_conj_eq _ q
          · have : Subsingleton (1 : T →* Equiv.Perm (Factors T)).range := by
              refine ⟨fun a b => Subtype.ext ?_⟩
              obtain ⟨x, hx⟩ := a.2
              obtain ⟨y, hy⟩ := b.2
              rw [← hx, ← hy]
              rfl
            infer_instance
        refine hB (phaseA_of_derivedLimit Q ?_)
        exact phaseA_of_injective (Subgroup.inclusion hDT)
          (Subgroup.inclusion_injective hDT) hTA
      obtain ⟨i0, hi0⟩ := hex
      intro i j
      by_cases hij : i = j
      · exact ⟨1, one_mem _, by rw [map_one]; exact hij⟩
      exfalso
      obtain ⟨j0, hj0⟩ : ∃ j0 : Factors T, j0 ≠ i0 := by
        by_cases h : i = i0
        · exact ⟨j, fun e => hij (h.trans e.symm)⟩
        · exact ⟨i, h⟩
      have hfive : Spread (FactorAux.lift i0) 5 := by
        have : IsSimpleGroup (FactorAux.lift i0) := (hsimp i0).1
        set S := FactorAux.lift i0 with hS
        have hnaS : ¬ ∀ a ∈ (⊤ : Subgroup S), ∀ b ∈ (⊤ : Subgroup S), a * b = b * a :=
          fun h => (hsimp i0).2 fun a ha b hb =>
            congrArg Subtype.val (h ⟨a, ha⟩ trivial ⟨b, hb⟩ trivial)
        have hmin : IsMinimalNormal (⊤ : Subgroup S) := by
          refine ⟨inferInstance, top_ne_bot, fun M hM _ => hM.eq_bot_or_eq_top⟩
        have hcen : Subgroup.centralizer ((⊤ : Subgroup S) : Set S) = ⊥ := by
          have h1 : Subgroup.centralizer ((⊤ : Subgroup S) : Set S) = Subgroup.center S := by
            rw [Subgroup.coe_top, Subgroup.centralizer_univ]
          rw [h1]
          rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
          · exact h
          · refine absurd (fun a _ b _ => ?_) hnaS
            exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b : b ∈ Subgroup.center S))
              a
        exact SpreadAux.map (⊤ : Subgroup S).subtype (Subgroup.subtype_injective _)
          (spread_of_heavy hOut (⊤ : Subgroup S) hmin hnaS hcen hi0)
      obtain ⟨q, hq⟩ := htr i0 j0
      have hfive' : Spread (FactorAux.lift j0) 5 := by
        let e : FactorAux.lift i0 ≃* FactorAux.lift j0 :=
          ((FactorAux.lift i0).equivMapOfInjective (MulAut.conjNormal q : MulAut T).toMonoidHom
            (MulAut.conjNormal q : MulAut T).injective).trans
            (MulEquiv.subgroupCongr (hq ▸ hσ q i0))
        exact SpreadAux.map e.toMonoidHom e.injective hfive
      have hc : ∀ (a : FactorAux.lift i0) (b : FactorAux.lift j0), Commute (a : T) (b : T) :=
        fun a b => hcomm i0 j0 hj0.symm a a.2 b b.2
      let μ : FactorAux.lift i0 × FactorAux.lift j0 →* T :=
        MonoidHom.noncommCoprod (FactorAux.lift i0).subtype (FactorAux.lift j0).subtype hc
      have hμ : Function.Injective μ := by
        refine (injective_iff_map_eq_one μ).mpr fun x hx => ?_
        have h1 : (x.1 : T) * (x.2 : T) = 1 := hx
        have h2 : (x.1 : T) = (x.2 : T)⁻¹ := eq_inv_of_mul_eq_one_left h1
        have h3 : (x.1 : T) = 1 := by
          refine hcenter _ fun l y hy => ?_
          by_cases hl : l = i0
          · subst hl
            rw [h2]
            exact (hcomm l j0 hj0.symm y hy _ (inv_mem x.2.2)).symm
          · exact hcomm i0 l (Ne.symm hl) _ x.1.2 y hy
        have h4 : (x.2 : T) = 1 := by rw [h3, one_mul] at h1; exact h1
        exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
      exact h10 (SpreadAux.map T.subtype T.subtype_injective
        (SpreadAux.map μ hμ (SpreadAux.prod hfive hfive')))
    · -- `D` moves a factor: every orbit has at least five elements, so there is only one
      push Not at hfix
      obtain ⟨d0, hd0, i0, hmv⟩ := hfix
      have hs9 : Nat.card (Factors T) ≤ 9 := by
        by_contra h
        exact h10 (SpreadAux.map T.subtype T.subtype_injective
          (SpreadAux.of_factors (X := T) (n := 10) (by omega)))
      let : MulAction D (Factors T) := MulAction.compHom (Factors T) (σ.comp D.subtype)
      have h5 : 5 ≤ Nat.card (MulAction.orbit D i0) := by
        by_contra hlt
        have h1 := PermBoundAux.perm_four (α := MulAction.orbit D i0) (by omega) hDperf
          (MulAction.toPermHom D (MulAction.orbit D i0)) ⟨d0, hd0⟩
        have h2 := Equiv.Perm.ext_iff.mp h1 ⟨i0, MulAction.mem_orbit_self i0⟩
        exact hmv (congrArg Subtype.val h2)
      have h5' : ∀ j : Factors T, 5 ≤ Nat.card (MulAction.orbit D j) := by
        intro j
        obtain ⟨q, hq⟩ := htr i0 j
        have hmem : ∀ x : MulAction.orbit D i0, σ q x.1 ∈ MulAction.orbit D j := by
          rintro ⟨x, d, rfl⟩
          have hn : q * (d : Q) * q⁻¹ ∈ D :=
            (inferInstance : (derivedLimit Q).Normal).conj_mem _ d.2 q
          refine ⟨⟨_, hn⟩, ?_⟩
          change σ (q * (d : Q) * q⁻¹) j = σ q (σ (d : Q) i0)
          rw [← hq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
          congr 2
          group
        refine h5.trans (Nat.card_le_card_of_injective
          (fun x => (⟨σ q x.1, hmem x⟩ : MulAction.orbit D j)) fun a b e => ?_)
        exact Subtype.ext ((σ q).injective (congrArg Subtype.val e))
      intro i j
      by_cases hj : j ∈ MulAction.orbit D i
      · obtain ⟨d, hd⟩ := hj
        exact ⟨d, d.2, hd⟩
      exfalso
      have hdis : Disjoint (MulAction.orbit D i) (MulAction.orbit D j) := by
        rcases MulAction.orbit.eq_or_disjoint (G := D) i j with h | h
        · exact absurd (h ▸ MulAction.mem_orbit_self j) hj
        · exact h
      have h1 := Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _)
      have h2 : (MulAction.orbit D i ∪ MulAction.orbit D j).ncard ≤ Nat.card (Factors T) := by
        rw [← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have h3 := h5' i
      have h4 := h5' j
      rw [Nat.card_coe_set_eq] at h3 h4
      omega
  have : (T.subgroupOf D).Normal := inferInstance
  refine ⟨this, fun h => hT.2.1 ?_, fun X hXn hXle => ?_⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have h1 : (⟨x, hTD hx⟩ : D) ∈ T.subgroupOf D := hx
    rw [h, Subgroup.mem_bot] at h1
    exact congrArg Subtype.val h1
  by_cases hX : X = ⊥
  · exact Or.inl hX
  refine Or.inr (le_antisymm hXle ?_)
  set Y : Subgroup T := (X.map D.subtype).subgroupOf T with hY
  have hYn : Y.Normal := by
    refine ⟨fun y hy t => ?_⟩
    obtain ⟨x, hx, e⟩ := hy
    refine ⟨⟨t.1, hTD t.2⟩ * x * ⟨t.1, hTD t.2⟩⁻¹, hXn.conj_mem x hx _, ?_⟩
    change (t : Q) * (x : Q) * (t : Q)⁻¹ = (t : Q) * (y : Q) * (t : Q)⁻¹
    rw [show (x : Q) = (y : Q) from e]
  have hYne : Y ≠ ⊥ := by
    intro h0
    refine hX ((Subgroup.eq_bot_iff_forall X).mpr fun x hx => ?_)
    have h1 : (⟨x.1, hXle hx⟩ : T) ∈ Y := ⟨x, hx, rfl⟩
    rw [h0, Subgroup.mem_bot] at h1
    exact Subtype.ext (congrArg Subtype.val h1 :)
  obtain ⟨⟨y, hy⟩, hy0⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hYne
  have hy1 : y ≠ 1 := fun e => hy0 (Subtype.ext e)
  obtain ⟨i, e, he, hne⟩ : ∃ i : Factors T, ∃ e ∈ FactorAux.lift i, y * e ≠ e * y := by
    by_contra h
    push Not at h
    exact hy1 (hcenter y h)
  have hiY : FactorAux.lift i ≤ Y := by
    have : IsSimpleGroup (FactorAux.lift i) := (hsimp i).1
    have : (Y.subgroupOf (FactorAux.lift i)).Normal := inferInstance
    rcases this.eq_bot_or_eq_top with h | h
    · exfalso
      have hc1 : y * e * y⁻¹ * e⁻¹ ∈ FactorAux.lift i :=
        mul_mem ((hln i).conj_mem e he y) (inv_mem he)
      have hc2 : y * e * y⁻¹ * e⁻¹ ∈ Y := by
        have h1 : e * y⁻¹ * e⁻¹ ∈ Y := hYn.conj_mem _ (inv_mem hy) e
        have h2 : y * e * y⁻¹ * e⁻¹ = y * (e * y⁻¹ * e⁻¹) := by group
        exact h2 ▸ mul_mem hy h1
      have h3 : (⟨_, hc1⟩ : FactorAux.lift i) ∈ Y.subgroupOf (FactorAux.lift i) := hc2
      rw [h, Subgroup.mem_bot] at h3
      have h4 : y * e * y⁻¹ * e⁻¹ = 1 := congrArg Subtype.val h3
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
      exact hne h4
    · exact fun x hx => Subgroup.mem_subgroupOf.mp
        (h ▸ Subgroup.mem_top (⟨x, hx⟩ : FactorAux.lift i))
  have hall : Y = ⊤ := by
    refine top_le_iff.mp (hgen ▸ iSup_le fun j x hx => ?_)
    obtain ⟨d, hd, hdj⟩ := hDtr i j
    have h1 := hσ d i
    rw [hdj] at h1
    obtain ⟨z, hz, rfl⟩ : x ∈ (FactorAux.lift i).map
        (MulAut.conjNormal d : MulAut T).toMonoidHom := h1 ▸ hx
    obtain ⟨w, hw, ew⟩ := hiY hz
    refine ⟨⟨d, hd⟩ * w * ⟨d, hd⟩⁻¹, hXn.conj_mem w hw _, ?_⟩
    change d * (w : Q) * d⁻¹ = ((MulAut.conjNormal (H := T) d z : T) : Q)
    rw [MulAut.conjNormal_apply, show (w : Q) = (z : Q) from ew]
  intro x hx
  have h1 : (⟨x.1, hx⟩ : T) ∈ Y := hall ▸ Subgroup.mem_top _
  obtain ⟨w, hw, ew⟩ := h1
  have h2 : w = x := Subtype.ext ew
  exact h2 ▸ hw

/-- Residual commutativity passes from the derived limit to a group without ten independent
perfect subgroups. -/
theorem residual_of_derivedLimit (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (K : Type)
    [Group K] [Finite K] (h10 : ¬ Spread K 10) (hD : ResidualCommutes p (derivedLimit K)) :
    ResidualCommutes p K := by
  intro A N _ _ hA hmin hna hC hB hsol
  have hAD : A ≤ derivedLimit K := LiftAux.perfect_le_derivedLimit hA
  set D : Subgroup K := derivedLimit K with hDd
  set T : Subgroup (K ⧸ N) := A.map (QuotientGroup.mk' N) with hT
  have hTn : T.Normal := hmin.1
  have hmapD : D.map (QuotientGroup.mk' N) = derivedLimit (K ⧸ N) :=
    PGroupAux.derivedLimit_map_eq (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  let q : D →* derivedLimit (K ⧸ N) := ((QuotientGroup.mk' N).comp D.subtype).codRestrict
    (derivedLimit (K ⧸ N)) fun x => hmapD ▸ ⟨x.1, x.2, rfl⟩
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, e⟩ := hmapD.ge hy
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hker : q.ker = N.subgroupOf D := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (x : K)
  set A' : Subgroup D := A.subgroupOf D with hA'
  set N' : Subgroup D := N.subgroupOf D with hN'
  let e : D ⧸ N' ≃* derivedLimit (K ⧸ N) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq)
  have he : ∀ x : D, ((e (QuotientGroup.mk' N' x) : derivedLimit (K ⧸ N)) : K ⧸ N) =
      QuotientGroup.mk' N (x : K) := fun _ => rfl
  have hmemT : ∀ y ∈ A'.map (QuotientGroup.mk' N'), ((e y : derivedLimit _) : K ⧸ N) ∈ T := by
    rintro _ ⟨a, ha, rfl⟩
    rw [he]
    exact ⟨a, ha, rfl⟩
  have himg : (A'.map (QuotientGroup.mk' N')).map e.toMonoidHom =
      T.subgroupOf (derivedLimit (K ⧸ N)) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hmemT y hy
    · rintro ⟨y, hy⟩ ⟨a, ha, rfl⟩
      refine ⟨QuotientGroup.mk' N' ⟨a, hAD ha⟩, ⟨⟨a, hAD ha⟩, ha, rfl⟩, Subtype.ext ?_⟩
      exact he ⟨a, hAD ha⟩
  have hT10 : ¬ Spread (K ⧸ N) 10 := fun h =>
    h10 (of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) h)
  have hminD := minimal_in_derivedLimit hOut T hmin hna hC hB hT10
  have h1 : ⁅A', A'⁆ = A' := by
    refine Subgroup.map_injective D.subtype_injective ?_
    rw [Subgroup.map_commutator, hA', Subgroup.map_subgroupOf_eq_of_le hAD, hA]
  have h2 : IsMinimalNormal (A'.map (QuotientGroup.mk' N')) := by
    have hn : (A'.map (QuotientGroup.mk' N')).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N')
    refine ⟨hn, fun h => hminD.2.1 ?_, fun M hM hle => ?_⟩
    · rw [← himg, h, Subgroup.map_bot]
    have hMn : (M.map e.toMonoidHom).Normal := Subgroup.Normal.map hM _ e.surjective
    have hinj : Function.Injective e.toMonoidHom := e.injective
    rcases hminD.2.2 _ hMn (himg ▸ Subgroup.map_mono hle) with h | h
    · exact Or.inl ((Subgroup.map_eq_bot_iff_of_injective _ hinj).mp h)
    · exact Or.inr (Subgroup.map_injective hinj (h.trans himg.symm))
  have h3 : ¬ ∀ a ∈ A'.map (QuotientGroup.mk' N'), ∀ b ∈ A'.map (QuotientGroup.mk' N'),
      a * b = b * a := by
    intro h
    refine hna fun a ha b hb => ?_
    have haD : a ∈ derivedLimit (K ⧸ N) := hmapD ▸ Subgroup.map_mono hAD ha
    have hbD : b ∈ derivedLimit (K ⧸ N) := hmapD ▸ Subgroup.map_mono hAD hb
    obtain ⟨x, hx, ex⟩ := himg.ge (show (⟨a, haD⟩ : derivedLimit (K ⧸ N)) ∈
      T.subgroupOf (derivedLimit (K ⧸ N)) from ha)
    obtain ⟨y, hy, ey⟩ := himg.ge (show (⟨b, hbD⟩ : derivedLimit (K ⧸ N)) ∈
      T.subgroupOf (derivedLimit (K ⧸ N)) from hb)
    have h4 := congrArg (fun z => ((e z : derivedLimit (K ⧸ N)) : K ⧸ N)) (h x hx y hy)
    have ex' : e x = ⟨a, haD⟩ := ex
    have ey' : e y = ⟨b, hbD⟩ := ey
    simpa only [map_mul, Subgroup.coe_mul, ex', ey'] using h4
  have h4 : Subgroup.centralizer (A'.map (QuotientGroup.mk' N') : Set (D ⧸ N')) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hmem : ((e x : derivedLimit (K ⧸ N)) : K ⧸ N) ∈
        Subgroup.centralizer (T : Set (K ⧸ N)) := by
      refine Subgroup.mem_centralizer_iff.mpr fun t ht => ?_
      have htD : t ∈ derivedLimit (K ⧸ N) := hmapD ▸ Subgroup.map_mono hAD ht
      obtain ⟨y, hy, ey⟩ := himg.ge (show (⟨t, htD⟩ : derivedLimit (K ⧸ N)) ∈
        T.subgroupOf (derivedLimit (K ⧸ N)) from ht)
      have h5 := congrArg (fun z => ((e z : derivedLimit (K ⧸ N)) : K ⧸ N))
        (Subgroup.mem_centralizer_iff.mp hx y hy)
      have ey' : e y = ⟨t, htD⟩ := ey
      simpa only [map_mul, Subgroup.coe_mul, ey'] using h5
    rw [hC, Subgroup.mem_bot] at hmem
    refine e.injective ?_
    rw [map_one]
    exact Subtype.ext hmem
  have h5 : ¬ IsPhaseA (D ⧸ N') := fun h =>
    hB (phaseA_of_derivedLimit (K ⧸ N)
      (phaseA_of_surjective e.toMonoidHom e.surjective h))
  have h6 : Group.IsSolvable (A' ⊓ N' : Subgroup D) := by
    have := hsol
    let g : (A' ⊓ N' : Subgroup D) →* (A ⊓ N : Subgroup K) :=
      (D.subtype.comp (A' ⊓ N').subtype).codRestrict _ fun x => ⟨x.2.1, x.2.2⟩
    exact Group.isSolvable_of_isSolvable_injective (f := g) fun a b e =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  have hres := hD A' N' h1 h2 h3 h4 h5 h6
  obtain ⟨hZn, hZle⟩ := map_pCore_derivedLimit_le p K
  set Z : Subgroup K := (pCore p D).map D.subtype with hZ
  refine le_trans ?_ hZle
  have hAN : ⁅A ⊓ N, A⁆ ≤ Z := by
    refine Subgroup.commutator_le.mpr fun x hx a ha => ?_
    have h7 : ⁅(⟨a, hAD ha⟩ : D), (⟨x, hAD hx.1⟩ : D)⁆ ∈ pCore p D :=
      hres (Subgroup.commutator_mem_commutator (show (⟨a, hAD ha⟩ : D) ∈ A' from ha)
        (show (⟨x, hAD hx.1⟩ : D) ∈ N' from hx.2))
    refine ⟨_, inv_mem h7, ?_⟩
    change (⁅a, x⁆)⁻¹ = ⁅x, a⁆
    exact commutatorElement_inv a x
  set π := QuotientGroup.mk' Z with hπ
  have h8 : ⁅⁅A.map π, N.map π⁆, A.map π⁆ = ⊥ := by
    have h9 : ⁅A.map π, N.map π⁆ ≤ (A ⊓ N).map π := by
      rw [← Subgroup.map_commutator]
      exact Subgroup.map_mono (Subgroup.commutator_le_inf A N)
    refine le_bot_iff.mp ((Subgroup.commutator_mono h9 le_rfl).trans ?_)
    rw [← Subgroup.map_commutator]
    refine (Subgroup.map_mono hAN).trans (le_of_eq ?_)
    exact QuotientGroup.map_mk'_self Z
  have h9 : ⁅⁅N.map π, A.map π⁆, A.map π⁆ = ⊥ := by
    rwa [Subgroup.commutator_comm (N.map π) (A.map π)]
  have h11 := Subgroup.commutator_commutator_eq_bot_of_rotate h8 h9
  rw [← Subgroup.map_commutator A A, hA, ← Subgroup.map_commutator,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h11
  exact h11

/-! ## The theorem -/

/-- A solvable extension of a quotient of `A`: the derived limit of any quotient `K` of a
subgroup is the image of a subgroup of `A` with solvable kernel. -/
theorem exists_cover {Γ A K : Type} [Group Γ] [Finite Γ] [Group A] [Finite A] [Group K]
    [Finite K] (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (f : A →* N)
    (hf : Function.Surjective f) (H : Subgroup Γ) (ψ : H →* K) (hψ : Function.Surjective ψ) :
    ∃ (M : Subgroup A) (g : M →* derivedLimit K), Function.Surjective g ∧
      Group.IsSolvable g.ker := by
  set T : Subgroup K := (N.subgroupOf H).map ψ with hT
  have : T.Normal := Subgroup.Normal.map inferInstance _ hψ
  have hKT : Group.IsSolvable (K ⧸ T) := by
    let q : H →* Γ ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    have hker : q.ker = N.subgroupOf H := by
      ext x
      exact QuotientGroup.eq_one_iff (x : Γ)
    have h1 : Group.IsSolvable (H ⧸ N.subgroupOf H) := by
      have := hq
      have h2 : Group.IsSolvable (H ⧸ q.ker) :=
        Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective q)
      let e : H ⧸ q.ker ≃* H ⧸ N.subgroupOf H := QuotientGroup.quotientMulEquivOfEq hker
      exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    have := h1
    exact Group.isSolvable_of_surjective
      (f := QuotientGroup.map (N.subgroupOf H) T ψ (Subgroup.le_comap_map ψ _))
      (QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp hψ) (Subgroup.le_comap_map ψ _))
  have hDT : derivedLimit K ≤ T := by
    obtain ⟨n, hn⟩ := hKT
    refine (iInf_le _ n).trans fun x hx => (QuotientGroup.eq_one_iff x).mp ?_
    have h1 : QuotientGroup.mk' T x ∈ derivedSeries (K ⧸ T) n :=
      map_derivedSeries_le_derivedSeries (QuotientGroup.mk' T) n ⟨x, hx, rfl⟩
    rw [hn, Subgroup.mem_bot] at h1
    exact h1
  set A0 : Subgroup A := (H.subgroupOf N).comap f with hA0
  let φ : A0 →* K := ψ.comp
    ((N.subtype.comp (f.comp A0.subtype)).codRestrict H fun a => a.2)
  have hrange : derivedLimit K ≤ φ.range := by
    refine hDT.trans ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨a, ha⟩ := hf ⟨(h : Γ), hh⟩
    have haH : a ∈ A0 := by
      change ((f a : N) : Γ) ∈ H
      rw [ha]
      exact h.2
    refine ⟨⟨a, haH⟩, congrArg ψ (Subtype.ext ?_)⟩
    change ((f a : N) : Γ) = (h : Γ)
    rw [ha]
  set W : Subgroup A0 := (derivedLimit K).comap φ with hW
  let π : W →* derivedLimit K := (φ.comp W.subtype).codRestrict (derivedLimit K) fun x => x.2
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := hrange hy
    exact ⟨⟨a, hy⟩, rfl⟩
  have hDperf : ⁅(⊤ : Subgroup (derivedLimit K)), (⊤ : Subgroup (derivedLimit K))⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect K)
  obtain ⟨M₀, -, hsurj, hsolv⟩ := ImmunityAux.exists_perfect_cover π hπ hDperf
  let inc : W →* A := A0.subtype.comp W.subtype
  have hinc : Function.Injective inc := A0.subtype_injective.comp W.subtype_injective
  set M : Subgroup A := M₀.map inc with hM
  let eM : M₀ ≃* M := M₀.equivMapOfInjective inc hinc
  let g : M →* derivedLimit K := (π.comp M₀.subtype).comp eM.symm.toMonoidHom
  refine ⟨M, g, hsurj.comp eM.symm.surjective, ?_⟩
  have := hsolv
  let j : g.ker →* (π.comp M₀.subtype).ker :=
    (eM.symm.toMonoidHom.comp g.ker.subtype).codRestrict _ fun x => x.2
  have hj : Function.Injective j := fun x y e =>
    Subtype.ext (eM.symm.injective (congrArg Subtype.val e))
  exact Group.isSolvable_of_isSolvable_injective hj

/-- Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
`A` of semilinear permutations of dimension at most `19` all of whose subquotients satisfy
factor-commutativity modulo `O_p`. Then `Γ` is solved at every arity. -/
theorem solves_solvable_over (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (Γ : Type) [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (L : Subgroup A) (W : Subgroup L) [W.Normal],
      FactorCommutativity (L ⧸ W) (pCore p (L ⧸ W)))
    (f : A →* N) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k := by
  have hfcA : ∀ L : Subgroup A, FactorCommutativity L (pCore p L) := fun L =>
    ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot (hfc L ⊥)
  -- what the induction uses, for every section of `Γ`
  have key : ∀ (H : Subgroup Γ) (W : Subgroup H) [W.Normal], ¬ Spread (H ⧸ W) 10 ∧
      ResidualCommutes p (H ⧸ W) ∧ FactorCommutativity (H ⧸ W) (pCore p (H ⧸ W)) := by
    intro H W _
    obtain ⟨M, g, hg, hk⟩ := exists_cover N hq f hf H (QuotientGroup.mk' W)
      (QuotientGroup.mk'_surjective W)
    have hD10 : ¬ Spread (derivedLimit (H ⧸ W)) 10 := fun h => by
      have := semilinear p d (Or.inl hd) (φ.comp M.subtype) (hφ.comp M.subtype_injective)
        (fun a => hsl _) (of_surjective g hg h)
      omega
    have h10 : ¬ Spread (H ⧸ W) 10 := by
      rintro ⟨J, h1, h2, h3, h4⟩
      exact hD10 (of_family _ J (fun i => LiftAux.perfect_le_derivedLimit (h1 i)) h1 h2 h3 h4)
    have hfcM : ∀ L : Subgroup M, FactorCommutativity L (pCore p L) := fun L =>
      ImmunityAux.factorCommutativity_of_equiv p
        (L.equivMapOfInjective M.subtype M.subtype_injective).symm (hfcA _)
    refine ⟨h10, residual_of_derivedLimit hOut p _ h10 (residual_of_semilinear hOut p d hd
      (φ.comp M.subtype) (hφ.comp M.subtype_injective) (fun a => hsl _) (fun L _ _ => hfcM L)
      g hg hk),
      fc_of_derivedLimit p _ ?_⟩
    have := hk
    exact fc_pCore_of_surjective p g hg (hfcA M)
  exact solves_pExt_of hOut p Γ (fun H W _ => (key H W).1) (fun H W _ => (key H W).2.1)
    (fun H W _ => (key H W).2.2) Γ ⊥ IsPGroup.of_bot ⟨QuotientGroup.quotientBot⟩ r hr

/-- `Aut(S)` for a finite simple quotient `S` of a group of semilinear permutations of dimension
at most `19` with factor-commutativity in all its subquotients, given Schreier's conjecture. -/
theorem solves_aut (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (L : Subgroup A) (W : Subgroup L) [W.Normal],
      FactorCommutativity (L ⧸ W) (pCore p (L ⧸ W)))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (MulAut S) := Finite.of_injective (fun e : MulAut S => (e : S → S))
    DFunLike.coe_injective
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  let g : A →* I := (MulAut.conj : S →* MulAut S).rangeRestrict.comp f
  have hg : Function.Surjective g :=
    (MulAut.conj : S →* MulAut S).rangeRestrict_surjective.comp hf
  exact solves_solvable_over hOut p d hd (MulAut S) I (hOut S) A φ hφ hsl hfc g hg r hr

/-- `Aut(S)` for a finite simple quotient of a group of semilinear permutations of dimension at
most `15`, or at most `19` in characteristic `2`. -/
theorem solves_aut_semilinear (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 19)) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semilinearGroup F (Fin d → F)))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp A.subtype_injective
  exact solves_aut hOut p d (by omega) S A φ hφ (fun a => a.1.2)
    (fun L W _ => fc_semilinear p d (by omega) (φ.comp L.subtype)
      (hφ.comp L.subtype_injective) (fun a => a.1.1.2) W) f hf r hr

/-- The special linear group acts on `F^n` by linear maps. -/
def slAction (F : Type) [Field F] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) F →* Equiv.Perm (Fin n → F) :=
  { toFun := fun g =>
      { toFun := fun v => g.1.mulVec v
        invFun := fun v => (g⁻¹).1.mulVec v
        left_inv := fun v => by
          change (g⁻¹).1.mulVec (g.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
        right_inv := fun v => by
          change g.1.mulVec ((g⁻¹).1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] }
    map_one' := Equiv.ext fun v => Matrix.one_mulVec v
    map_mul' := fun a b => Equiv.ext fun v => (Matrix.mulVec_mulVec v a.1 b.1).symm }

theorem slAction_injective (F : Type) [Field F] (n : ℕ) :
    Function.Injective (slAction F n) := by
  intro a b h
  refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
  have h1 : a.1.mulVec v = b.1.mulVec v := Equiv.ext_iff.mp h v
  simpa only [Matrix.toLin'_apply] using h1

theorem slAction_semilinear (F : Type) [Field F] (n : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin n) F) :
    slAction F n g ∈ semilinearGroup F (Fin n → F) :=
  ⟨fun x y => Matrix.mulVec_add g.1 x y, RingEquiv.refl F,
    fun a v => Matrix.mulVec_smul g.1 a v⟩

/-- `Aut(PSL_n(F))` is solved, for `n ≤ 15` (or `n ≤ 19` in characteristic `2`) whenever
`PSL_n(F)` is simple. -/
theorem solves_aut_psl (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F] (n : ℕ)
    (hn : n ≤ 15 ∨ (ringChar F = 2 ∧ n ≤ 19))
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) F)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin n) F))) r k := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Finite (Matrix.ProjectiveSpecialLinearGroup (Fin n) F) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)))
  have hψ := slAction_injective F n
  have hsl := slAction_semilinear F n
  exact solves_aut hOut (ringChar F) n (by omega) _ _ (slAction F n) hψ hsl
    (fun L W _ => fc_semilinear (ringChar F) n (by omega) ((slAction F n).comp L.subtype)
      (hψ.comp L.subtype_injective) (fun a => hsl _) W)
    (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)))
    (QuotientGroup.mk'_surjective _) r hr

/-- `Aut(S)` for a finite simple quotient of a group of semisimilarities of a non-degenerate
alternating form in dimension `16`, every characteristic. -/
theorem solves_aut_symplectic16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Finite F] [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : B.Nondegenerate) (halt : B.IsAlt) (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (symplecticSemisimilarityGroup B)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (symplecticSemisimilarityGroup B) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin 16 → F) :=
    (symplecticSemisimilarityGroup B).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (symplecticSemisimilarityGroup B).subtype_injective.comp A.subtype_injective
  exact solves_aut hOut p 16 (by omega) S A φ hφ
    (fun a => symplecticSemisimilarity_le_semilinear B a.1.2)
    (fun L W _ => fc_symplectic16 p B hB halt A L W) f hf r hr

/-- `Aut(S)` for a finite simple quotient of a group of semisimilarities of a quadratic form of
minus type in dimension `16`, every characteristic. -/
theorem solves_aut_orthogonal16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (semisimilarityGroup Q)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin 16 → F) := (semisimilarityGroup Q).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp A.subtype_injective
  exact solves_aut hOut p 16 (by omega) S A φ hφ
    (fun a => semisimilarity_le_semilinear Q a.1.2)
    (fun L W _ => fc_orthogonal16 p Q hQ hminus A L W) f hf r hr

end SolvableOverAux

end CosetCSP
