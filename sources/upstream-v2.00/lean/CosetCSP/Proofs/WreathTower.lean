/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.PhaseARadical
import CosetCSP.Proofs.SemisimpleLift
import CosetCSP.Proofs.ClassInduction

/-!
# Solvable-top wreath towers

`cor_4_8_2_proved`: let every perfect subgroup `L` of the finite Phase-A group `G` satisfy factor
commutativity modulo `O_r₀(L)`. Then so does every quotient `K` of every subgroup of a wreath
product of `G` by a solvable permutation group, and all these quotients are Phase A. As `O_r₀(K)`
centralizes every minimal normal elementary abelian subgroup, the subquotients of the wreath
product can be adjoined one at a time, in the order of their size.
-/

open scoped commutatorElement

namespace CosetCSP

namespace TowerAux

open PhaseAAux SocleStructureAux LiftAux FactorAux ClassInductionAux SectionInductionAux
  RadicalAux

/-! ## Phase A under a solvable top -/

theorem isMinimalNormal_map {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {D : Subgroup X}
    (h : IsMinimalNormal D) : IsMinimalNormal (D.map e.toMonoidHom) := by
  obtain ⟨hn, hne, hmin⟩ := h
  refine ⟨hn.map _ e.surjective, fun hb => hne
    ((Subgroup.map_eq_bot_iff_of_injective D (f := e.toMonoidHom) e.injective).mp hb),
    fun N hN hle => ?_⟩
  have hle' : N.comap e.toMonoidHom ≤ D := by
    intro x hx
    obtain ⟨d, hd, h⟩ := hle hx
    rwa [← e.injective h]
  have hmap : (N.comap e.toMonoidHom).map e.toMonoidHom = N :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective N
  rcases hmin _ (hN.comap _) hle' with h | h
  · exact Or.inl (by rw [← hmap, h, Subgroup.map_bot])
  · exact Or.inr (by rw [← hmap, h])

theorem socle_map_le {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    (socle X).map e.toMonoidHom ≤ socle Y := by
  unfold socle
  rw [Subgroup.map_iSup]
  exact iSup_le fun D => le_iSup (fun N : {N : Subgroup Y // IsMinimalNormal N} => N.1)
    ⟨_, isMinimalNormal_map e D.2⟩

theorem socleGen_of_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (h : SocleGen X) :
    SocleGen Y := by
  constructor
  · refine top_le_iff.mp fun y _ => ?_
    have h1 : e.symm y ∈ (⨆ D : {D : Subgroup X // IsMinimalNormal D}, D.1) :=
      h.iSup_eq_top ▸ Subgroup.mem_top _
    have h2 : (⨆ D : {D : Subgroup X // IsMinimalNormal D}, D.1).map e.toMonoidHom ≤
        ⨆ D : {D : Subgroup Y // IsMinimalNormal D}, D.1 := by
      rw [Subgroup.map_iSup]
      exact iSup_le fun D => le_iSup (fun N : {N : Subgroup Y // IsMinimalNormal N} => N.1)
        ⟨_, isMinimalNormal_map e D.2⟩
    exact h2 ⟨_, h1, e.apply_symm_apply y⟩
  · intro D hD hab
    refine h.nonab _ (isMinimalNormal_map e.symm hD) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hab a ha b hb]

/-- A finite group with a normal subgroup of solvable quotient and solvable outer-socle quotient
has a solvable outer-socle quotient. -/
theorem outer_of_solvable_quotient {U : Type} [Group U] [Finite U] (V : Subgroup U) [V.Normal]
    (hq : Group.IsSolvable (U ⧸ V)) (hV : OuterSocleQuotientSolvable V) :
    OuterSocleQuotientSolvable U := by
  set q := QuotientGroup.mk' (solvRadical U) with hqdef
  set f : V →* U ⧸ solvRadical U := q.comp V.subtype with hf
  -- the radical of `V` is the intersection with the radical of `U`
  have hradn : ((solvRadical V).map V.subtype).Normal := by
    refine ⟨fun n hn u => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hn
    set c : V ≃* V := MulAut.conjNormal u with hc
    have hmap : (solvRadical V).map c.toMonoidHom ≤ solvRadical V :=
      solvRadical_map_le c.toMonoidHom c.surjective
    refine ⟨c v, hmap ⟨v, hv, rfl⟩, ?_⟩
    exact MulAut.conjNormal_apply u v
  have hker : solvRadical V = f.ker := by
    refine le_antisymm (fun v hv => ?_) ?_
    · have hs : Group.IsSolvable ((solvRadical V).map V.subtype) := by
        have := (text_solvRadical_proved V).1
        exact Group.isSolvable_of_surjective
          (f := V.subtype.subgroupMap (solvRadical V))
          (V.subtype.subgroupMap_surjective _)
      exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr
        (le_solvRadical _ hradn hs ⟨v, hv, rfl⟩))
    · refine le_solvRadical _ inferInstance ?_
      have := (text_solvRadical_proved U).1
      have hmem : ∀ v : f.ker, ((v.1 : V) : U) ∈ solvRadical U := fun v =>
        (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp v.2)
      exact solvable_of_solvable_injective
        (f := (V.subtype.comp f.ker.subtype).codRestrict (solvRadical U) hmem)
        fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  set fb : V ⧸ solvRadical V →* U ⧸ solvRadical U :=
    QuotientGroup.lift (solvRadical V) f hker.le with hfb
  have hinj : Function.Injective fb := by
    refine (injective_iff_map_eq_one fb).mpr fun y hy => ?_
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical V) y
    refine (QuotientGroup.eq_one_iff v).mpr ?_
    rw [hker]
    exact hy
  set S := socle (V ⧸ solvRadical V) with hS
  set T := S.map fb with hT
  have hSgen : SocleGen S :=
    socleGen_socle (nonab_of_solvRadical_eq_bot (solvRadical_quotient_eq_bot V))
  have hTgen : SocleGen T := socleGen_of_equiv (S.equivMapOfInjective fb hinj) hSgen
  have hTn : T.Normal := by
    refine ⟨fun t ht g => ?_⟩
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical U) g
    set c : V ≃* V := MulAut.conjNormal u with hc
    have hrad : (solvRadical V).map c.toMonoidHom = solvRadical V := by
      refine le_antisymm (solvRadical_map_le c.toMonoidHom c.surjective) fun x hx => ?_
      exact ⟨c.symm x, solvRadical_map_le c.symm.toMonoidHom c.symm.surjective ⟨x, hx, rfl⟩,
        c.apply_symm_apply x⟩
    set cb : V ⧸ solvRadical V ≃* V ⧸ solvRadical V :=
      QuotientGroup.congr _ _ c hrad with hcb
    refine ⟨cb s, socle_map_le cb ⟨s, hs, rfl⟩, ?_⟩
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical V) s
    change q ((c v : V) : U) = q u * q (v : U) * (q u)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg q (MulAut.conjNormal_apply u v)
  have hTle : T ≤ socle (U ⧸ solvRadical U) := le_socle_of_socleGen T hTgen
  have hsl : socleLift V ≤ (socleLift U).comap V.subtype := fun v hv =>
    hTle ⟨QuotientGroup.mk' (solvRadical V) v, hv, rfl⟩
  -- the quotient by the socle lift is an extension of solvable groups
  set p := QuotientGroup.mk' (socleLift U) with hp
  have h1 : Group.IsSolvable (V ⧸ socleLift V) := hV
  let a : V ⧸ socleLift V →* U ⧸ socleLift U :=
    QuotientGroup.map (socleLift V) (socleLift U) V.subtype hsl
  set W : Subgroup (U ⧸ socleLift U) := V.map p with hW
  have : W.Normal := (inferInstance : V.Normal).map p (QuotientGroup.mk'_surjective _)
  have h2 : Group.IsSolvable ((U ⧸ socleLift U) ⧸ W) := by
    have hle : V ≤ ((QuotientGroup.mk' W).comp p).ker := fun v hv =>
      MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr ⟨v, hv, rfl⟩)
    exact Group.isSolvable_of_surjective
      (f := QuotientGroup.lift V ((QuotientGroup.mk' W).comp p) hle)
      (QuotientGroup.lift_surjective_of_surjective V ((QuotientGroup.mk' W).comp p)
        (show Function.Surjective ((QuotientGroup.mk' W).comp p) from
          (QuotientGroup.mk'_surjective W).comp
            (QuotientGroup.mk'_surjective (socleLift U))) hle)
  refine solvable_of_ker_le_range a (QuotientGroup.mk' W) ?_
  rw [QuotientGroup.ker_mk']
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨QuotientGroup.mk' (socleLift V) ⟨v, hv⟩, rfl⟩

/-! ## The wreath product -/

section Tower

variable {G : Type} [Group G] [Finite G] {Ω : Type} [Finite Ω] (Q : Subgroup (Equiv.Perm Ω))

instance : Finite (Wreath G Q) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem phaseA_wreath (hA : IsPhaseA G) (hQ : Group.IsSolvable Q) : IsPhaseA (Wreath G Q) := by
  intro U
  let ρ : U →* Q := SemidirectProduct.rightHom.comp U.subtype
  have hq : Group.IsSolvable (U ⧸ ρ.ker) :=
    solvable_of_solvable_injective (f := QuotientGroup.kerLift ρ) (QuotientGroup.kerLift_injective ρ)
  have hr : ∀ v : ρ.ker, (v.1.1 : Wreath G Q).right = 1 := fun v => MonoidHom.mem_ker.mp v.2
  let φ : ρ.ker →* (Ω → G) :=
    MonoidHom.mk' (fun v => (v.1.1 : Wreath G Q).left) fun a b => by
      change ((a.1.1 : Wreath G Q) * (b.1.1 : Wreath G Q)).left = _
      rw [SemidirectProduct.mul_left, hr a, map_one]
      rfl
  have hinj : Function.Injective φ := fun a b h =>
    Subtype.ext (Subtype.ext (SemidirectProduct.ext h ((hr a).trans (hr b).symm)))
  let e := MonoidHom.ofInjective hinj
  exact outer_of_solvable_quotient ρ.ker hq (outer_of_surjective' e.symm.toMonoidHom
    e.symm.surjective (outer_of_pi (fun _ : Ω => G) (fun _ => hA) φ.range))

/-- A perfect normal subgroup which is simple modulo a solvable normal subgroup maps onto the
trivial group or onto the lift of a factor. -/
theorem map_perfect_normal {M L : Type} [Group M] [Finite M] [Group L] [Finite L] (f : M →* L)
    (hf : Function.Surjective f) (J S : Subgroup M) [J.Normal] [S.Normal]
    (hJ : ⁅J, J⁆ = J) (hS : Group.IsSolvable S)
    (hdich : ∀ W ≤ J, (∀ a ∈ J, ∀ w ∈ W, a * w * a⁻¹ ∈ W) → J ≤ W ∨ W ≤ S)
    {E0 : Type} [Group E0] [IsSimpleGroup E0] (ψ : J →* E0) (hψ : Function.Surjective ψ)
    (hψk : ∀ x : J, ψ x = 1 ↔ (x : M) ∈ S) :
    J.map f = ⊥ ∨ ∃ e : Factors L, J.map f = lift e := by
  have hperf : ⁅J.map f, J.map f⁆ = J.map f := map_perfect hJ f
  have hrad := (text_solvRadical_proved L).1
  by_cases h : J.map f ≤ solvRadical L
  · left
    have : Group.IsSolvable (J.map f) :=
      solvable_of_solvable_injective (f := Subgroup.inclusion h)
        (Subgroup.inclusion_injective h)
    exact eq_bot_of_perfect_solvable hperf
  right
  set W : Subgroup M := J ⊓ (solvRadical L).comap f with hW
  have hWS : W ≤ S := by
    refine (hdich W inf_le_left fun a ha w hw => ?_).resolve_left fun hle => h ?_
    · exact (inferInstance : W.Normal).conj_mem w hw a
    · exact Subgroup.map_le_iff_le_comap.mpr (hle.trans inf_le_right)
  have hSW : J ⊓ S ≤ W := by
    refine le_inf inf_le_left (Subgroup.map_le_iff_le_comap.mp ?_)
    refine le_solvRadical _ ((inferInstance : (J ⊓ S).Normal).map f hf) ?_
    have : Group.IsSolvable (J ⊓ S : Subgroup M) :=
      solvable_of_solvable_injective (f := Subgroup.inclusion (inf_le_right : J ⊓ S ≤ S))
        (Subgroup.inclusion_injective _)
    exact Group.isSolvable_of_surjective (f := f.subgroupMap (J ⊓ S))
      (f.subgroupMap_surjective _)
  set q := QuotientGroup.mk' (solvRadical L) with hq
  set E : Subgroup (L ⧸ solvRadical L) := (J.map f).map q with hE
  have hEn : E.Normal :=
    ((inferInstance : J.Normal).map f hf).map q (QuotientGroup.mk'_surjective _)
  let χ : J →* E := ((q.comp f).comp J.subtype).codRestrict E fun x =>
    ⟨f x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
  have hχ : Function.Surjective χ := by
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : χ.ker = ψ.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hψk]
    constructor
    · intro hx
      have h1 : q (f x.1) = 1 := congrArg Subtype.val hx
      exact hWS (Subgroup.mem_inf.mpr ⟨x.2, (QuotientGroup.eq_one_iff (f x.1)).mp h1⟩)
    · intro hx
      refine Subtype.ext ((QuotientGroup.eq_one_iff _).mpr ?_)
      exact (hSW ⟨x.2, hx⟩).2
  let iso : E ≃* E0 :=
    (QuotientGroup.quotientKerEquivOfSurjective χ hχ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hk).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ))
  have hsimple : IsSimpleGroup E := iso.isSimpleGroup
  have hmin : IsMinimalNormal E := by
    refine ⟨hEn, (Subgroup.nontrivial_iff_ne_bot E).mp inferInstance, fun N hN hle => ?_⟩
    rcases bot_or_top hsimple (N.subgroupOf E) (hN.subgroupOf E) with h | h
    · refine Or.inl ((Subgroup.eq_bot_iff_forall N).mpr fun x hx => ?_)
      have h1 : (⟨x, hle hx⟩ : E) ∈ N.subgroupOf E := hx
      rw [h, Subgroup.mem_bot] at h1
      exact congrArg Subtype.val h1
    · refine Or.inr (le_antisymm hle fun x hx => ?_)
      have h1 : (⟨x, hx⟩ : E) ∈ N.subgroupOf E := h ▸ Subgroup.mem_top _
      exact h1
  have hmem : E ∈ socleFactors (L ⧸ solvRadical L) :=
    ⟨le_iSup (fun N : {N : Subgroup (L ⧸ solvRadical L) // IsMinimalNormal N} => N.1)
      ⟨E, hmin⟩, fun s _ e he => hEn.conj_mem e he s, hsimple⟩
  refine ⟨⟨E, hmem⟩, le_antisymm (le_lift hperf (Subgroup.map_le_iff_le_comap.mp le_rfl)) ?_⟩
  have : (J.map f).Normal := (inferInstance : J.Normal).map f hf
  refine perfect_le_of_le_sup (F := J.map f) hrad (lift_perfect (G := L) ⟨E, hmem⟩)
    fun x hx => ?_
  have h1 : q x ∈ E := lift_le_comap (G := L) ⟨E, hmem⟩ hx
  obtain ⟨y, hy, e⟩ := h1
  have h2 : y⁻¹ * x ∈ solvRadical L := QuotientGroup.eq.mp e
  rw [← mul_inv_cancel_left y x]
  exact Subgroup.mul_mem_sup hy h2

/-- Every quotient of every subgroup of the wreath product satisfies factor commutativity modulo
its `r₀`-core. -/
theorem fc_subquotient (hA : IsPhaseA G) (r₀ : ℕ) [Fact r₀.Prime]
    (hfc : ∀ L : Subgroup G, ⁅L, L⁆ = L → FactorCommutativity L (pCore r₀ L))
    (hQ : Group.IsSolvable Q) (H : Subgroup (Wreath G Q)) {K : Type} [Group K] [Finite K]
    (g : H →* K) (hg : Function.Surjective g) : FactorCommutativity K (pCore r₀ K) := by
  intro E hE E' hE' hne
  have hHA : IsPhaseA H := text_phaseA_subgroup_proved _ (phaseA_wreath Q hA hQ) H
  obtain ⟨j, hj⟩ := exists_map_lift g hg hHA ⟨E, hE⟩
  obtain ⟨j', hj'⟩ := exists_map_lift g hg hHA ⟨E', hE'⟩
  have hjj : j ≠ j' := by
    intro h
    have e : lift (G := K) ⟨E, hE⟩ = lift (G := K) ⟨E', hE'⟩ := by rw [← hj, ← hj', h]
    exact hne ((map_lift (G := K) ⟨E, hE⟩).symm.trans
      ((congrArg (fun P : Subgroup K => P.map (rad K)) e).trans
        (map_lift (G := K) ⟨E', hE'⟩)))
  change ⁅lift (G := K) ⟨E, hE⟩, lift (G := K) ⟨E', hE'⟩⁆ ≤ pCore r₀ K
  rw [← hj, ← hj', ← Subgroup.map_commutator]
  set M : Subgroup H := derivedLimit H with hM
  -- the derived limit lies in the base group
  have hbase : ∀ m : M, (m.1.1 : Wreath G Q).right = 1 := by
    intro m
    set ρ : H →* Q := SemidirectProduct.rightHom.comp H.subtype with hρ
    have h1 : M.map ρ ≤ derivedLimit Q := perfect_le_derivedLimit
      (map_perfect (derivedLimit_perfect H) ρ)
    have h2 : derivedLimit Q = ⊥ := eq_bot_of_perfect_solvable (derivedLimit_perfect Q)
    have h3 : ρ m.1 ∈ M.map ρ := ⟨m.1, m.2, rfl⟩
    exact (Subgroup.mem_bot.mp (h2 ▸ h1 h3) :)
  let π : Ω → (M →* G) := fun ω =>
    MonoidHom.mk' (fun m => (m.1.1 : Wreath G Q).left ω) fun a b => by
      change ((a.1.1 : Wreath G Q) * (b.1.1 : Wreath G Q)).left ω = _
      rw [SemidirectProduct.mul_left, hbase a, map_one]
      rfl
  have hMp : ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ := by
    refine Subgroup.map_injective M.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact derivedLimit_perfect H
  have hLp : ∀ ω, ⁅(π ω).range, (π ω).range⁆ = (π ω).range := fun ω => by
    rw [MonoidHom.range_eq_map]
    exact map_perfect hMp (π ω)
  have hlM : ∀ i : Factors H, lift i ≤ M := fun i => perfect_le_derivedLimit (lift_perfect i)
  have hJn : ∀ i : Factors H, ((lift i).subgroupOf M).Normal := fun i =>
    ⟨fun x hx m => conj_mem_lift
      (act_of_mem_socleLift (derivedLimit_le_socleLift hHA m.2) i) hx⟩
  have hJp : ∀ i : Factors H,
      ⁅(lift i).subgroupOf M, (lift i).subgroupOf M⁆ = (lift i).subgroupOf M := fun i => by
    refine Subgroup.map_injective M.subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hlM i),
      lift_perfect]
  set S : Subgroup M := (solvRadical H).subgroupOf M with hSdef
  have hSs : Group.IsSolvable S := by
    have := (text_solvRadical_proved H).1
    exact solvable_of_solvable_injective
      (f := (M.subtype.comp S.subtype).codRestrict (solvRadical H) fun a => a.2)
      (fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)))
  have himg : ∀ (ω : Ω) (i : Factors H),
      ((lift i).subgroupOf M).map (π ω).rangeRestrict = ⊥ ∨
        ∃ e : Factors (π ω).range,
          ((lift i).subgroupOf M).map (π ω).rangeRestrict = lift e := by
    intro ω i
    have := hJn i
    have : IsSimpleGroup i.1 := i.2.2.2
    let ψ : (lift i).subgroupOf M →* i.1 :=
      (((rad H).comp M.subtype).comp ((lift i).subgroupOf M).subtype).codRestrict i.1
        fun x => lift_le_comap i x.2
    refine map_perfect_normal (π ω).rangeRestrict (π ω).rangeRestrict_surjective _ S (hJp i)
      hSs (fun W hW hWn => ?_) ψ (fun y => ?_) (fun x => ?_)
    · have hW' : W.map M.subtype ≤ lift i := by
        rintro _ ⟨w, hw, rfl⟩
        exact hW hw
      rcases lift_le_or_le_radical i hW' (fun a ha w hw => by
        obtain ⟨w0, hw0, rfl⟩ := hw
        exact ⟨⟨a, hlM i ha⟩ * w0 * (⟨a, hlM i ha⟩ : M)⁻¹,
          hWn ⟨a, hlM i ha⟩ ha w0 hw0, rfl⟩) with h | h
      · refine Or.inl fun x hx => ?_
        obtain ⟨w, hw, e⟩ := h hx
        rwa [show w = x from Subtype.ext e] at hw
      · exact Or.inr fun w hw => h ⟨w, hw, rfl⟩
    · have h1 : y.1 ∈ (lift i).map (rad H) := by
        rw [map_lift]
        exact y.2
      obtain ⟨x, hx, e⟩ := h1
      exact ⟨⟨⟨x, hlM i hx⟩, hx⟩, Subtype.ext e⟩
    · constructor
      · intro h
        exact (QuotientGroup.eq_one_iff (x.1.1)).mp (congrArg Subtype.val h)
      · intro h
        exact Subtype.ext ((QuotientGroup.eq_one_iff (x.1.1)).mpr h)
  -- the elements which lie in the `r₀`-core in every coordinate
  set P : Subgroup M := ⨅ ω, (pCore r₀ (π ω).range).comap (π ω).rangeRestrict with hP
  have hPn : P.Normal := Subgroup.normal_iInf_normal fun ω =>
    (inferInstance : (pCore r₀ (π ω).range).Normal).comap _
  have hPp : IsPGroup r₀ P := by
    intro x
    have h1 : ∀ ω, ∃ k : ℕ, ((π ω).rangeRestrict x.1) ^ r₀ ^ k = 1 := by
      intro ω
      have h2 : (π ω).rangeRestrict x.1 ∈ pCore r₀ (π ω).range :=
        Subgroup.mem_iInf.mp x.2 ω
      obtain ⟨k, hk⟩ := BlockAux.pCore_isPGroup r₀ (G := (π ω).range) ⟨_, h2⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    choose k hk using h1
    have : Fintype Ω := Fintype.ofFinite Ω
    refine ⟨∑ ω, k ω, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    have h2 : ∀ ω, π ω (x.1 ^ r₀ ^ (∑ ω, k ω)) = 1 := by
      intro ω
      have h3 : ((π ω).rangeRestrict x.1) ^ r₀ ^ (∑ ω, k ω) = 1 := by
        obtain ⟨d, hd⟩ := pow_dvd_pow r₀
          (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ ω))
        rw [hd, pow_mul, hk ω, one_pow]
      rw [← map_pow] at h3
      exact congrArg Subtype.val h3
    refine SemidirectProduct.ext (funext fun ω => ?_) ?_
    · exact h2 ω
    · exact hbase (x.1 ^ r₀ ^ (∑ ω, k ω))
  have hPle : P ≤ pCore r₀ M :=
    le_iSup (fun N : {N : Subgroup M // N.Normal ∧ IsPGroup r₀ N} => N.1) ⟨P, hPn, hPp⟩
  have hcomm : ⁅lift j, lift j'⁆ ≤ P.map M.subtype := by
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    set am : M := ⟨a, hlM j ha⟩ with ham
    set bm : M := ⟨b, hlM j' hb⟩ with hbm
    refine ⟨⁅am, bm⁆, Subgroup.mem_iInf.mpr fun ω => ?_, rfl⟩
    change (π ω).rangeRestrict ⁅am, bm⁆ ∈ pCore r₀ (π ω).range
    rw [map_commutatorElement]
    have hamem : (π ω).rangeRestrict am ∈
        ((lift j).subgroupOf M).map (π ω).rangeRestrict := ⟨am, ha, rfl⟩
    have hbmem : (π ω).rangeRestrict bm ∈
        ((lift j').subgroupOf M).map (π ω).rangeRestrict := ⟨bm, hb, rfl⟩
    rcases himg ω j with h | ⟨e, h⟩
    · rw [h, Subgroup.mem_bot] at hamem
      rw [hamem, commutatorElement_one_left]
      exact one_mem _
    rcases himg ω j' with h' | ⟨e', h'⟩
    · rw [h', Subgroup.mem_bot] at hbmem
      rw [hbmem, commutatorElement_one_right]
      exact one_mem _
    have hee : e.1 ≠ e'.1 := by
      intro heq
      have he : e = e' := Subtype.ext heq
      have := hJn j
      have := hJn j'
      obtain ⟨C, hC⟩ : ∃ C : Subgroup M,
          C = ⁅(lift j).subgroupOf M, (lift j').subgroupOf M⁆ := ⟨_, rfl⟩
      have h1 : C ≤ S := by
        rw [hC]
        refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
        exact comm_mem_radical hjj hx hy
      have hCn : C.Normal := by
        rw [hC]
        exact Subgroup.commutator_normal _ _
      have h2 : C.map (π ω).rangeRestrict ≤ solvRadical (π ω).range := by
        refine le_solvRadical _ (hCn.map _ (π ω).rangeRestrict_surjective) ?_
        have : Group.IsSolvable C :=
          solvable_of_solvable_injective (f := Subgroup.inclusion h1)
            (Subgroup.inclusion_injective h1)
        exact Group.isSolvable_of_surjective
          (f := (π ω).rangeRestrict.subgroupMap C)
          ((π ω).rangeRestrict.subgroupMap_surjective C)
      rw [hC, Subgroup.map_commutator, h, h', ← he, lift_perfect] at h2
      have := (text_solvRadical_proved (π ω).range).1
      have : Group.IsSolvable (lift e) :=
        solvable_of_solvable_injective (f := Subgroup.inclusion h2)
          (Subgroup.inclusion_injective h2)
      exact lift_ne_bot e (eq_bot_of_perfect_solvable (lift_perfect e))
    refine hfc (π ω).range (hLp ω) e.1 e.2 e'.1 e'.2 hee
      (Subgroup.commutator_mem_commutator ?_ ?_)
    · exact h.le hamem
    · exact h'.le hbmem
  -- the core of the derived limit is normal in `H`
  have hOn : ((pCore r₀ M).map M.subtype).Normal := by
    refine ⟨fun n hn h => ?_⟩
    obtain ⟨m, hm, rfl⟩ := hn
    set c : M ≃* M := MulAut.conjNormal h with hc
    refine ⟨c m, BlockAux.map_pCore_le r₀ c ⟨m, hm, rfl⟩, ?_⟩
    exact MulAut.conjNormal_apply h m
  have hOp : IsPGroup r₀ ((pCore r₀ M).map M.subtype) :=
    (BlockAux.pCore_isPGroup r₀ (G := M)).map _
  have hfin : (((pCore r₀ M).map M.subtype).map g) ≤ pCore r₀ K :=
    le_iSup (fun N : {N : Subgroup K // N.Normal ∧ IsPGroup r₀ N} => N.1)
      ⟨_, hOn.map g hg, hOp.map g⟩
  exact (Subgroup.map_mono (hcomm.trans (Subgroup.map_mono hPle))).trans hfin

end Tower

/-! ## Minimal normal abelian subgroups -/

theorem exists_exponent {K : Type} [Group K] [Finite K] {Z : Subgroup K} (hZ : IsMinimalNormal Z)
    (hab : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ ∀ a ∈ Z, a ^ p = 1 := by
  obtain ⟨hn, hne, hmin⟩ := hZ
  have : Nontrivial Z := (Subgroup.nontrivial_iff_ne_bot Z).mpr hne
  have h1 : Nat.card Z ≠ 1 := (Finite.one_lt_card (α := Z)).ne'
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let B : Subgroup K :=
    { carrier := {a | a ∈ Z ∧ a ^ p = 1}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hab a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨one_mem _, one_pow _⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hBn : B.Normal := ⟨fun a ha g => ⟨hn.conj_mem a ha.1 g, by
    rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
  have hBne : B ≠ ⊥ := by
    intro h
    have h2 : (z : K) ∈ B := ⟨z.2, by
      have h3 : z ^ p = 1 := by rw [← hz, pow_orderOf_eq_one]
      exact congrArg Subtype.val h3⟩
    rw [h, Subgroup.mem_bot] at h2
    have h3 : z = 1 := Subtype.ext h2
    rw [h3, orderOf_one] at hz
    exact hp.ne_one hz.symm
  have hBZ : B = Z := (hmin B hBn fun a ha => ha.1).resolve_left hBne
  exact ⟨p, hp, fun a ha => (show a ∈ B from hBZ.symm ▸ ha).2⟩

/-- A normal `r`-subgroup centralizes every minimal normal elementary abelian subgroup. -/
theorem pCore_le_centralizer {K : Type} [Group K] [Finite K] (r₀ p : ℕ) [Fact r₀.Prime]
    (hp : p.Prime) {Z : Subgroup K} (hZ : IsMinimalNormal Z) (hZp : ∀ a ∈ Z, a ^ p = 1) :
    pCore r₀ K ≤ Subgroup.centralizer (Z : Set K) := by
  obtain ⟨hn, hne, hmin⟩ := hZ
  set P := pCore r₀ K with hP
  have hPp : IsPGroup r₀ P := BlockAux.pCore_isPGroup r₀
  by_cases hpr : p = r₀
  · subst hpr
    set W : Subgroup K := Z ⊓ Subgroup.centralizer (P : Set K) with hW
    have hWn : W.Normal := inferInstance
    rcases hmin W hWn inf_le_left with h | h
    swap
    · intro x hx
      refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      have h1 : z ∈ W := h.symm ▸ hz
      exact (Subgroup.mem_centralizer_iff.mp h1.2 x hx).symm
    exfalso
    have : Nontrivial Z := (Subgroup.nontrivial_iff_ne_bot Z).mpr hne
    have hdvd : p ∣ Nat.card Z := by
      obtain ⟨z, hz⟩ := exists_ne (1 : Z)
      have h1 : orderOf z = p := by
        have : Fact p.Prime := ⟨hp⟩
        exact orderOf_eq_prime (Subtype.ext (hZp _ z.2)) hz
      exact h1 ▸ orderOf_dvd_natCard z
    let : MulAction P Z :=
      { smul := fun g z => ⟨g.1 * z.1 * g.1⁻¹, hn.conj_mem _ z.2 _⟩
        one_smul := fun z => Subtype.ext (by
          change (1 : K) * z.1 * 1⁻¹ = z.1
          group)
        mul_smul := fun a b z => Subtype.ext (by
          change a.1 * b.1 * z.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * z.1 * b.1⁻¹) * a.1⁻¹
          group) }
    have h1 : (1 : Z) ∈ MulAction.fixedPoints P Z := fun g => Subtype.ext (by
      change g.1 * 1 * g.1⁻¹ = 1
      group)
    obtain ⟨z, hz, hz1⟩ := hPp.exists_fixed_point_of_prime_dvd_card_of_fixed_point Z hdvd h1
    have h2 : z.1 ∈ W := by
      refine ⟨z.2, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
      have h3 : g * z.1 * g⁻¹ = z.1 := congrArg Subtype.val (hz ⟨g, hg⟩)
      exact mul_inv_eq_iff_eq_mul.mp h3
    rw [h, Subgroup.mem_bot] at h2
    exact hz1 (Subtype.ext h2.symm)
  · have : P.Normal := inferInstance
    have hdisj : Disjoint P Z := by
      refine Subgroup.disjoint_def.mpr fun {x} hx hz => ?_
      obtain ⟨k, hk⟩ := hPp ⟨x, hx⟩
      have h1 : orderOf x ∣ r₀ ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
      have h2 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (hZp x hz)
      have h3 : Nat.Coprime p (r₀ ^ k) :=
        Nat.Coprime.pow_right k ((Nat.coprime_primes hp Fact.out).mpr hpr)
      have h4 : orderOf x ∣ 1 := h3 ▸ Nat.dvd_gcd h2 h1
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    exact (Subgroup.commute_of_normal_of_disjoint P Z this hn hdisj x z hx hz).eq.symm

end TowerAux

open TowerAux PhaseAAux SocleStructureAux LiftAux ClassInductionAux SectionInductionAux
  RadicalAux in
/-- Corollary 4.8(2). -/
theorem cor_4_8_2_proved(G : Type) [Group G] [Finite G] (hA : IsPhaseA G)
    (_hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup G, Nonempty (K ≃* H)) r' k₀)
    (r₀ : ℕ) [Fact r₀.Prime]
    (hfc : ∀ L : Subgroup G, ⁅L, L⁆ = L → FactorCommutativity L (pCore r₀ L))
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (N : Subgroup (Wreath G Q)) [N.Normal]
    (_hN : N ≤ (Subgroup.pi Set.univ fun _ : Ω => solvRadical G).map SemidirectProduct.inl)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath G Q ⧸ N)) r k := by
  classical
  set Γ := Wreath G Q ⧸ N with hΓ
  -- the base family consists of the trivial group
  let B : Unit → Type := fun _ => PUnit
  have hsub : ∀ (i : Unit) (H : Subgroup (B i)), ∃ j, Nonempty (H ≃* B j) := by
    intro i H
    have : Subsingleton H := ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
    let := uniqueOfSubsingleton (1 : H)
    exact ⟨(), ⟨MulEquiv.ofUnique⟩⟩
  have hbase : Solved (familyClass B) := by
    intro r' hr'
    obtain ⟨k, hk⟩ := solves_solvable_of_card_le 1 r' hr'
    refine ⟨k, cohSolves_mono (fun K _ h => ?_) hk⟩
    obtain ⟨i, ⟨e⟩⟩ := h
    have : Subsingleton K := ⟨fun a b => e.injective (Subsingleton.elim (α := PUnit) _ _)⟩
    exact ⟨inferInstance, inferInstance, (Nat.card_of_subsingleton (1 : K)).le⟩
  have hbasePA : ∀ (K : Type) [Group K], familyClass B K → IsPhaseA K := by
    intro K _ ⟨i, ⟨e⟩⟩ U
    have : Subsingleton K := ⟨fun a b => e.injective (Subsingleton.elim (α := PUnit) _ _)⟩
    change Group.IsSolvable (U ⧸ socleLift U)
    infer_instance
  -- every section is a quotient of a subgroup of the wreath product
  have hsec : ∀ s : Sec Γ ⊤, ∃ (H : Subgroup (Wreath G Q)) (g : H →* s.Grp),
      Function.Surjective g := by
    intro s
    set q := QuotientGroup.mk' N with hq
    let f : s.H.comap q →* s.H := q.subgroupComap s.H
    refine ⟨s.H.comap q, (QuotientGroup.mk' s.N).comp f,
      (QuotientGroup.mk'_surjective s.N).comp ?_⟩
    exact MonoidHom.subgroupComap_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective N)
  have hsecPA : ∀ s : Sec Γ ⊤, IsPhaseA s.Grp := by
    intro s
    obtain ⟨H, g, hg⟩ := hsec s
    exact phaseA_of_surjective g hg
      (text_phaseA_subgroup_proved _ (phaseA_wreath Q hA hQ) H)
  have : Fintype (Sec Γ ⊤) := Fintype.ofFinite _
  set m : ℕ := 1 + Nat.card Γ with hm
  have hbound : ∀ (A : Set (Sec Γ ⊤)) (K : Type) [Group K], secClass B A K →
      Finite K ∧ Nat.card K ≤ m := by
    intro A K _ h
    rcases h with ⟨i, ⟨e⟩⟩ | ⟨s, -, ⟨e⟩⟩
    · have : Subsingleton K := ⟨fun a b => e.injective (Subsingleton.elim (α := PUnit) _ _)⟩
      exact ⟨inferInstance,
        (Nat.card_of_subsingleton (1 : K)).le.trans (Nat.le_add_right _ _)⟩
    · refine ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans_le ?_⟩
      have h1 : Nat.card s.Grp ≤ Nat.card s.H :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective s.N)
      exact (h1.trans (Subgroup.card_le_card_group s.H)).trans (Nat.le_add_left _ _)
  have key : ∀ n : ℕ, Solved (secClass B {s : Sec Γ ⊤ | Nat.card s.Grp < n}) := by
    intro n
    induction n with
    | zero =>
      intro r' hr'
      obtain ⟨k, hk⟩ := hbase r' hr'
      refine ⟨k, cohSolves_mono (fun K _ h => ?_) hk⟩
      rcases h with h | ⟨s, hs, -⟩
      · exact h
      · exact absurd (show Nat.card s.Grp < 0 from hs) (Nat.not_lt_zero _)
    | succ n ih =>
      have step : ∀ T : Finset (Sec Γ ⊤), (∀ s ∈ T, Nat.card s.Grp = n) →
          Solved (secClass B ({s : Sec Γ ⊤ | Nat.card s.Grp < n} ∪ ↑T)) := by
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
          set A : Set (Sec Γ ⊤) := {s : Sec Γ ⊤ | Nat.card s.Grp < n} ∪ ↑T with hAdef
          have hlow : ∀ u ∈ A, ∀ t : Sec Γ ⊤, Nat.card t.Grp < Nat.card u.Grp → t ∈ A := by
            intro u hu t ht
            refine Or.inl (show Nat.card t.Grp < n from lt_of_lt_of_le ht ?_)
            rcases hu with hu | hu
            · exact le_of_lt hu
            · exact (hT' u hu).le
          have hQs : Solved (secClass B A) := ihT hT'
          have hiso := secClass_iso B A
          have hsubA := fun (K : Type) [Group K] (h : secClass B A K) (M : Subgroup K) =>
            secClass_subgroup B hsub A hlow K h M
          suffices h : ∃ k, CohSolves (fun (K : Type) [Group K] =>
              secClass B A K ∨ Nonempty (K ≃* s.Grp)) r' k by
            obtain ⟨k, hk⟩ := h
            refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
            rcases hK with hK | ⟨u, hu, e⟩
            · exact Or.inl (Or.inl hK)
            rcases hu with hu | hu
            · exact Or.inl (Or.inr ⟨u, Or.inl hu, e⟩)
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Or.inr e
            · exact Or.inl (Or.inr ⟨u, Or.inr hu, e⟩)
          have hsmall : ∀ (K : Type) [Group K] (t : Sec Γ ⊤), Nonempty (K ≃* t.Grp) →
              Nat.card K < n → secClass B A K := by
            intro K _ t ⟨e⟩ hlt
            exact Or.inr ⟨t, Or.inl (show Nat.card t.Grp < n by
              rwa [← Nat.card_congr e.toEquiv]), ⟨e⟩⟩
          have htriv : secClass B A (s.Grp ⧸ (⊤ : Subgroup s.Grp)) := by
            have : Subsingleton (s.Grp ⧸ (⊤ : Subgroup s.Grp)) :=
              QuotientGroup.subsingleton_quotient_top
            let := uniqueOfSubsingleton (1 : s.Grp ⧸ (⊤ : Subgroup s.Grp))
            exact Or.inl ⟨(), ⟨MulEquiv.ofUnique⟩⟩
          by_cases hsolv : Group.IsSolvable s.Grp
          · refine solves_adjoin_central
              (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
              (secClass B A) hiso hsubA m (hbound A) s.Grp ⊤ inferInstance ?_ htriv r' hr'
              (hQs r' hr')
            have h1 : derivedLimit s.Grp = ⊥ :=
              eq_bot_of_perfect_solvable (derivedLimit_perfect _)
            rw [h1, Subgroup.commutator_bot_left]
          have : Nontrivial s.Grp := nontrivial_of_not_isSolvable hsolv
          have hproper : ∀ M : Subgroup s.Grp, M ≠ ⊤ → secClass B A M := by
            intro M hM
            obtain ⟨t, ht⟩ := exists_sec_subgroup s M
            refine hsmall _ t ht ?_
            rw [← hsn]
            exact lt_of_le_of_ne (Subgroup.card_le_card_group M) fun h =>
              hM (Subgroup.eq_top_of_card_eq M h)
          have hquot : ∀ (Z : Subgroup s.Grp) [Z.Normal], Z ≠ ⊥ →
              secClass B A (s.Grp ⧸ Z) := by
            intro Z _ hZ
            obtain ⟨t, ht⟩ := exists_sec_quotient s Z (fun z _ => by
              obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective s.N z
              refine ⟨y, ?_, hy⟩
              exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_top _))
            refine hsmall _ t ht ?_
            rw [← hsn, Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
            have h1 : 1 < Nat.card Z := (Subgroup.one_lt_card_iff_ne_bot Z).mpr hZ
            exact lt_mul_of_one_lt_right Nat.card_pos h1
          have hPA : ∀ (K : Type) [Group K], secClass B A K → IsPhaseA K := by
            intro K _ hK
            rcases hK with hK | ⟨t, -, ⟨e⟩⟩
            · exact hbasePA K hK
            · exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective (hsecPA t)
          by_cases hab : ∃ Z : Subgroup s.Grp, IsMinimalNormal Z ∧
              (∀ Z' : Subgroup s.Grp, IsMinimalNormal Z' → Z' = Z) ∧
                ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x
          · obtain ⟨Z, hZ, -, hZab⟩ := hab
            have : Z.Normal := hZ.1
            obtain ⟨p, hp, hZp⟩ := exists_exponent hZ hZab
            have : Fact p.Prime := ⟨hp⟩
            by_cases hcen : ⁅derivedLimit s.Grp, Z⁆ = ⊥
            · have hZs : Group.IsSolvable Z :=
                Group.isSolvable_of_comm fun a b => Subtype.ext (hZab a.1 a.2 b.1 b.2)
              exact solves_adjoin_central
                (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
                (secClass B A) hiso hsubA m (hbound A) s.Grp Z hZs hcen (hquot Z hZ.2.1) r' hr'
                (hQs r' hr')
            obtain ⟨H, g, hg⟩ := hsec s
            have hfcs : FactorCommutativity s.Grp (Subgroup.centralizer (Z : Set s.Grp)) := by
              intro E hE E' hE' hne
              exact (fc_subquotient Q hA r₀ hfc hQ H g hg E hE E' hE' hne).trans
                (pCore_le_centralizer r₀ p hp hZ hZp)
            exact solves_adjoin_commuting (secClass B A) hiso hsubA hPA
              (fun K _ hK => (hbound A K hK).1) hQs s.Grp (hsecPA s) p Z hZ hZab hZp hcen hfcs
              (hquot Z hZ.2.1) hproper r' hr'
          · exact solves_adjoin_of @solves_adjoin_monolith (secClass B A) hiso hQs s.Grp
              (fun M hM huniq hcomm => hab ⟨M, hM, huniq, hcomm⟩) hquot hproper r' hr'
      have h := step (Finset.univ.filter fun s : Sec Γ ⊤ => Nat.card s.Grp = n)
        fun s hs => (Finset.mem_filter.mp hs).2
      have e : {s : Sec Γ ⊤ | Nat.card s.Grp < n} ∪
          ↑(Finset.univ.filter fun s : Sec Γ ⊤ => Nat.card s.Grp = n) =
          {s : Sec Γ ⊤ | Nat.card s.Grp < n + 1} := by
        ext s
        simp only [Set.mem_union, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ,
          true_and]
        omega
      rwa [e] at h
  obtain ⟨k, hk⟩ := key (Nat.card Γ + 1) r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨e⟩ := hK
  let s : Sec Γ ⊤ := ⟨⊤, ⊥, inferInstance, bot_le⟩
  have es : s.Grp ≃* Γ := (QuotientGroup.quotientBot (G := (⊤ : Subgroup Γ))).trans
    Subgroup.topEquiv
  refine Or.inr ⟨s, ?_, ⟨e.trans es.symm⟩⟩
  change Nat.card s.Grp < Nat.card Γ + 1
  rw [Nat.card_congr es.toEquiv]
  exact Nat.lt_succ_self _

end CosetCSP
