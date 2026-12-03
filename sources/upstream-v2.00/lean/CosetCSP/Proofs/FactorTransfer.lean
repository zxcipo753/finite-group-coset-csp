/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LiftGroups
import CosetCSP.Proofs.SocleStructure

/-!
# Simple direct factors and their perfect lifts

For a finite group `G` the simple direct factors `i` of the socle of `G / O_solv(G)` have perfect
lifts `J_i` in `G`. This file collects their properties: conjugation permutes them, the derived
limit normalizes every one, a perfect subgroup lying over a set of factors lies in the join of
their lifts, and a surjection between Phase-A groups carries each lift to a lift or to the trivial
group, hitting every lift of the target exactly once.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace FactorAux

open PhaseAAux SocleStructureAux LiftAux

/-! ## Perfect subgroups -/

section General

variable {G : Type} [Group G]

/-- A perfect subgroup inside the join of a normal subgroup and a solvable subgroup lies in the
normal subgroup. -/
theorem perfect_le_of_le_sup {F S J : Subgroup G} [F.Normal] (hS : Group.IsSolvable S)
    (hJ : ⁅J, J⁆ = J) (h : J ≤ F ⊔ S) : J ≤ F := by
  have h1 : J.map (QuotientGroup.mk' F) ≤ S.map (QuotientGroup.mk' F) := by
    refine (Subgroup.map_mono h).trans ?_
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have h2 : Group.IsSolvable (S.map (QuotientGroup.mk' F)) :=
    Group.isSolvable_of_surjective
      (f := (QuotientGroup.mk' F).subgroupMap S) ((QuotientGroup.mk' F).subgroupMap_surjective S)
  have h3 : Group.IsSolvable (J.map (QuotientGroup.mk' F)) :=
    solvable_of_solvable_injective (f := Subgroup.inclusion h1)
      (Subgroup.inclusion_injective h1)
  have h4 : J.map (QuotientGroup.mk' F) = ⊥ :=
    eq_bot_of_perfect_solvable (map_perfect hJ _)
  have h5 := (Subgroup.map_eq_bot_iff _).mp h4
  rwa [QuotientGroup.ker_mk'] at h5

/-- A join of perfect subgroups is perfect. -/
theorem iSup_perfect {ι : Sort*} (P : ι → Subgroup G) (hP : ∀ i, ⁅P i, P i⁆ = P i) :
    ⁅⨆ i, P i, ⨆ i, P i⁆ = ⨆ i, P i := by
  refine le_antisymm (Subgroup.commutator_le_self _) (iSup_le fun i => ?_)
  conv_lhs => rw [← hP i]
  exact Subgroup.commutator_mono (le_iSup P i) (le_iSup P i)

end General

variable {G : Type} [Group G] [Finite G]

/-! ## Factors and lifts -/

/-- The index set: the simple direct factors of `Soc(G / O_solv(G))`. -/
abbrev Factors (G : Type) [Group G] : Type := socleFactors (G ⧸ solvRadical G)

/-- The perfect lift of a factor. -/
abbrev lift (i : Factors G) : Subgroup G := perfectLift G i.1

/-- The quotient map by the solvable radical. -/
abbrev rad (G : Type) [Group G] : G →* G ⧸ solvRadical G := QuotientGroup.mk' (solvRadical G)

theorem factor_perfect (i : Factors G) : ⁅i.1, i.1⁆ = i.1 := by
  have hsimple : IsSimpleGroup i.1 := i.2.2.2
  have htop : ⁅(⊤ : Subgroup i.1), (⊤ : Subgroup i.1)⁆ = ⊤ := by
    refine (bot_or_top hsimple _ inferInstance).resolve_left fun h => ?_
    refine factor_nonab (solvRadical_quotient_eq_bot G) i.2 fun a ha b hb => ?_
    have h1 : ⁅(⟨a, ha⟩ : i.1), (⟨b, hb⟩ : i.1)⁆ ∈ (⊥ : Subgroup i.1) :=
      h ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact congrArg Subtype.val h1
  have h := congrArg (Subgroup.map i.1.subtype) htop
  rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h

theorem factor_ne_bot (i : Factors G) : i.1 ≠ ⊥ := by
  have hsimple : IsSimpleGroup i.1 := i.2.2.2
  exact (Subgroup.nontrivial_iff_ne_bot _).mp inferInstance

theorem lift_perfect (i : Factors G) : ⁅lift i, lift i⁆ = lift i :=
  map_perfect (derivedLimit_perfect _) _

theorem lift_le_comap (i : Factors G) : lift i ≤ i.1.comap (rad G) :=
  Subgroup.map_subtype_le _

/-- A perfect subgroup over the factor lies in its perfect lift. -/
theorem le_lift {E : Subgroup (G ⧸ solvRadical G)} {P : Subgroup G} (hP : ⁅P, P⁆ = P)
    (h : P ≤ E.comap (rad G)) : P ≤ perfectLift G E := by
  have h1 : ⁅P.subgroupOf (E.comap (rad G)), P.subgroupOf (E.comap (rad G))⁆ =
      P.subgroupOf (E.comap (rad G)) := by
    refine Subgroup.map_injective (E.comap (rad G)).subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left h, hP]
  have h2 := Subgroup.map_mono (f := (E.comap (rad G)).subtype) (perfect_le_derivedLimit h1)
  rwa [Subgroup.subgroupOf_map_subtype, inf_of_le_left h] at h2

theorem map_lift (i : Factors G) : (lift i).map (rad G) = i.1 := by
  let f : i.1.comap (rad G) →* i.1 :=
    ((rad G).comp (i.1.comap (rad G)).subtype).codRestrict i.1 fun a => a.2
  have hf : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical G) q
    exact ⟨⟨a, hq⟩, rfl⟩
  have htop : derivedLimit i.1 = ⊤ := by
    refine top_le_iff.mp (perfect_le_derivedLimit ?_)
    refine Subgroup.map_injective i.1.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
      factor_perfect]
  have h1 : (derivedLimit (i.1.comap (rad G))).map f = ⊤ := by
    rw [map_derivedLimit f hf, htop]
  have h2 : (rad G).comp (i.1.comap (rad G)).subtype = i.1.subtype.comp f := rfl
  change ((derivedLimit (i.1.comap (rad G))).map (i.1.comap (rad G)).subtype).map (rad G) = i.1
  rw [Subgroup.map_map, h2, ← Subgroup.map_map, h1, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

theorem lift_ne_bot (i : Factors G) : lift i ≠ ⊥ := fun h => factor_ne_bot i (by
  rw [← map_lift i, h, Subgroup.map_bot])

/-! ## Conjugation -/

/-- Conjugation permutes the factors. -/
def act : G →* Equiv.Perm (Factors G) := (factorPerm (G := G ⧸ solvRadical G)).comp (rad G)

theorem act_val (g : G) (i : Factors G) :
    (act g i).1 = i.1.map (MulAut.conj (rad G g)).toMonoidHom := rfl

theorem conj_perfectLift_le (g : G) (E : Subgroup (G ⧸ solvRadical G)) :
    (perfectLift G E).map (MulAut.conj g).toMonoidHom ≤
      perfectLift G (E.map (MulAut.conj (rad G g)).toMonoidHom) := by
  have hp : ⁅perfectLift G E, perfectLift G E⁆ = perfectLift G E :=
    map_perfect (derivedLimit_perfect _) _
  refine le_lift (map_perfect hp _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hle : perfectLift G E ≤ E.comap (rad G) := Subgroup.map_subtype_le _
  have hx' : rad G x ∈ E := hle hx
  refine ⟨rad G x, hx', ?_⟩
  change rad G g * rad G x * (rad G g)⁻¹ = rad G (g * x * g⁻¹)
  rw [map_mul, map_mul, map_inv]

theorem conj_lift (g : G) (i : Factors G) :
    (lift i).map (MulAut.conj g).toMonoidHom = lift (act g i) := by
  refine le_antisymm (conj_perfectLift_le g i.1) ?_
  have h := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom)
    (conj_perfectLift_le g⁻¹ (act g i).1)
  rw [map_conj_conj, mul_inv_cancel, map_conj_one] at h
  have e : (act g i).1.map (MulAut.conj (rad G g⁻¹)).toMonoidHom = i.1 := by
    rw [act_val, map_conj_conj, map_inv, inv_mul_cancel, map_conj_one]
  rwa [e] at h

/-- An element over the socle fixes every factor. -/
theorem act_of_mem_socleLift {g : G} (hg : g ∈ socleLift G) (i : Factors G) : act g i = i := by
  have hs : rad G g ∈ socle (G ⧸ solvRadical G) := hg
  refine Subtype.ext ?_
  rw [act_val]
  refine le_antisymm ?_ fun e he => ?_
  · rintro _ ⟨e, he, rfl⟩
    exact i.2.2.1 _ hs e he
  · refine ⟨(rad G g)⁻¹ * e * ((rad G g)⁻¹)⁻¹, i.2.2.1 _ (inv_mem hs) e he, ?_⟩
    change rad G g * ((rad G g)⁻¹ * e * ((rad G g)⁻¹)⁻¹) * (rad G g)⁻¹ = e
    group

theorem lift_le_socleLift (i : Factors G) : lift i ≤ socleLift G := fun _ hx =>
  i.2.1 (lift_le_comap i hx)

theorem act_of_mem_lift {a : G} {k : Factors G} (ha : a ∈ lift k) (i : Factors G) :
    act a i = i := act_of_mem_socleLift (lift_le_socleLift k ha) i

theorem conj_mem_lift {g x : G} {i : Factors G} (hg : act g i = i) (hx : x ∈ lift i) :
    g * x * g⁻¹ ∈ lift i := by
  have h : g * x * g⁻¹ ∈ (lift i).map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
  rwa [conj_lift, hg] at h

/-- Lifts of distinct factors commute modulo the solvable radical. -/
theorem comm_mem_radical {j k : Factors G} (hjk : j ≠ k) {a b : G} (ha : a ∈ lift j)
    (hb : b ∈ lift k) : ⁅a, b⁆ ∈ solvRadical G := by
  have hG := solvRadical_quotient_eq_bot G
  have hx : rad G a ∈ j.1 := lift_le_comap j ha
  have hy : rad G b ∈ k.1 := lift_le_comap k hb
  have hc := part_commute hG hjk ⟨rad G a, j.2.1 hx⟩ ⟨rad G b, k.2.1 hy⟩ hx hy
  have e : rad G a * rad G b = rad G b * rad G a := congrArg Subtype.val hc.eq
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change rad G ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact e

/-- A subgroup of a lift that the lift normalizes contains the lift or lies in the radical. -/
theorem lift_le_or_le_radical (j : Factors G) {W : Subgroup G} (hW : W ≤ lift j)
    (hn : ∀ a ∈ lift j, ∀ w ∈ W, a * w * a⁻¹ ∈ W) : lift j ≤ W ∨ W ≤ solvRadical G := by
  have hsimple : IsSimpleGroup j.1 := j.2.2.2
  have hle : W.map (rad G) ≤ j.1 :=
    (Subgroup.map_mono (hW.trans (lift_le_comap j))).trans (Subgroup.map_comap_le _ _)
  have hnormal : ((W.map (rad G)).subgroupOf j.1).Normal := by
    refine ⟨fun w hw s => ?_⟩
    obtain ⟨w0, hw0, e⟩ := hw
    have hs : s.1 ∈ (lift j).map (rad G) := by
      rw [map_lift]
      exact s.2
    obtain ⟨a, ha, ea⟩ := hs
    refine ⟨a * w0 * a⁻¹, hn a ha w0 hw0, ?_⟩
    change rad G (a * w0 * a⁻¹) = s.1 * w.1 * s.1⁻¹
    rw [map_mul, map_mul, map_inv, ea, e]
    rfl
  rcases bot_or_top hsimple _ hnormal with h | h
  · refine Or.inr fun w hw => (QuotientGroup.eq_one_iff _).mp ?_
    have h1 : (⟨rad G w, hle ⟨w, hw, rfl⟩⟩ : j.1) ∈ (W.map (rad G)).subgroupOf j.1 :=
      ⟨w, hw, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    exact congrArg Subtype.val h1
  · left
    have hsub : lift j ≤ W ⊔ (solvRadical G ⊓ lift j) := by
      intro x hx
      have hxj : rad G x ∈ j.1 := lift_le_comap j hx
      have h1 : (⟨rad G x, hxj⟩ : j.1) ∈ (W.map (rad G)).subgroupOf j.1 :=
        h ▸ Subgroup.mem_top _
      obtain ⟨w, hw0, e⟩ := h1
      have hw : w ∈ W := hw0
      have h2 : w⁻¹ * x ∈ solvRadical G := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        change rad G (w⁻¹ * x) = 1
        rw [map_mul, map_inv, e]
        exact inv_mul_cancel _
      have h3 : x = w * (w⁻¹ * x) := (mul_inv_cancel_left w x).symm
      have h4 : w⁻¹ * x ∈ lift j := (lift j).mul_mem ((lift j).inv_mem (hW hw)) hx
      rw [h3]
      exact Subgroup.mul_mem_sup hw (Subgroup.mem_inf.mpr ⟨h2, h4⟩)
    have hWn : (W.subgroupOf (lift j)).Normal :=
      ⟨fun w hw a => hn a.1 a.2 w.1 hw⟩
    have hrad := (text_solvRadical_proved G).1
    have hS : Group.IsSolvable ((solvRadical G).subgroupOf (lift j)) :=
      solvable_of_solvable_injective
        (f := ((lift j).subtype.comp ((solvRadical G).subgroupOf (lift j)).subtype).codRestrict
          (solvRadical G) fun a => a.2)
        (fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :)))
    have htop : ⁅(⊤ : Subgroup (lift j)), (⊤ : Subgroup (lift j))⁆ = ⊤ := by
      refine Subgroup.map_injective (lift j).subtype_injective ?_
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
        lift_perfect]
    have h4 : (⊤ : Subgroup (lift j)) ≤
        W.subgroupOf (lift j) ⊔ (solvRadical G).subgroupOf (lift j) := by
      intro x _
      have h5 : x.1 ∈ W ⊔ (solvRadical G ⊓ lift j) := hsub x.2
      have h6 : (W ⊔ (solvRadical G ⊓ lift j)).subgroupOf (lift j) =
          W.subgroupOf (lift j) ⊔ (solvRadical G ⊓ lift j).subgroupOf (lift j) :=
        Subgroup.subgroupOf_sup hW inf_le_right
      have h7 : x ∈ W.subgroupOf (lift j) ⊔ (solvRadical G ⊓ lift j).subgroupOf (lift j) :=
        h6 ▸ h5
      rwa [Subgroup.inf_subgroupOf_right] at h7
    have h8 := perfect_le_of_le_sup (F := W.subgroupOf (lift j)) hS htop h4
    intro x hx
    exact h8 (Subgroup.mem_top (⟨x, hx⟩ : lift j))

/-! ## Joins of lifts -/

/-- A perfect subgroup lying over a set of factors lies in the join of their lifts. -/
theorem perfect_le_iSup_lift (S : Set (Factors G)) {P : Subgroup G} (hP : ⁅P, P⁆ = P)
    (h : P ≤ (⨆ i ∈ S, (i.1 : Subgroup (G ⧸ solvRadical G))).comap (rad G)) :
    P ≤ ⨆ i ∈ S, lift i := by
  set C : Subgroup G := (⨆ i ∈ S, (i.1 : Subgroup (G ⧸ solvRadical G))).comap (rad G) with hC
  set M : Subgroup G := ⨆ i ∈ S, lift i with hM
  have hCsoc : C ≤ socleLift G :=
    Subgroup.comap_mono (iSup₂_le fun i _ => i.2.1)
  have hMn : (M.subgroupOf C).Normal := by
    refine ⟨fun m hm c => ?_⟩
    have h1 : M ≤ M.comap (MulAut.conj c.1).toMonoidHom := by
      refine iSup₂_le fun i hi x hx => ?_
      have h2 : c.1 * x * c.1⁻¹ ∈ lift i :=
        conj_mem_lift (act_of_mem_socleLift (hCsoc c.2) i) hx
      exact le_iSup₂ (f := fun i (_ : i ∈ S) => lift i) i hi h2
    exact h1 hm
  have hcomapn : ∀ i : Factors G, ((i.1.comap (rad G)).subgroupOf C).Normal := by
    intro i
    refine ⟨fun x hx c => ?_⟩
    have hs : rad G c.1 ∈ socle (G ⧸ solvRadical G) := hCsoc c.2
    change rad G (c.1 * x.1 * c.1⁻¹) ∈ i.1
    rw [map_mul, map_mul, map_inv]
    exact i.2.2.1 _ hs _ hx
  let q := QuotientGroup.mk' (M.subgroupOf C)
  let N : S → Subgroup (C ⧸ M.subgroupOf C) := fun i =>
    ((i.1.1.comap (rad G)).subgroupOf C).map q
  have hNn : ∀ i, (N i).Normal := fun i =>
    (hcomapn i.1).map q (QuotientGroup.mk'_surjective _)
  have hNs : ∀ i, Group.IsSolvable (N i) := by
    intro i
    have hiC : i.1.1.comap (rad G) ≤ C :=
      Subgroup.comap_mono (le_iSup₂ (f := fun i (_ : i ∈ S) => i.1) i.1 i.2)
    let f : i.1.1.comap (rad G) →* C ⧸ M.subgroupOf C := q.comp (Subgroup.inclusion hiC)
    have hker : derivedLimit (i.1.1.comap (rad G)) ≤ f.ker := by
      intro x hx
      refine (QuotientGroup.eq_one_iff _).mpr ?_
      exact le_iSup₂ (f := fun i (_ : i ∈ S) => lift i) i.1 i.2 ⟨x, hx, rfl⟩
    have hrange : f.range = N i := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Subgroup.inclusion hiC x, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x.1, hx⟩, rfl⟩
    have h1 := (text_derivedLimit_proved (i.1.1.comap (rad G))).1
    let g := QuotientGroup.lift (derivedLimit (i.1.1.comap (rad G))) f hker
    have h2 : Group.IsSolvable g.range :=
      Group.isSolvable_of_surjective (f := g.rangeRestrict) g.rangeRestrict_surjective
    have h3 : g.range = N i := by
      rw [← hrange]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨QuotientGroup.mk x, rfl⟩
    rwa [h3] at h2
  have hrad := (text_solvRadical_proved G).1
  have hRC : solvRadical G ≤ C := fun x hx => by
    have h1 : rad G x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hC, Subgroup.mem_comap, h1]
    exact one_mem _
  set NR : Subgroup (C ⧸ M.subgroupOf C) := ((solvRadical G).subgroupOf C).map q with hNR
  have hNRn : NR.Normal := (inferInstance : ((solvRadical G).subgroupOf C).Normal).map q
    (QuotientGroup.mk'_surjective _)
  have hNRs : Group.IsSolvable NR := by
    let f : solvRadical G →* C ⧸ M.subgroupOf C := q.comp (Subgroup.inclusion hRC)
    have h1 : Group.IsSolvable f.range :=
      Group.isSolvable_of_surjective (f := f.rangeRestrict) f.rangeRestrict_surjective
    have h2 : f.range = NR := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Subgroup.inclusion hRC x, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x.1, hx⟩, rfl⟩
    rwa [h2] at h1
  have htop : (⊤ : Subgroup (C ⧸ M.subgroupOf C)) ≤ solvRadical (C ⧸ M.subgroupOf C) := by
    intro y _
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf C) y
    set H : Subgroup G := ⨆ i ∈ S, (i.1.comap (rad G)) with hH
    have hmap : H.map (rad G) = ⨆ i ∈ S, (i.1 : Subgroup (G ⧸ solvRadical G)) := by
      rw [hH]
      simp only [Subgroup.map_iSup]
      refine iSup_congr fun i => iSup_congr fun _ => ?_
      exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
    have hCeq : C = H ⊔ solvRadical G := by
      rw [hC, ← hmap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    have hgen : C ≤ ((solvRadical (C ⧸ M.subgroupOf C)).comap q).map C.subtype := by
      conv_lhs => rw [hCeq]
      refine sup_le (iSup₂_le fun i hi x hx => ?_) fun x hx => ?_
      · have hxC : x ∈ C :=
          Subgroup.comap_mono (le_iSup₂ (f := fun i (_ : i ∈ S) => i.1) i hi) hx
        refine ⟨⟨x, hxC⟩, ?_, rfl⟩
        exact le_solvRadical (N ⟨i, hi⟩) (hNn _) (hNs _) ⟨⟨x, hxC⟩, hx, rfl⟩
      · refine ⟨⟨x, hRC hx⟩, ?_, rfl⟩
        exact le_solvRadical NR hNRn hNRs ⟨⟨x, hRC hx⟩, hx, rfl⟩
    obtain ⟨d, hd, e⟩ := hgen c.2
    have : d = c := Subtype.ext e
    exact this ▸ hd
  have hsolv : Group.IsSolvable (C ⧸ M.subgroupOf C) := by
    have h1 := (text_solvRadical_proved (C ⧸ M.subgroupOf C)).1
    exact solvable_of_solvable_injective
      (f := (MonoidHom.id (C ⧸ M.subgroupOf C)).codRestrict (solvRadical (C ⧸ M.subgroupOf C))
        fun y => htop (Subgroup.mem_top y))
      (fun a b hab => (congrArg Subtype.val hab :))
  have hPC : ⁅P.subgroupOf C, P.subgroupOf C⁆ = P.subgroupOf C := by
    refine Subgroup.map_injective C.subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left h, hP]
  have hbot : (P.subgroupOf C).map q = ⊥ :=
    eq_bot_of_perfect_solvable (map_perfect hPC q)
  intro x hx
  have h1 : (⟨x, h hx⟩ : C) ∈ q.ker :=
    (Subgroup.map_eq_bot_iff _).mp hbot (show (⟨x, h hx⟩ : C) ∈ P.subgroupOf C from hx)
  rw [QuotientGroup.ker_mk'] at h1
  exact h1

/-! ## Phase A -/

theorem derivedLimit_le_socleLift (hA : IsPhaseA G) : derivedLimit G ≤ socleLift G := by
  let f : (⊤ : Subgroup G) →* G := (⊤ : Subgroup G).subtype
  have hf : Function.Surjective f := fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
  have h1 : Group.IsSolvable ((⊤ : Subgroup G) ⧸ socleLift (⊤ : Subgroup G)) := hA ⊤
  have hle : socleLift (⊤ : Subgroup G) ≤ (socleLift G).comap f :=
    Subgroup.map_le_iff_le_comap.mp (socleLift_map_le f hf)
  have h2 : Group.IsSolvable (G ⧸ socleLift G) :=
    Group.isSolvable_of_surjective
      (f := QuotientGroup.map (socleLift (⊤ : Subgroup G)) (socleLift G) f hle)
      (QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp hf) _)
  exact (text_derivedLimit_proved G).2 (socleLift G) h2

theorem socle_eq_iSup : socle (G ⧸ solvRadical G) =
    ⨆ i : Factors G, (i.1 : Subgroup (G ⧸ solvRadical G)) :=
  le_antisymm (socle_le_iSup_factors (solvRadical_quotient_eq_bot G))
    (iSup_le fun i => i.2.1)

theorem socle_perfect : ⁅socle (G ⧸ solvRadical G), socle (G ⧸ solvRadical G)⁆ =
    socle (G ⧸ solvRadical G) := by
  rw [socle_eq_iSup]
  exact iSup_perfect _ factor_perfect

/-- In a Phase-A group the derived limit maps onto the socle of the quotient by the radical. -/
theorem map_derivedLimit_rad (hA : IsPhaseA G) :
    (derivedLimit G).map (rad G) = socle (G ⧸ solvRadical G) := by
  refine le_antisymm
    (Subgroup.map_le_iff_le_comap.mpr (derivedLimit_le_socleLift hA)) ?_
  rw [map_derivedLimit (rad G) (QuotientGroup.mk'_surjective _)]
  exact perfect_le_derivedLimit socle_perfect

theorem derivedLimit_le_iSup_lift (hA : IsPhaseA G) :
    derivedLimit G ≤ ⨆ i : Factors G, lift i := by
  have h := perfect_le_iSup_lift (Set.univ : Set (Factors G)) (derivedLimit_perfect G)
    (by
      refine (derivedLimit_le_socleLift hA).trans (Subgroup.comap_mono ?_)
      rw [socle_eq_iSup]
      exact iSup_le fun i =>
        le_iSup₂ (f := fun i (_ : i ∈ (Set.univ : Set (Factors G))) => i.1) i (Set.mem_univ i))
  exact h.trans (iSup₂_le fun i _ => le_iSup lift i)

/-! ## Transfer along a surjection -/

section Transfer

variable {Q : Type} [Group Q] [Finite Q] (f : G →* Q) (hf : Function.Surjective f)
  (hA : IsPhaseA G) (hQ : IsPhaseA Q)

include hf hA

theorem map_lift_dichotomy (j : Factors G) :
    (lift j).map f = ⊥ ∨ ∃ i : Factors Q, (lift j).map f = lift i ∧
      ((lift j).map f).map (rad Q) = i.1 := by
  have hQ : IsPhaseA Q := phaseA_of_surjective f hf hA
  have hle : solvRadical G ≤ (solvRadical Q).comap f :=
    Subgroup.map_le_iff_le_comap.mp (solvRadical_map_le f hf)
  let fb := QuotientGroup.map (solvRadical G) (solvRadical Q) f hle
  have hfb : ((lift j).map f).map (rad Q) = j.1.map fb := by
    conv_rhs => rw [← map_lift j]
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have hperf : ⁅(lift j).map f, (lift j).map f⁆ = (lift j).map f := map_perfect (lift_perfect j) f
  by_cases h0 : j.1.map fb = ⊥
  · left
    have h1 : (lift j).map f ≤ solvRadical Q := by
      have h2 := (Subgroup.map_eq_bot_iff _).mp (hfb.trans h0)
      rwa [QuotientGroup.ker_mk'] at h2
    have hrad := (text_solvRadical_proved Q).1
    have : Group.IsSolvable ((lift j).map f) :=
      solvable_of_solvable_injective (f := Subgroup.inclusion h1)
        (Subgroup.inclusion_injective h1)
    exact eq_bot_of_perfect_solvable hperf
  right
  have hsoc : (socle (G ⧸ solvRadical G)).map fb = socle (Q ⧸ solvRadical Q) := by
    rw [← map_derivedLimit_rad hA, ← map_derivedLimit_rad hQ,
      ← LiftAux.map_derivedLimit f hf, Subgroup.map_map, Subgroup.map_map]
    rfl
  have hsimple : IsSimpleGroup j.1 := j.2.2.2
  have hmem : j.1.map fb ∈ socleFactors (Q ⧸ solvRadical Q) := by
    refine ⟨(Subgroup.map_mono j.2.1).trans hsoc.le, ?_, ?_⟩
    · intro s hs e he
      obtain ⟨s0, hs0, rfl⟩ := hsoc.ge hs
      obtain ⟨e0, he0, rfl⟩ := he
      exact ⟨s0 * e0 * s0⁻¹, j.2.2.1 s0 hs0 e0 he0, by rw [map_mul, map_mul, map_inv]⟩
    · let g := fb.subgroupMap j.1
      have gsurj : Function.Surjective g := fb.subgroupMap_surjective j.1
      have ginj : Function.Injective g := by
        refine (MonoidHom.ker_eq_bot_iff g).mp ?_
        refine (bot_or_top hsimple g.ker inferInstance).resolve_right fun htop => h0 ?_
        refine (Subgroup.eq_bot_iff_forall _).mpr fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := hy
        have h1 : (⟨x, hx⟩ : j.1) ∈ g.ker := htop ▸ Subgroup.mem_top _
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp h1)
      exact (MulEquiv.ofBijective g ⟨ginj, gsurj⟩).symm.isSimpleGroup
  set i : Factors Q := ⟨j.1.map fb, hmem⟩ with hi
  refine ⟨i, ?_, hfb⟩
  have h1 : (lift j).map f ≤ lift i := by
    refine le_lift hperf ?_
    exact Subgroup.map_le_iff_le_comap.mp hfb.le
  refine le_antisymm h1 ?_
  set F : Subgroup Q := (lift j).map f with hF
  set D : Subgroup Q := derivedLimit Q with hD
  have hFD : F ≤ D := perfect_le_derivedLimit hperf
  have hiD : lift i ≤ D := perfect_le_derivedLimit (lift_perfect i)
  have hFn : (F.subgroupOf D).Normal := by
    refine ⟨fun x hx d => ?_⟩
    have hd : d.1 ∈ (derivedLimit G).map f := by
      rw [LiftAux.map_derivedLimit f hf]
      exact d.2
    obtain ⟨g, hg, eg⟩ := hd
    obtain ⟨x0, hx0, ex⟩ := hx
    refine ⟨g * x0 * g⁻¹, conj_mem_lift
      (act_of_mem_socleLift (derivedLimit_le_socleLift hA hg) j) hx0, ?_⟩
    change f (g * x0 * g⁻¹) = d.1 * x.1 * d.1⁻¹
    rw [map_mul, map_mul, map_inv, eg, ex]
    rfl
  have hrad := (text_solvRadical_proved Q).1
  have hS : Group.IsSolvable ((solvRadical Q).subgroupOf D) :=
    solvable_of_solvable_injective
      (f := (D.subtype.comp ((solvRadical Q).subgroupOf D).subtype).codRestrict
        (solvRadical Q) fun a => a.2)
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :)))
  have hperfi : ⁅(lift i).subgroupOf D, (lift i).subgroupOf D⁆ = (lift i).subgroupOf D := by
    refine Subgroup.map_injective D.subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left hiD,
      lift_perfect]
  have hsup : (lift i).subgroupOf D ≤ F.subgroupOf D ⊔ (solvRadical Q).subgroupOf D := by
    intro x hx
    have hxi : rad Q x.1 ∈ i.1 := lift_le_comap i hx
    have h2 : rad Q x.1 ∈ F.map (rad Q) := by
      rw [hfb]
      exact hxi
    obtain ⟨y, hy, ey⟩ := h2
    have h3 : y⁻¹ * x.1 ∈ solvRadical Q := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change rad Q (y⁻¹ * x.1) = 1
      rw [map_mul, map_inv, ey, inv_mul_cancel]
    have h4 : x = ⟨y, hFD hy⟩ * ⟨y⁻¹ * x.1, mul_mem (inv_mem (hFD hy)) x.2⟩ :=
      Subtype.ext (mul_inv_cancel_left y x.1).symm
    rw [h4]
    exact Subgroup.mul_mem_sup (show (⟨y, hFD hy⟩ : D) ∈ F.subgroupOf D from hy) h3
  have h5 := perfect_le_of_le_sup (F := F.subgroupOf D) hS hperfi hsup
  intro x hx
  exact h5 (show (⟨x, hiD hx⟩ : D) ∈ (lift i).subgroupOf D from hx)

/-- Every lift of the target is the image of a lift. -/
theorem exists_map_lift (i : Factors Q) : ∃ j : Factors G, (lift j).map f = lift i := by
  have hQ : IsPhaseA Q := phaseA_of_surjective f hf hA
  by_contra hno
  have hle : solvRadical G ≤ (solvRadical Q).comap f :=
    Subgroup.map_le_iff_le_comap.mp (solvRadical_map_le f hf)
  let fb := QuotientGroup.map (solvRadical G) (solvRadical Q) f hle
  have hsoc : (socle (G ⧸ solvRadical G)).map fb = socle (Q ⧸ solvRadical Q) := by
    rw [← map_derivedLimit_rad hA, ← map_derivedLimit_rad hQ,
      ← LiftAux.map_derivedLimit f hf, Subgroup.map_map, Subgroup.map_map]
    rfl
  have hQ0 := solvRadical_quotient_eq_bot Q
  have hcen : (socle (G ⧸ solvRadical G)).map fb ≤
      Subgroup.centralizer (i.1 : Set (Q ⧸ solvRadical Q)) := by
    rw [socle_eq_iSup, Subgroup.map_iSup]
    refine iSup_le fun j => ?_
    have hfb : ((lift j).map f).map (rad Q) = j.1.map fb := by
      conv_rhs => rw [← map_lift j]
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    rcases map_lift_dichotomy f hf hA j with h | ⟨i', h1, h2⟩
    · rw [h, Subgroup.map_bot] at hfb
      rw [← hfb]
      exact bot_le
    · have hne : i' ≠ i := fun e => hno ⟨j, e ▸ h1⟩
      rw [← hfb, h2]
      intro y hy
      refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      have hc := part_commute hQ0 hne.symm ⟨z, i.2.1 hz⟩ ⟨y, i'.2.1 hy⟩ hz hy
      exact congrArg Subtype.val hc.eq
  refine factor_nonab hQ0 i.2 fun a ha b hb => ?_
  have h1 := hcen (hsoc.ge (i.2.1 hb))
  exact Subgroup.mem_centralizer_iff.mp h1 a ha

/-- Two factors with the same non-trivial image are equal. -/
theorem map_lift_inj {j k : Factors G} {i : Factors Q} (hj : (lift j).map f = lift i)
    (hk : (lift k).map f = lift i) : j = k := by
  by_contra hjk
  have hQ0 := solvRadical_quotient_eq_bot Q
  refine factor_nonab hQ0 i.2 fun a ha b hb => ?_
  have ha' : a ∈ ((lift j).map f).map (rad Q) := by
    rw [hj, map_lift]
    exact ha
  have hb' : b ∈ ((lift k).map f).map (rad Q) := by
    rw [hk, map_lift]
    exact hb
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := ha'
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hb'
  have h1 := comm_mem_radical hjk hx hy
  have h2 : f ⁅x, y⁆ ∈ solvRadical Q :=
    solvRadical_map_le f hf (Subgroup.mem_map_of_mem f h1)
  have h3 : rad Q (f ⁅x, y⁆) = 1 := (QuotientGroup.eq_one_iff _).mpr h2
  rw [map_commutatorElement, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm] at h3
  exact h3

end Transfer

end FactorAux

end CosetCSP
