/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure

/-! # Solvable radicals, socles and closure of Phase A -/

namespace CosetCSP

open Subgroup

variable {G H : Type*} [Group G] [Group H]

theorem le_solvRadical (N : Subgroup G) (hn : N.Normal) (hs : Group.IsSolvable N) :
    N ≤ solvRadical G :=
  le_iSup (fun i : {N : Subgroup G // N.Normal ∧ Group.IsSolvable N} => i.val) ⟨N, hn, hs⟩

private theorem solvable_sup (A B : Subgroup G) [A.Normal] [Group.IsSolvable A]
    [Group.IsSolvable B] : Group.IsSolvable (A ⊔ B : Subgroup G) := by
  let q := QuotientGroup.mk' A
  have hb : Group.IsSolvable (B.map q) :=
    Group.isSolvable_of_surjective (q.subgroupMap_surjective B)
  have hs : (A ⊔ B).map q = B.map q := by simp [q, Subgroup.map_sup]
  have : Group.IsSolvable ((A ⊔ B).map q) := hs ▸ hb
  apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion (le_sup_left : A ≤ A ⊔ B))
    (q.subgroupMap (A ⊔ B))
  intro x hx
  have hxA : (x : G) ∈ A := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx)
  exact ⟨⟨x, hxA⟩, rfl⟩

/-- The solvable radical is the largest normal solvable subgroup. -/
theorem text_solvRadical_proved (G : Type) [Group G] [Finite G] :
    Group.IsSolvable (solvRadical G) ∧
      ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ solvRadical G := by
  obtain ⟨A, ⟨ha, hs⟩, hmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
    {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} ⟨⊥, inferInstance, inferInstance⟩
  have eqA : solvRadical G = A := by
    refine le_antisymm (iSup_le fun ⟨B, hb, hbs⟩ => ?_) (le_solvRadical A ha hs)
    have h := hmax (A ⊔ B) ⟨inferInstance, solvable_sup A B⟩
    have he : A = A ⊔ B := (le_sup_left : A ≤ A ⊔ B).eq_of_not_lt h
    exact le_sup_right.trans he.ge
  exact ⟨eqA ▸ hs, le_solvRadical⟩

/-- In a finite group the derived limit is a term of the derived series. -/
theorem exists_derivedLimit_eq (G : Type*) [Group G] [Finite G] :
    ∃ n, derivedLimit G = derivedSeries G n := by
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition (derivedSeries_antitone (G := G))
  refine ⟨n, le_antisymm (iInf_le _ n) (le_iInf fun m => ?_)⟩
  rcases le_total n m with h | h
  · exact (hn m h).le
  · exact derivedSeries_antitone G h

/-- The derived limit is the least normal subgroup with solvable quotient. -/
theorem text_derivedLimit_proved (G : Type) [Group G] [Finite G] :
    Group.IsSolvable (G ⧸ derivedLimit G) ∧
      ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable (G ⧸ N) → derivedLimit G ≤ N := by
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq G
  refine ⟨⟨n, ?_⟩, fun N _ hs => ?_⟩
  · rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _) n, ← hn, QuotientGroup.map_mk'_self]
  · obtain ⟨m, hm⟩ := hs.solvable
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N) m, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at hm
    exact (iInf_le _ m).trans hm

theorem solvRadical_map_le (f : G →* H) (hf : Function.Surjective f) :
    (solvRadical G).map f ≤ solvRadical H := by
  rw [solvRadical, Subgroup.map_iSup]
  refine iSup_le fun ⟨N, hn, hs⟩ => le_solvRadical _ (hn.map f hf) ?_
  exact Group.isSolvable_of_surjective (f.subgroupMap_surjective N)

/-- A nontrivial image of a minimal normal subgroup under a surjection is minimal normal. -/
theorem minimalNormal_map {N : Subgroup G} (hN : IsMinimalNormal N) (f : G →* H)
    (hf : Function.Surjective f) (hne : N.map f ≠ ⊥) : IsMinimalNormal (N.map f) := by
  obtain ⟨hn, _, hmin⟩ := hN
  refine ⟨hn.map f hf, hne, fun M hm hle => ?_⟩
  have hmap : (N ⊓ M.comap f).map f = M := by
    apply le_antisymm (map_le_iff_le_comap.mpr inf_le_right)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hle hy
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  rcases hmin (N ⊓ M.comap f) inferInstance inf_le_left with h | h
  · exact Or.inl (by rw [← hmap, h, Subgroup.map_bot])
  · exact Or.inr (by rw [← hmap, h])

theorem socle_map_le (f : G →* H) (hf : Function.Surjective f) : (socle G).map f ≤ socle H := by
  rw [socle, Subgroup.map_iSup]
  refine iSup_le fun ⟨N, hN⟩ => ?_
  by_cases hb : N.map f = ⊥
  · simp [hb]
  · exact le_iSup (fun i : {N : Subgroup H // IsMinimalNormal N} => i.val)
      ⟨_, minimalNormal_map hN f hf hb⟩

/-- A surjection maps the preimage of the radical quotient's socle into its counterpart. -/
theorem socleLift_map_le (f : G →* H) (hf : Function.Surjective f) :
    (socleLift G).map f ≤ socleLift H := by
  let q := QuotientGroup.map (solvRadical G) (solvRadical H) f
    (map_le_iff_le_comap.mp (solvRadical_map_le f hf))
  have hq : Function.Surjective q := QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective _).comp hf) _
  exact map_le_iff_le_comap.mpr fun _ hx => (map_le_iff_le_comap.mp (socle_map_le q hq)) hx

/-- The outer quotient is the quotient of the radical-free group by its socle. -/
theorem text_outer_quotient_iso_proved (G : Type) [Group G] :
    Nonempty ((G ⧸ socleLift G) ≃* ((G ⧸ solvRadical G) ⧸ socle (G ⧸ solvRadical G))) := by
  let q := QuotientGroup.mk' (solvRadical G)
  let t := QuotientGroup.mk' (socle (G ⧸ solvRadical G))
  have hk : (t.comp q).ker = socleLift G := by rw [← MonoidHom.comap_ker]; simp [t, q, socleLift]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((QuotientGroup.mk'_surjective _).comp
      (QuotientGroup.mk'_surjective _)))⟩

private theorem outer_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hs : OuterSocleQuotientSolvable G) : OuterSocleQuotientSolvable H := by
  have : Group.IsSolvable (G ⧸ socleLift G) := hs
  exact Group.isSolvable_of_surjective (QuotientGroup.map_surjective_of_surjective
    (socleLift G) (socleLift H) f ((QuotientGroup.mk'_surjective _).comp hf)
    (map_le_iff_le_comap.mp (socleLift_map_le f hf)))

theorem text_phaseA_subgroup_proved (K : Type) [Group K] (hK : IsPhaseA K) (H : Subgroup K) :
    IsPhaseA H := by
  intro U
  let e := U.equivMapOfInjective H.subtype H.subtype_injective
  exact outer_of_surjective e.symm.toMonoidHom e.symm.surjective (hK _)

theorem lem_4_9_subgroup_proved (K : Type) [Group K] (hK : IsPhaseA K) (H : Subgroup K) :
    IsPhaseA H := text_phaseA_subgroup_proved K hK H

theorem phaseA_of_surjective (f : G →* H) (hf : Function.Surjective f) (hG : IsPhaseA G) :
    IsPhaseA H := by
  intro U
  let j : U.comap f →* U := (f.comp (U.comap f).subtype).codRestrict U fun x => x.property
  apply outer_of_surjective j _ (hG _)
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, hy⟩, rfl⟩

theorem lem_4_9_quotient_proved (K : Type) [Group K] [Finite K] (hK : IsPhaseA K) (N : Subgroup K)
    [N.Normal] : IsPhaseA (K ⧸ N) := phaseA_of_surjective _ (QuotientGroup.mk'_surjective N) hK

/-- A subdirect relation to a Phase-A group contains the Phase-B group's monolith
in the kernel of the other coordinate. -/
theorem lem_4_9_decoupling_proved (Kt P : Type) [Group Kt] [Finite Kt] [Group P] [Finite P]
    (hB : IsPhaseB Kt) (Mt : Subgroup Kt) (hMt : IsMinimalNormal Mt)
    (hmono : ∀ N : Subgroup Kt, IsMinimalNormal N → N = Mt)
    (hnonab : ¬ ∀ a ∈ Mt, ∀ b ∈ Mt, a * b = b * a) (hP : IsPhaseA P)
    (D : Subgroup (Kt × P)) (h₁ : ∀ a : Kt, ∃ d ∈ D, d.1 = a) (h₂ : ∀ b : P, ∃ d ∈ D, d.2 = b) :
    ∀ m ∈ Mt, ((m, 1) : Kt × P) ∈ D := by
  let a := (MonoidHom.fst Kt P).comp D.subtype
  let b := (MonoidHom.snd Kt P).comp D.subtype
  have ha : Function.Surjective a := fun x => by
    obtain ⟨d, hd, hx⟩ := h₁ x
    exact ⟨⟨d, hd⟩, hx⟩
  have hb : Function.Surjective b := fun y => by
    obtain ⟨d, hd, hy⟩ := h₂ y
    exact ⟨⟨d, hd⟩, hy⟩
  let N := b.ker.map a
  have hn : N.Normal := b.normal_ker.map a ha
  have hne : N ≠ ⊥ := by
    intro he
    have hk : b.ker ≤ a.ker := (Subgroup.map_eq_bot_iff _).mp he
    let q := QuotientGroup.lift b.ker a hk
    have hq : Function.Surjective q := QuotientGroup.lift_surjective_of_surjective _ _ ha _
    let e := QuotientGroup.quotientKerEquivOfSurjective b hb
    exact hB (phaseA_of_surjective (q.comp e.symm.toMonoidHom) (hq.comp e.symm.surjective) hP)
  obtain ⟨M, ⟨hm, hmne, hle⟩, hmin⟩ := (wellFounded_lt (α := Subgroup Kt)).has_min
    {M : Subgroup Kt | M.Normal ∧ M ≠ ⊥ ∧ M ≤ N} ⟨N, hn, hne, le_rfl⟩
  have eqM := hmono M ⟨hm, hmne, fun V hv hVM => by
    by_cases h : V = ⊥
    · exact Or.inl h
    · exact Or.inr (by_contra fun hh => hmin V ⟨hv, h, hVM.trans hle⟩ (lt_of_le_of_ne hVM hh))⟩
  intro m hm
  obtain ⟨d, hd, hdm⟩ := hle (eqM.symm ▸ hm)
  exact (show ((d : Kt × P).1, (d : Kt × P).2) ∈ D from d.property) |> fun h => by
    change (d : Kt × P).1 = m at hdm
    change (d : Kt × P).2 = 1 at hd
    rwa [hdm, hd] at h


end CosetCSP
