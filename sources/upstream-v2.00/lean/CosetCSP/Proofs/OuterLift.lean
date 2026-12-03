/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure

/-! # Solvable outer lifts from Sylow normalizers -/

namespace CosetCSP

open Subgroup

/-- A Sylow two-normalizer has a normal two-subgroup with quotient of odd order. -/
private theorem solvable_two_normalizer
    (hFT : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G)
    {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    Group.IsSolvable (normalizer (P : Set G)) := by
  let B := normalizer (P : Set G)
  let Q := (P : Subgroup G).subgroupOf B
  have : Q.Normal := Subgroup.normal_in_normalizer
  let hQ := P.subtype (le_normalizer (H := (P : Subgroup G)))
  have : Group.IsNilpotent Q := hQ.isPGroup'.isNilpotent
  have hodd : Odd (Nat.card (B ⧸ Q)) := by
    rw [← Subgroup.index_eq_card]
    exact Nat.not_even_iff_odd.mp (fun he => hQ.not_dvd_index (even_iff_two_dvd.mp he))
  have := hFT (B ⧸ Q) hodd
  exact Group.isSolvable_of_subgroup_quotient Q

/-- Lemma 4.1(3), using the odd order theorem and solvability of outer automorphism groups. -/
theorem lem_4_1_3_proved
    (hFT : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G)
    (hOut : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range))
    (E : Type) [Group E] [Finite E] [IsSimpleGroup E] (hE : ¬ ∀ a b : E, a * b = b * a)
    (P : Sylow 2 E) :
    Group.IsSolvable (Subgroup.normalizer
      (((P : Subgroup E).map (MulAut.conj : E →* MulAut E) : Subgroup (MulAut E)) :
        Set (MulAut E))) ∧
    (Subgroup.normalizer
      (((P : Subgroup E).map (MulAut.conj : E →* MulAut E) : Subgroup (MulAut E)) :
        Set (MulAut E))).map (QuotientGroup.mk' (MulAut.conj : E →* MulAut E).range) = ⊤ := by
  let c : E →* MulAut E := MulAut.conj
  let N := c.range
  let Q : Sylow 2 N := P.mapSurjective c.rangeRestrict_surjective
  let A := (Q : Subgroup N).map N.subtype
  have hA : A = (P : Subgroup E).map c := by
    change ((P.mapSurjective _ : Sylow 2 N) : Subgroup N).map N.subtype = _
    rw [Sylow.coe_mapSurjective, Subgroup.map_map]
    rfl
  rw [← hA]
  let B := normalizer (A : Set (MulAut E))
  let π := QuotientGroup.mk' N
  have hAB : B ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top Q
  have himg : B.map π = ⊤ := by
    have hh := congrArg (Subgroup.map π) hAB
    simpa only [Subgroup.map_sup, π, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top, (QuotientGroup.mk' N).range_eq_top_of_surjective
        (QuotientGroup.mk'_surjective N)] using hh
  refine ⟨?_, himg⟩
  let U := B.subgroupOf N
  have hU : U = normalizer (Q : Set N) := by
    rw [show U = (normalizer (A : Set (MulAut E))).subgroupOf N from rfl,
      subgroupOf_normalizer_eq (N.map_subtype_le _)]
    congr 1
    exact congrArg SetLike.coe (Subgroup.comap_map_eq_self_of_injective N.subtype_injective _)
  have hsol : Group.IsSolvable U := hU ▸ solvable_two_normalizer hFT Q
  let i : U →* B := (N.subtype.comp U.subtype).codRestrict B fun u => u.property
  have := hOut E
  apply Group.isSolvable_of_ker_le_range i (π.comp B.subtype)
  intro b hb
  have hbN : (b : MulAut E) ∈ N := (QuotientGroup.eq_one_iff _).mp hb
  exact ⟨⟨⟨b, hbN⟩, b.property⟩, rfl⟩


end CosetCSP
