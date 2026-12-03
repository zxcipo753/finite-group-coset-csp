/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic
import CosetCSP.Defs.Groups
import CosetCSP.Defs.Structure

/-!
# Monolith slots, used by the Phase-B lifting theorems

The data and the conditions of Theorems 4.10 and 4.11: on a group `H`, finitely many normal
subgroups `N_j` (the kernels of the slot quotients `H̃_j = H / N_j`) and a normal subgroup `A`. The
monolith `M̃_j` of a monolithic slot quotient is its socle.
-/

namespace CosetCSP

/-- The slot data on a group `H`: the number `r` of slots, the normal subgroups `N_j` and the normal
subgroup `A`. -/
structure SlotData (H : Type) [Group H] where
  /-- The number `r` of slots. -/
  count : ℕ
  /-- The normal subgroup `N_j`. -/
  kernel : Fin count → Subgroup H
  /-- Every `N_j` is normal. -/
  kernel_normal : ∀ j, (kernel j).Normal
  /-- The normal subgroup `A`. -/
  aux : Subgroup H
  /-- `A` is normal. -/
  aux_normal : aux.Normal

namespace SlotData

instance instKernelNormal {H : Type} [Group H] (S : SlotData H) (j : Fin S.count) :
    (S.kernel j).Normal :=
  S.kernel_normal j

instance instAuxNormal {H : Type} [Group H] (S : SlotData H) : S.aux.Normal :=
  S.aux_normal

/-- `N^tot`, the intersection of all the `N_j`. -/
def total {H : Type} [Group H] (S : SlotData H) : Subgroup H :=
  ⨅ j, S.kernel j

/-- The structural conditions on the slot data of one group, over the class `FA` of the Phase-A
groups of the family: `r ≥ 1`; the `N_j` are pairwise distinct; every slot quotient `H / N_j` is a
monolithic Phase-B group whose monolith is non-abelian; `H / A` belongs to `FA`; and `N^tot ∩ A` is
solvable. -/
structure Admissible {H : Type} [Group H] (S : SlotData H) (FA : GroupClass) : Prop where
  /-- There is at least one slot. -/
  count_pos : 0 < S.count
  /-- The kernels are pairwise distinct. -/
  kernel_injective : Function.Injective S.kernel
  /-- Every slot quotient is a Phase-B group. -/
  phaseB : ∀ j, IsPhaseB (H ⧸ S.kernel j)
  /-- Every slot quotient is monolithic. -/
  monolithic : ∀ j, IsMonolithic (H ⧸ S.kernel j)
  /-- The monolith of every slot quotient is non-abelian. -/
  nonabelian : ∀ j, ¬ ∀ a ∈ socle (H ⧸ S.kernel j), ∀ b ∈ socle (H ⧸ S.kernel j), a * b = b * a
  /-- The quotient by `A` belongs to the Phase-A class. -/
  quotient_aux : FA (H ⧸ S.aux)
  /-- `N^tot ∩ A` is solvable. -/
  solvable_total_aux : Group.IsSolvable (S.total ⊓ S.aux : Subgroup H)

/-- Goursat Non-Quotient from `S` to `S'`: no slot quotient of `S'` is a quotient of a slot quotient
of `S` taken modulo its monolith. -/
def NonQuotient {H H' : Type} [Group H] [Group H'] (S : SlotData H) (S' : SlotData H') : Prop :=
  ∀ (j : Fin S.count) (j' : Fin S'.count)
    (f : (H ⧸ S.kernel j) ⧸ socle (H ⧸ S.kernel j) →* H' ⧸ S'.kernel j'), ¬ Function.Surjective f

/-- The perfect monolith lift `L_j`: the derived limit of the intersection of the preimage of the
monolith of the `j`-th slot quotient, of `A`, and of all the other `N_{j'}`. -/
def monolithLift {H : Type} [Group H] (S : SlotData H) (j : Fin S.count) : Subgroup H :=
  (derivedLimit
      ((socle (H ⧸ S.kernel j)).comap (QuotientGroup.mk' (S.kernel j)) ⊓ S.aux ⊓
        ⨅ (j' : Fin S.count) (_ : j' ≠ j), S.kernel j' : Subgroup H)).map (Subgroup.subtype _)

/-- The slot quotients of `S` are covered by the joint supplement family `(T, Q)`, relative to the
class `FA`: every slot quotient is isomorphic to a model `T t`, and for every choice of such
isomorphisms the joint preimage of the chosen supplements `Q t` belongs to `FA`. -/
def Covered {H : Type} [Group H] (S : SlotData H) (FA : GroupClass) {τ : Type} (T : τ → Type)
    [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t)) : Prop :=
  ∃ cls : Fin S.count → τ, (∀ j, Nonempty (T (cls j) ≃* H ⧸ S.kernel j)) ∧
    ∀ iso : ∀ j, T (cls j) ≃* H ⧸ S.kernel j,
      FA (⨅ j, ((Q (cls j)).map (iso j).toMonoidHom).comap (QuotientGroup.mk' (S.kernel j)) :
        Subgroup H)

/-- A perfect monolith lift is a normal subgroup. -/
instance monolithLift_normal {H : Type} [Group H] (S : SlotData H) (j : Fin S.count) :
    (S.monolithLift j).Normal := by
  have : (⨅ (j' : Fin S.count) (_ : j' ≠ j), S.kernel j').Normal :=
    Subgroup.normal_iInf_normal fun j' => Subgroup.normal_iInf_normal fun _ => S.kernel_normal j'
  have : (derivedLimit
      ((socle (H ⧸ S.kernel j)).comap (QuotientGroup.mk' (S.kernel j)) ⊓ S.aux ⊓
        ⨅ (j' : Fin S.count) (_ : j' ≠ j), S.kernel j' : Subgroup H)).Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
    unfold derivedLimit
    rw [Subgroup.comap_iInf]
    exact iInf_congr fun n =>
      Subgroup.characteristic_iff_comap_eq.mp (derivedSeries_characteristic _ n) φ
  unfold monolithLift
  exact ConjAct.normal_of_characteristic_of_normal

/-- `L_tot`, the product of all the perfect monolith lifts. -/
def liftTotal {H : Type} [Group H] (S : SlotData H) : Subgroup H :=
  ⨆ j, S.monolithLift j

instance liftTotal_normal {H : Type} [Group H] (S : SlotData H) : S.liftTotal.Normal := by
  unfold liftTotal
  infer_instance

/-- Hypothesis (H3) of Theorem 4.11 for slot data on a group `H`, over a class `FA` of Phase-A
groups: `r ≥ 1`; the `N_j` are pairwise distinct; every slot quotient `H / N_j` is a monolithic
Phase-B group with non-abelian monolith, and none is a quotient of a slot quotient taken modulo its
monolith; `H / A` is Phase A and belongs to `FA`; every slot quotient modulo its monolith is Phase A;
`H / L_tot` is Phase A; `N^tot ∩ A` is solvable; and, with `L_e` the perfect monolith lifts and
`R = N^tot`, `[L_e, L_e'] ≤ O_p(H)` for `e ≠ e'` and `[L_e, R] ≤ O_p(H)`. -/
structure Hypothesis3 {H : Type} [Group H] (S : SlotData H) (p : ℕ) (FA : GroupClass) : Prop where
  /-- There is at least one slot. -/
  count_pos : 0 < S.count
  /-- The kernels are pairwise distinct. -/
  kernel_injective : Function.Injective S.kernel
  /-- Every slot quotient is a Phase-B group. -/
  phaseB : ∀ j, IsPhaseB (H ⧸ S.kernel j)
  /-- Every slot quotient is monolithic. -/
  monolithic : ∀ j, IsMonolithic (H ⧸ S.kernel j)
  /-- The monolith of every slot quotient is non-abelian. -/
  nonabelian : ∀ j, ¬ ∀ a ∈ socle (H ⧸ S.kernel j), ∀ b ∈ socle (H ⧸ S.kernel j), a * b = b * a
  /-- No slot quotient is a quotient of a slot quotient taken modulo its monolith. -/
  nonQuotient : S.NonQuotient S
  /-- The quotient by `A` is Phase A. -/
  phaseA_aux : IsPhaseA (H ⧸ S.aux)
  /-- The quotient by `A` belongs to the class. -/
  quotient_aux : FA (H ⧸ S.aux)
  /-- Every slot quotient modulo its monolith is Phase A. -/
  phaseA_slot : ∀ j, IsPhaseA ((H ⧸ S.kernel j) ⧸ socle (H ⧸ S.kernel j))
  /-- The quotient by the product of the perfect monolith lifts is Phase A. -/
  phaseA_liftTotal : IsPhaseA (H ⧸ S.liftTotal)
  /-- `N^tot ∩ A` is solvable. -/
  solvable_total_aux : Group.IsSolvable (S.total ⊓ S.aux : Subgroup H)
  /-- Distinct perfect monolith lifts commute modulo `O_p(H)`. -/
  lift_lift : ∀ e e', e ≠ e' → ⁅S.monolithLift e, S.monolithLift e'⁆ ≤ pCore p H
  /-- Every perfect monolith lift commutes with `N^tot` modulo `O_p(H)`. -/
  lift_total : ∀ e, ⁅S.monolithLift e, S.total⁆ ≤ pCore p H

end SlotData

/-- The group `H` carries slot data satisfying Hypothesis (H3) over the class `FA`, whose joint
preimages of the supplements `(T, Q)` lie in `FA`. -/
def HasStructuredSlots (H : Type) [Group H] (p : ℕ) (FA : GroupClass) {τ : Type} (T : τ → Type)
    [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t)) : Prop :=
  ∃ S : SlotData H, S.Hypothesis3 p FA ∧ S.Covered FA T Q

/-- The class `F_A` of a family: the groups isomorphic to a Phase-A member of the family. -/
def phaseAClass {ι : Type} (G : ι → Type) [∀ i, Group (G i)] : GroupClass :=
  fun (K : Type) [Group K] => ∃ i, IsPhaseA (G i) ∧ Nonempty (K ≃* G i)

end CosetCSP
