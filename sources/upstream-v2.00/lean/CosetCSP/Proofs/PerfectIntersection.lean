/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure

/-! # Independent corrections in a product of groups -/

namespace CosetCSP

open Subgroup
open scoped Pointwise

/-- A perfect group in all the images of finitely many normal subgroups lies in the
image of their intersection. The range condition includes the empty intersection. -/
theorem perfect_le_map_inf {G P : Type*} [Group G] [Group P] {ι : Type*} (s : Finset ι)
    (f : G →* P) (Q : Subgroup P) (hQ : ⁅Q, Q⁆ = Q) (hr : Q ≤ f.range)
    (D : ι → Subgroup G) (hn : ∀ i, (D i).Normal) (h : ∀ i ∈ s, Q ≤ (D i).map f) :
    Q ≤ (s.inf D).map f := by
  classical
  have main (t : Finset ι) (ht : ∀ i ∈ t, Q ≤ (D i).map f) :
      (t.inf D).Normal ∧ Q ≤ (t.inf D).map f := by
    induction t using Finset.induction_on with
    | empty => simpa [Subgroup.map_top] using hr
    | insert i t _ ih =>
      obtain ⟨hn', hi⟩ := ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
      rw [Finset.inf_insert]
      refine ⟨inferInstance, ?_⟩
      calc
        Q = ⁅Q, Q⁆ := hQ.symm
        _ ≤ ⁅(D i).map f, (t.inf D).map f⁆ := commutator_mono (ht i (Finset.mem_insert_self ..)) hi
        _ = _ := (Subgroup.map_commutator _ _ _).symm
        _ ≤ _ := map_mono (commutator_le_inf _ _)
  exact (main s h).2

namespace SemisimpleLift

variable {X : Type} [DecidableEq X] {K : X → Type} [∀ x, Group (K x)]
variable (B : Finset X → Set (∀ x, K x))

/-- In the binary relation, agreeing at the first coordinate forces agreement at the second. -/
def Determines (y x : X) : Prop :=
  ∀ b ∈ B {x, y}, ∀ c ∈ B {x, y}, b y = c y → b x = c x

/-- For two full coordinates of equal order a functional binary relation is a bijection. -/
theorem determines_swap [∀ x, Finite (K x)] (x y : X) (hcard : Nat.card (K x) = Nat.card (K y))
    (hx : ∀ a : K x, ∃ b ∈ B {x, y}, b x = a)
    (hy : ∀ a : K y, ∃ b ∈ B {x, y}, b y = a) (hd : Determines B y x) : Determines B x y := by
  choose t ht hv using hy
  let f (a : K y) := t a x
  have field (b : ∀ x, K x) (hb : b ∈ B {x, y}) : f (b y) = b x :=
    hd _ (ht _) _ hb (hv _)
  have hsur : Function.Surjective f := fun a => by
    obtain ⟨b, hb, rfl⟩ := hx a
    exact ⟨b y, field b hb⟩
  have hinj := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsur, hcard.symm⟩).1
  intro b hb c hc h
  rw [Finset.pair_comm y x] at hb hc
  exact hinj ((field b hb).trans (h.trans (field c hc).symm))

variable {B} {T : Finset X}

private theorem diff_mem {A : Subgroup (∀ x, K x)} {t b c : ∀ x, K x}
    (hb : b ∈ t • (A : Set (∀ x, K x))) (hc : c ∈ t • (A : Set (∀ x, K x))) : b⁻¹ * c ∈ A := by
  obtain ⟨v, hv, rfl⟩ := hb
  obtain ⟨w, hw, rfl⟩ := hc
  simpa [smul_eq_mul, mul_assoc] using A.mul_mem (A.inv_mem hv) hw

/-- Prescribe one perfect monolith coordinate while fixing any finite list of coordinates
that do not determine it. Each unwanted coordinate cuts out a normal kernel. -/
theorem correction {u : X} (hu : u ∈ T) (V : Finset X)
    (hV : V ⊆ T) (hind : ∀ y ∈ V, ¬ Determines B y u)
    (extend : ∀ W ⊆ T, ∀ s ∈ B W, ∃ b ∈ B T, ∀ x ∈ W, b x = s x)
    (full : ∀ a : K u, ∃ b ∈ B {u}, b u = a)
    (Q : Subgroup (K u)) (hp : ⁅Q, Q⁆ = Q)
    (hmin : ∀ N : Subgroup (K u), N.Normal → N ≠ ⊥ → Q ≤ N)
    (A : Subgroup (∀ x, K x)) (t : ∀ x, K x) (hcos : B T = t • (A : Set (∀ x, K x)))
    (m : K u) (hm : m ∈ Q) : ∃ h ∈ A, h u = m ∧ ∀ y ∈ V, h y = 1 := by
  classical
  let ev (y : X) := (Pi.evalMonoidHom K y).comp A.subtype
  have htmem : t ∈ B T := by rw [hcos, Set.mem_smul_set_iff_inv_smul_mem]; simp [smul_eq_mul]
  have sur : Function.Surjective (ev u) := by
    intro a
    obtain ⟨s, hs, hsa⟩ := full (t u * a)
    obtain ⟨b, hb, hag⟩ := extend {u} (Finset.singleton_subset_iff.mpr hu) s hs
    refine ⟨⟨t⁻¹ * b, diff_mem (hcos ▸ htmem) (hcos ▸ hb)⟩, ?_⟩
    change (t u)⁻¹ * b u = a
    rw [hag u (by simp), hsa, inv_mul_cancel_left]
  have one (y : X) (hy : y ∈ V) : Q ≤ (ev y).ker.map (ev u) := by
    apply hmin _ ((ev y).normal_ker.map _ sur)
    intro hz
    have nd := hind y hy
    unfold Determines at nd
    push Not at nd
    obtain ⟨b, hb, c, hc, hby, hbc⟩ := nd
    have hsub : ({u,y} : Finset X) ⊆ T :=
      Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (hV hy))
    obtain ⟨b', hb', eb⟩ := extend _ hsub b hb
    obtain ⟨c', hc', ec⟩ := extend _ hsub c hc
    let a : A := ⟨b'⁻¹ * c', diff_mem (hcos ▸ hb') (hcos ▸ hc')⟩
    have hay : a ∈ (ev y).ker := by
      change (b' y)⁻¹ * c' y = 1
      rw [eb y (by simp), ec y (by simp), hby, inv_mul_cancel]
    have hau := Subgroup.mem_bot.mp (hz ▸ Subgroup.mem_map_of_mem (ev u) hay)
    change (b' u)⁻¹ * c' u = 1 at hau
    rw [eb u (by simp), ec u (by simp), inv_mul_eq_one] at hau
    exact hbc hau
  have hr : Q ≤ (ev u).range := by rw [(ev u).range_eq_top_of_surjective sur]; exact le_top
  obtain ⟨d, hd, eqm⟩ := perfect_le_map_inf V (ev u) Q hp hr
    (fun y => (ev y).ker) (fun y => (ev y).normal_ker) one hm
  refine ⟨d, d.property, eqm, fun y hy => ?_⟩
  exact (Finset.inf_le (f := fun y => (ev y).ker) hy) hd

end SemisimpleLift



end CosetCSP
