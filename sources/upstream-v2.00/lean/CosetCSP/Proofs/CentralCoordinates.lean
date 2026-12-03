/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Polynomials

/-! # Coordinates along a central series with prime-order factors -/

namespace CosetCSP

namespace CentralCoordinates

variable {G : Type} [Group G]

/-- A nontrivial finite group of prime-power order contains a central subgroup of order `p`. -/
private theorem central_prime_subgroup (p L : ℕ) [Fact p.Prime] [Finite G]
    (hG : Nat.card G = p ^ (L + 1)) :
    ∃ N : Subgroup G, N ≤ Subgroup.center G ∧ Nat.card N = p := by
  have hp : p.Prime := Fact.out
  have hpG := IsPGroup.of_card hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hG]
    exact Nat.one_lt_pow (by omega) hp.one_lt)
  have := hpG.center_nontrivial
  have hdiv := (hpG.to_subgroup (Subgroup.center G)).card_eq_or_dvd
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (hdiv.resolve_left Finite.one_lt_card.ne')
  exact ⟨Subgroup.zpowers (z : G), (Subgroup.zpowers_le).mpr z.property,
    (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe z).trans hz)⟩

variable (N : Subgroup G) [N.Normal]

/-- Representatives for the quotient, with the identity chosen above the identity coset. -/
private theorem normalized_section :
    ∃ s : G ⧸ N → G, s 1 = 1 ∧ Function.RightInverse s (QuotientGroup.mk' N) := by
  classical
  obtain ⟨t, ht⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  refine ⟨fun a => if a = 1 then 1 else t a, by simp, fun a => ?_⟩
  by_cases h : a = 1
  · simp [h]
  · simpa [h] using ht a

variable {N} (s : G ⧸ N → G) (hs : Function.RightInverse s (QuotientGroup.mk' N))

/-- After removing the chosen representative, the remaining factor belongs to the kernel. -/
private def remainder (x : G) : N :=
  ⟨(s (QuotientGroup.mk' N x))⁻¹ * x, (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' N _ = 1
    rw [map_mul, map_inv, hs]
    simp)⟩

private theorem reconstruct (x : G) :
    s (QuotientGroup.mk' N x) * (remainder s hs x : G) = x := by
  simp [remainder]

private theorem remainder_mul_kernel (x : G) (n : N) :
    remainder s hs (x * n) = remainder s hs x * n := by
  apply Subtype.ext
  simp [remainder, mul_assoc]

private theorem remainder_mul (hc : N ≤ Subgroup.center G) (x y : G) :
    remainder s hs (x * y) =
      remainder s hs (s (QuotientGroup.mk' N x) * s (QuotientGroup.mk' N y)) *
        (remainder s hs x * remainder s hs y) := by
  let π := QuotientGroup.mk' N
  let a := remainder s hs x
  let b := remainder s hs y
  have hcomm := Subgroup.mem_center_iff.mp (hc a.property) (s (π y))
  have hxy : x * y = (s (π x) * s (π y)) * ((a * b : N) : G) := calc
    x * y = (s (π x) * (a : G)) * (s (π y) * (b : G)) := by
      rw [reconstruct, reconstruct]
    _ = (s (π x) * s (π y)) * ((a * b : N) : G) := by
      simp only [Subgroup.coe_mul, mul_assoc]
      rw [← mul_assoc (a : G), ← hcomm, mul_assoc]
  exact (congrArg (remainder s hs) hxy).trans (remainder_mul_kernel s hs _ _)

private def splitEquiv : G ≃ (G ⧸ N) × N where
  toFun x := (QuotientGroup.mk' N x, remainder s hs x)
  invFun u := s u.1 * u.2
  left_inv := reconstruct s hs
  right_inv := by
    rintro ⟨a, n⟩
    have ha : ((s a : G) : G ⧸ N) = a := hs a
    apply Prod.ext
    · change QuotientGroup.mk' N (s a * n) = a
      simp [ha]
    · change remainder s hs (s a * n) = n
      apply Subtype.ext
      simp [remainder, ha]

include hs in
/-- Adjoin the coordinate of a central kernel. Its multiplication correction is the
kernel component of the product of the chosen representatives in the quotient. -/
private theorem lift_coordinates {L p : ℕ} (hc : N ≤ Subgroup.center G)
    (θ : N ≃* Multiplicative (ZMod p)) (s1 : s 1 = 1)
    (b : (G ⧸ N) ≃ (Fin L → ZMod p)) (hb : IsCentralSeriesCoordinates p b) :
    ∃ e : G ≃ (Fin (L + 1) → ZMod p), IsCentralSeriesCoordinates p e := by
  let π := QuotientGroup.mk' N
  let z := remainder s hs
  let digit : N ≃ ZMod p := θ.toEquiv.trans Multiplicative.toAdd
  have digit_one : digit 1 = 0 := congrArg Multiplicative.toAdd θ.map_one
  have digit_mul (a d : N) : digit (a * d) = digit a + digit d :=
    congrArg Multiplicative.toAdd (θ.map_mul a d)
  let e := (splitEquiv s hs).trans <| (b.prodCongr digit).trans <|
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (L + 1) => ZMod p))
  have early (x : G) (i : Fin L) : e x i.castSucc = b (π x) i := by
    change Fin.snoc (α := fun _ => ZMod p) (b (π x)) (digit (z x)) i.castSucc = _
    exact Fin.snoc_castSucc _ _ _
  have last (x : G) : e x (Fin.last L) = digit (z x) := by
    change Fin.snoc (α := fun _ => ZMod p) (b (π x)) (digit (z x)) (Fin.last L) = _
    exact Fin.snoc_last _ _
  obtain ⟨b1, ⟨ω, hω, bmul⟩, bcomm⟩ := hb
  have e1 : e 1 = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hz1 : z 1 = 1 := Subtype.ext (by simp [z, remainder, s1])
      rw [last, hz1, digit_one]
      rfl
    · rw [early, map_one, b1]
      rfl
  let init (a : Fin (L + 1) → ZMod p) : Fin L → ZMod p := fun i => a i.castSucc
  have init_e (x : G) : init (e x) = b (π x) := funext (early x)
  let correction (a d : Fin (L + 1) → ZMod p) :=
    digit (z (s (b.symm (init a)) * s (b.symm (init d))))
  let Ω (j : Fin (L + 1)) (a d : Fin (L + 1) → ZMod p) : ZMod p :=
    Fin.lastCases (correction a d) (fun i => ω i (init a) (init d)) j
  refine ⟨e, e1, ⟨Ω, ?_, ?_⟩, ?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last =>
      intro a a' d d' ha hd
      have h₁ : init a = init a' := funext fun i => ha _ i.castSucc_lt_last
      have h₂ : init d = init d' := funext fun i => hd _ i.castSucc_lt_last
      simp [Ω, correction, h₁, h₂]
    | cast i =>
      intro a a' d d' ha hd
      simp only [Ω, Fin.lastCases_castSucc]
      exact hω i _ _ _ _ (fun k hk => ha k.castSucc hk) (fun k hk => hd k.castSucc hk)
  · intro x y j
    induction j using Fin.lastCases with
    | last =>
      simp only [last, Ω, Fin.lastCases_last, correction, init_e, Equiv.symm_apply_apply]
      rw [show z (x * y) = _ from remainder_mul s hs hc x y, digit_mul, digit_mul]
      dsimp only [z, π]
      abel
    | cast i =>
      simpa only [early, map_mul, Ω, Fin.lastCases_castSucc, init_e] using
        bmul (π x) (π y) i
  · intro j
    induction j using Fin.lastCases with
    | last =>
      intro x y hy i _
      have hby : b (π y) = 0 := funext fun k => (early y k).symm.trans (hy _ k.castSucc_lt_last)
      have hπ : π y = 1 := b.injective (hby.trans b1.symm)
      have hcen := hc ((QuotientGroup.eq_one_iff y).mp hπ)
      have hcxy := Subgroup.mem_center_iff.mp hcen x
      rw [hcxy, mul_inv_cancel_right, mul_inv_cancel, e1]
      rfl
    | cast j =>
      intro x y hy i hi
      induction i using Fin.lastCases with
      | last => exact False.elim ((not_le_of_gt j.castSucc_lt_last) hi)
      | cast i =>
        rw [early]
        simp only [map_mul, map_inv]
        exact bcomm j (π x) (π y) (fun k hk => (early y k).symm.trans (hy k.castSucc hk)) i hi

end CentralCoordinates

open CentralCoordinates in
/-- Coordinates in cyclic central factors of a finite group of prime-power order. -/
theorem thm_2_4_1_coordinates_proved (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (L : ℕ)
    (hG : Nat.card G = p ^ L) :
    ∃ e : G ≃ (Fin L → ZMod p), IsCentralSeriesCoordinates p e := by
  induction L generalizing G with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hG)).1
    let e : G ≃ (Fin 0 → ZMod p) :=
      equivOfSubsingletonOfSubsingleton (fun _ => 0) (fun _ => 1)
    exact ⟨e, Subsingleton.elim _ _, ⟨fun j => j.elim0, fun j => j.elim0,
      fun _ _ j => j.elim0⟩, fun j => j.elim0⟩
  | succ L ih =>
    obtain ⟨N, hc, hN⟩ := central_prime_subgroup p L hG
    have := Subgroup.normal_of_le_center hc
    have hp : p.Prime := Fact.out
    have hQ : Nat.card (G ⧸ N) = p ^ L := by
      have h := N.card_eq_card_quotient_mul_card_subgroup
      rw [hG, hN, pow_succ] at h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h.symm
    obtain ⟨b, hb⟩ := ih (G ⧸ N) hQ
    obtain ⟨s, s1, hs⟩ := normalized_section N
    have θ : N ≃* Multiplicative (ZMod p) := by
      exact (zmodCyclicMulEquiv (isCyclic_of_prime_card hN)).symm.trans
        (ZMod.ringEquivCongr hN).toAddEquiv.toMultiplicative
    exact lift_coordinates s hs hc θ s1 b hb

end CosetCSP
