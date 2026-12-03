/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib
import CosetCSP.Defs.Groups
import CosetCSP.Proofs.HallSolvable

/-!
# Minimal normal subgroups of finite groups

A non-trivial finite solvable group has a minimal normal subgroup which is abelian of prime
exponent `p`. If such a subgroup `N` is not central, the quotient by the centralizer of `N` is
non-trivial and has no non-trivial normal `p`-subgroup.
-/

namespace CosetCSP

open Subgroup

namespace MinimalNormal

variable {Γ : Type*} [Group Γ]

/-- If the normal subgroup `N` is not central, then the quotient of the group by the centralizer
of `N` is non-trivial. -/
theorem nontrivial_quotient_centralizer (N : Subgroup Γ) [N.Normal] (hnc : ¬ N ≤ center Γ) :
    Nontrivial (Γ ⧸ centralizer (N : Set Γ)) := by
  obtain ⟨n, hnN, hn⟩ := IsConcreteLE.not_le_iff_exists.mp hnc
  rw [mem_center_iff, not_forall] at hn
  obtain ⟨g, hg⟩ := hn
  refine ⟨⟨(g : Γ ⧸ centralizer (N : Set Γ)), 1, fun h => hg ?_⟩⟩
  exact (mem_centralizer_iff.mp ((QuotientGroup.eq_one_iff g).mp h) n hnN).symm

/-- The order of a non-trivial subgroup of exponent `p`, with `p` prime, is divisible by `p`. -/
theorem prime_dvd_card (p : ℕ) [Fact p.Prime] (N : Subgroup Γ) (hN : N ≠ ⊥)
    (hp : ∀ a ∈ N, a ^ p = 1) : p ∣ Nat.card N := by
  obtain ⟨x, hxN, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hN
  have hord : orderOf x = p := orderOf_eq_prime (hp x hxN) hx1
  have hdvd : orderOf x ∣ Nat.card N := N.orderOf_dvd_natCard hxN
  rwa [hord] at hdvd

/-- Let `N` be a normal subgroup of a finite group, of order divisible by the prime `p`, and let
`Q` be a `p`-subgroup of the quotient by the centralizer of `N`. Then some element `b ≠ 1` of `N`
commutes with every element of the preimage of `Q`. -/
theorem exists_ne_one_mem_centralizer_comap (p : ℕ) [Fact p.Prime] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hdvd : p ∣ Nat.card N)
    (Q : Subgroup (Γ ⧸ centralizer (N : Set Γ))) (hQ : IsPGroup p Q) :
    ∃ b ∈ N, b ≠ 1 ∧
      b ∈ centralizer (Q.comap (QuotientGroup.mk' (centralizer (N : Set Γ))) : Set Γ) := by
  have hker : centralizer (N : Set Γ) ≤ (MulAut.conjNormal (H := N)).ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext n
    rw [MulAut.conjNormal_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
    exact (mem_centralizer_iff.mp hg n n.2).symm
  let act : Γ ⧸ centralizer (N : Set Γ) →* MulAut N :=
    QuotientGroup.lift (centralizer (N : Set Γ)) MulAut.conjNormal hker
  let _ : MulAction Q N := MulAction.compHom N (act.comp Q.subtype)
  have hone : (1 : N) ∈ MulAction.fixedPoints Q N := fun g => map_one (act g.1)
  obtain ⟨b, hb, hb1⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd hone
  refine ⟨b.1, b.2, fun h => hb1 (Subtype.ext h.symm), ?_⟩
  refine mem_centralizer_iff.mpr fun x hx => ?_
  have hfix : MulAut.conjNormal x b = b := hb ⟨QuotientGroup.mk' _ x, hx⟩
  have hval := congrArg Subtype.val hfix
  rwa [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at hval

end MinimalNormal

/-- A non-trivial finite solvable group has a minimal normal subgroup `N ≠ ⊥` which is abelian
and of prime exponent `p`. -/
theorem exists_minimal_normal_elementary (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ]
    [Nontrivial Γ] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup Γ), N.Normal ∧ N ≠ ⊥ ∧
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ (∀ a ∈ N, a ^ p = 1) ∧
      ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N := by
  obtain ⟨E, q, hq, hEn, hEne, hEcomm, hEpow⟩ := exists_normal_elementary (G := Γ)
  obtain ⟨N, ⟨hNn, hNne, hNE⟩, hNmin⟩ := (wellFounded_lt (α := Subgroup Γ)).has_min
    {M : Subgroup Γ | M.Normal ∧ M ≠ ⊥ ∧ M ≤ E} ⟨E, hEn, hEne, le_rfl⟩
  refine ⟨q, ⟨hq⟩, N, hNn, hNne, fun a ha b hb => hEcomm a (hNE ha) b (hNE hb),
    fun a ha => hEpow a (hNE ha), fun N' hN'n hN'N => ?_⟩
  by_cases hbot : N' = ⊥
  · exact Or.inl hbot
  · refine Or.inr (by_contra fun hne => ?_)
    exact hNmin N' ⟨hN'n, hbot, hN'N.trans hNE⟩ (lt_of_le_of_ne hN'N hne)

/-- Let `N` be a non-central minimal normal subgroup of a finite group `Γ`, abelian of prime
exponent `p`, and let `C` be its centralizer. Then `Γ ⧸ C` is non-trivial and has no non-trivial
normal `p`-subgroup. -/
theorem pCore_quotient_centralizer (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hN : N ≠ ⊥) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hp : ∀ a ∈ N, a ^ p = 1)
    (hmin : ∀ N' : Subgroup Γ, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N)
    (hnc : ¬ N ≤ Subgroup.center Γ) :
    Nontrivial (Γ ⧸ Subgroup.centralizer (N : Set Γ)) ∧
      pCore p (Γ ⧸ Subgroup.centralizer (N : Set Γ)) = ⊥ := by
  refine ⟨MinimalNormal.nontrivial_quotient_centralizer N hnc, ?_⟩
  unfold pCore
  refine iSup_eq_bot.mpr fun ⟨Q, hQn, hQp⟩ => ?_
  change Q = ⊥
  let P : Subgroup Γ := Q.comap (QuotientGroup.mk' (centralizer (N : Set Γ)))
  have hPn : P.Normal := hQn.comap _
  obtain ⟨b, hbN, hb1, hbP⟩ := MinimalNormal.exists_ne_one_mem_centralizer_comap p N
    (MinimalNormal.prime_dvd_card p N hN hp) Q hQp
  have hF : N ⊓ centralizer (P : Set Γ) = N := by
    refine (hmin _ inferInstance inf_le_left).resolve_left fun hbot => hb1 ?_
    have hbF : b ∈ N ⊓ centralizer (P : Set Γ) := ⟨hbN, hbP⟩
    rwa [hbot, mem_bot] at hbF
  have hPC : P ≤ centralizer (N : Set Γ) := le_centralizer_iff.mp (inf_eq_left.mp hF)
  refine (eq_bot_iff_forall Q).mpr fun y hy => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (centralizer (N : Set Γ)) y
  exact (QuotientGroup.eq_one_iff x).mpr (hPC hy)

end CosetCSP
