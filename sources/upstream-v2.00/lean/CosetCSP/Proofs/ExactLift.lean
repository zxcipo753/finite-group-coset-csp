/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.QuotientPush
import CosetCSP.Proofs.MaltsevClosure
import CosetCSP.Proofs.Pinning
import CosetCSP.Proofs.Fixpoint

/-!
# Exact Pinning-Lifting for the refined quotient instance

Suppose `Coh_{k₀}` solves the `r`-ary coset instances over a class of groups, and `J` is an `r`-ary
coset instance accepted by `Coh_k` with `k₀ + r ≤ k`, whose domain groups have quotients in the
class. Then on every set of at most `r` variables the image of the fixpoint of `J` is the set of
restrictions of the solutions of the refined quotient instance.

The `r`-ary coset instances over a class are closed under pinning, so Exact Pinning-Lifting applies
to the refined quotient instance; its fixpoint on small sets is the image of the fixpoint of `J`.
-/

open scoped Pointwise

namespace CosetCSP

namespace ExactLiftAux

/-- Pinning a variable of a coset instance gives a coset instance: the new relation is a left coset
of the trivial subgroup. -/
theorem pin_isCoset {I : Instance} (hI : I.IsCoset) (x : I.X) (a : I.K x) :
    (I.pin x a).IsCoset := by
  intro c
  cases c with
  | some c => exact hI c
  | none =>
    let g : I.Local {x} := Function.update 1 ⟨x, Finset.mem_singleton_self x⟩ a
    have hg : g ⟨x, Finset.mem_singleton_self x⟩ = a := Function.update_self _ _ _
    have e : {t : I.Local {x} | t ⟨x, Finset.mem_singleton_self x⟩ = a} =
        g • ((⊥ : Subgroup (I.Local {x})) : Set (I.Local {x})) := by
      rw [Subgroup.coe_bot, Set.smul_set_singleton, smul_eq_mul, mul_one]
      ext t
      constructor
      · intro ht
        refine Set.mem_singleton_iff.mpr (funext fun y => ?_)
        have hy : y = ⟨x, Finset.mem_singleton_self x⟩ :=
          Subtype.ext (Finset.mem_singleton.mp y.2)
        rw [hy]
        exact ht.trans hg.symm
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact hg
    exact ⟨⊥, g, e⟩

/-- Pinning a variable keeps the arity bound `r`, for `r ≥ 1`: the new scope has one variable. -/
theorem pin_arity {I : Instance} {r : ℕ} (hr1 : 1 ≤ r) (hI : I.Arity r) (x : I.X) (a : I.K x) :
    (I.pin x a).Arity r := by
  intro c
  cases c with
  | none => exact (Finset.card_singleton x).trans_le hr1
  | some c => exact hI c

/-- The refined quotient instance, built with the arity `r` from an instance of arity `r`, has
arity `r`. -/
theorem quotInst_arity {J : Instance} {r : ℕ} (hr : J.Arity r) (K' : J.X → Type)
    [∀ x, Group (K' x)] [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)]
    (π : ∀ x, J.K x →* K' x) (S : J.Family) : (J.quotInst K' π S r).Arity r := by
  intro c
  cases c with
  | inl c => exact hr c
  | inr U => exact U.2

end ExactLiftAux

open ExactLiftAux in
/-- Exact Pinning-Lifting for the refined quotient instance: if `Coh_{k₀}` solves the `r`-ary coset
instances over the class `𝒦`, the `r`-ary coset instance `J` is accepted by `Coh_k` with
`k₀ + r ≤ k`, and the quotients of its domain groups by the normal subgroups `Z x` lie in `𝒦`, then
on every set of at most `r` variables the image of the fixpoint of `J` is the set of restrictions of
the solutions of the refined quotient instance. -/
theorem exactLift_quot (𝒦 : GroupClass) (r k₀ k : ℕ) (hr1 : 1 ≤ r) (hsolve : CohSolves 𝒦 r k₀)
    (hk : k₀ + r ≤ k) (J : Instance) (hJ : J.IsCoset) (hr : J.Arity r) (hacc : J.Accepts k)
    (Z : ∀ x, Subgroup (J.K x)) [∀ x, (Z x).Normal] [∀ x, Fintype (J.K x ⧸ Z x)]
    [∀ x, DecidableEq (J.K x ⧸ Z x)] (hZ : ∀ x, 𝒦 (J.K x ⧸ Z x)) :
    ∀ T : Finset J.X, T.card ≤ r →
      J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' J.cohFixpoint k T =
        (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).proj T ''
          (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).Sol := by
  intro T hT
  have hrk : r ≤ k := by omega
  have hπ : ∀ x, Function.Surjective (QuotientGroup.mk' (Z x)) := fun x =>
    QuotientGroup.mk'_surjective (Z x)
  -- On small sets the fixpoint of the quotient instance is the image of the fixpoint.
  have hsmall := thm_2_3_2_small_proved J hJ r k hr hrk hacc (fun x => J.K x ⧸ Z x)
    (fun x => QuotientGroup.mk' (Z x)) hπ T hT
  have hcoset := (thm_2_3_2_proved J hJ r k hr hrk hacc (fun x => J.K x ⧸ Z x)
    (fun x => QuotientGroup.mk' (Z x)) hπ).1
  -- Exact Pinning-Lifting for the class of the `r`-ary coset instances over `𝒦`.
  have hlift := thm_2_3_3_proved (fun I => I.IsCoset ∧ I.Over 𝒦 ∧ I.Arity r)
    (fun I hI x a => ⟨pin_isCoset hI.1 x a, hI.2.1, pin_arity hr1 hI.2.2 x a⟩) k₀ (k - k₀)
    (fun I hI => hsolve.2 I hI.1 hI.2.1 hI.2.2)
    (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x)) (J.cohFixpoint k) r)
    ⟨hcoset, hZ, quotInst_arity hr _ _ _⟩ T (show T.card ≤ k - k₀ by omega)
  rw [Nat.add_sub_of_le (show k₀ ≤ k by omega)] at hlift
  exact hsmall.symm.trans hlift

end CosetCSP
