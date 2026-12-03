/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.QuotientPush

/-!
# General form of Theorem 2.3(2) for any non-empty `Coh_k`-stable family

The coordinatewise image of any non-empty `Coh_k`-family `S` under homomorphisms of the domains is
a non-empty `Coh_k`-family of the refined quotient instance `J.quotInst K' q S r` and of every
coarser quotient instance satisfied by the image. When `S` is Maltsev-closed on every set of at
most `k` variables, the refined quotient instance is a coset CSP, and on every set of at most `r`
variables its `Coh_k`-fixpoint coincides with the image of `S`.
-/

open scoped Pointwise

namespace CosetCSP

open MaltsevClosure QuotientPush in
/-- Theorem 2.3(2) (general form for any non-empty `Coh_k`-stable family `S`):
(a) If `S` is Maltsev-closed on every `U` with `|U| ≤ k`, then the refined quotient instance
    `J.quotInst K' q S r` is a coset CSP (`IsCoset`).
(b) The pushforward family `U ↦ J.mapLocal (fun x => q x) U '' S U` is a non-empty
    `Coh_k`-stable family on `J.quotInst K' q S r`.
(c) For any coarser quotient instance `Q` on `(J.X, K')` satisfied by `π(S)` (i.e. for every
    constraint `c` of `Q` with `|scopeQ c| ≤ k`, `π_{scopeQ c}(S(scopeQ c)) ⊆ relQ c`), the
    pushforward family is a `Coh_k`-stable family on `Q` (and non-empty by (b)).
(d) On `J.quotInst K' q S r`, for every `U` with `|U| ≤ r`,
    `(J.quotInst K' q S r).cohFixpoint k U = J.mapLocal (fun x => q x) U '' S U`. -/
theorem thm_2_3_2_general_proved
    (J : Instance) (r k : ℕ) (hr : J.Arity r) (hrk : r ≤ k)
    (S : J.Family) (hS : J.IsCohFamily k S) (hne : (S ∅).Nonempty)
    (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)]
    (q : ∀ x, J.K x →* K' x) (hq : ∀ x, Function.Surjective (q x)) :
    ((∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U, a * b⁻¹ * c ∈ S U) →
      (J.quotInst K' q S r).IsCoset) ∧
    (J.quotInst K' q S r).IsCohFamily k (fun U => J.mapLocal (fun x => q x) U '' S U) ∧
    (J.mapLocal (fun x => q x) ∅ '' S ∅).Nonempty ∧
    (∀ (CQ : Type) [Fintype CQ] (scopeQ : CQ → Finset J.X)
       (relQ : ∀ c : CQ, Set (∀ x : scopeQ c, K' x)),
       (∀ c : CQ, (scopeQ c).card ≤ k →
         J.mapLocal (fun x => q x) (scopeQ c) '' S (scopeQ c) ⊆ relQ c) →
       ({ X := J.X, K := K', C := CQ, scope := scopeQ, rel := relQ } : Instance).IsCohFamily k
         (fun U => J.mapLocal (fun x => q x) U '' S U)) ∧
    (∀ U : Finset J.X, U.card ≤ r →
      (J.quotInst K' q S r).cohFixpoint k U = J.mapLocal (fun x => q x) U '' S U) := by
  let _ := hq
  have hPush : (J.quotInst K' q S r).IsCohFamily k (fun U => J.mapLocal (fun x => q x) U '' S U) :=
    image_isCohFamily q hS r
  refine ⟨?_, hPush, hne.image _, ?_, ?_⟩
  · intro hm
    have hCoset : ∀ U : Finset J.X, U.card ≤ k →
        ∃ (H : Subgroup (∀ x : U, K' x)) (g : ∀ x : U, K' x),
          J.mapLocal (fun x => q x) U '' S U = g • (H : Set (∀ x : U, K' x)) := by
      intro U hU
      obtain ⟨s₀, hs₀⟩ := hne
      obtain ⟨t, ht, -⟩ := hS.exists_extension U ∅ (Finset.empty_subset U) hU s₀ hs₀
      obtain ⟨H, g, e⟩ := exists_coset_of_maltsev (S U) ⟨t, ht⟩ (hm U hU)
      exact ⟨H.map (mapHom q U), mapHom q U g, image_coset (mapHom q U) _ H g e⟩
    intro c
    cases c with
    | inl c => exact hCoset (J.scope c) ((hr c).trans hrk)
    | inr V => exact hCoset V.1 (V.2.trans hrk)
  · intro CQ _ scopeQ relQ hQ
    exact
      { subset_localSol := fun U hU => by
          rintro _ ⟨t, ht, rfl⟩ c h
          exact hQ c ((Finset.card_le_card h).trans hU)
            ⟨J.restrict h t, hS.restrict_mem U (scopeQ c) h hU t ht, rfl⟩
        restrict_mem := hPush.restrict_mem
        exists_extension := hPush.exists_extension
        exists_pinned := fun U₀ hU₀ s₀ hs => by
          obtain ⟨w, ⟨hsup, hsum, hmarg⟩, hp⟩ := hPush.exists_pinned U₀ hU₀ s₀ hs
          exact ⟨w, ⟨hsup, hsum, hmarg⟩, hp⟩ }
  · intro U hU
    apply Set.Subset.antisymm
    · rintro t' ⟨-, T, hT, ht'⟩
      exact hT.subset_localSol U (hU.trans hrk) ht' (Sum.inr ⟨U, hU⟩) (Finset.Subset.refl U)
    · exact subset_cohFixpoint hPush U (hU.trans hrk)

open MaltsevClosure in
/-- Specialization recovering the Maltsev-closure clause for the fixpoint of a coset CSP
via Theorem 2.3(1). -/
theorem thm_2_3_2_fixpoint_maltsev_proved
    (J : Instance) (hJ : J.IsCoset) (k : ℕ) (hacc : J.Accepts k)
    (U : Finset J.X) (hU : U.card ≤ k) :
    ∀ a ∈ J.cohFixpoint k U, ∀ b ∈ J.cohFixpoint k U, ∀ c ∈ J.cohFixpoint k U,
      a * b⁻¹ * c ∈ J.cohFixpoint k U := by
  intro a ha b hb c hc
  obtain ⟨H, g, e⟩ := thm_2_3_1_proved J hJ k hacc U hU
  rw [e] at ha hb hc ⊢
  exact coset_maltsev H g ha hb hc

end CosetCSP
