/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.MaltsevClosure

/-!
# The fixpoint of cohomological `k`-consistency and the refined quotient instance

The coordinatewise image of a `Coh_k`-family under homomorphisms of the domains is a `Coh_k`-family
of the refined quotient instance: the pinned `ℤ`-affine solutions are pushed forward. For the
non-empty fixpoint of a coset instance the quotient instance is a coset instance, and on every set
of at most `r` variables its fixpoint is the image of the fixpoint.
-/

open scoped Pointwise

namespace CosetCSP

namespace QuotientPush

open MaltsevClosure

variable {J : Instance} {K' : J.X → Type} [∀ x, Group (K' x)]

/-- The coordinatewise image of tuples under homomorphisms of the domains, as a group
homomorphism. -/
def mapHom (π : ∀ x, J.K x →* K' x) (U : Finset J.X) : J.Local U →* (∀ x : U, K' x) where
  toFun := J.mapLocal (fun x => π x) U
  map_one' := funext fun x => map_one (π x.1)
  map_mul' a b := funext fun x => map_mul (π x.1) (a x) (b x)

/-- The image of a left coset of a subgroup under a group homomorphism is a left coset of the image
subgroup. -/
theorem image_coset {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ) (M : Set Γ) (H : Subgroup Γ)
    (g : Γ) (e : M = g • (H : Set Γ)) : f '' M = f g • (H.map f : Set Δ) := by
  subst e
  ext y
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨f h, ⟨h, hh, rfl⟩, (map_mul f g h).symm⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, ⟨h, hh, rfl⟩, map_mul f g h⟩

variable [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)]

/-- The coordinatewise image of a `Coh_k`-family is a `Coh_k`-family of the refined quotient
instance built from that family. -/
theorem image_isCohFamily (π : ∀ x, J.K x →* K' x) {k : ℕ} {S : J.Family}
    (hS : J.IsCohFamily k S) (r : ℕ) :
    (J.quotInst K' π S r).IsCohFamily k (fun U => J.mapLocal (fun x => π x) U '' S U) where
  subset_localSol U hU := by
    rintro _ ⟨t, ht, rfl⟩ c h
    cases c with
    | inl c => exact ⟨J.restrict h t, hS.restrict_mem U _ h hU t ht, rfl⟩
    | inr V => exact ⟨J.restrict h t, hS.restrict_mem U _ h hU t ht, rfl⟩
  restrict_mem U W h hU := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨J.restrict h t, hS.restrict_mem U W h hU t ht, rfl⟩
  exists_extension U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hS.exists_extension U W h hU s hs
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exists_pinned := fun (U₀ : Finset J.X) hU₀ => by
    rintro _ ⟨s₀, hs, rfl⟩
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ s₀ hs
    let pushed : ∀ U : Finset J.X, (∀ x : U, K' x.1) → ℤ :=
      fun U => push (J.mapLocal (fun x => π x) U) (w U)
    refine ⟨pushed, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro (U : Finset J.X) hU t' ht'
      refine push_eq_zero _ _ _ fun t e => ?_
      exact hw.support U hU t fun ht => ht' ⟨t, ht, e⟩
    · intro (U : Finset J.X) hU
      have total : ∑ t' : (∀ x : U, K' x.1), pushed U t' = 1 :=
        (sum_push _ _).trans (hw.sum_one U hU)
      exact total
    · intro (U : Finset J.X) (W : Finset J.X) h hU s' _
      have m : push (J.restrict h) (w U) = w W :=
        funext (marginal_all hS.restrict_mem hw U W h hU)
      have e : push (fun (t' : ∀ x : U, K' x.1) (x : W) => t' ⟨x.1, h x.2⟩)
            (push (J.mapLocal (fun x => π x) U) (w U)) =
          push (J.mapLocal (fun x => π x) W) (w W) := by
        rw [← m, push_comp, push_comp]
        rfl
      exact congrFun e s'
    · intro t'
      have point : w U₀ = fun t => if t = s₀ then 1 else 0 := funext hp
      have e : push (J.mapLocal (fun x => π x) U₀) (w U₀) =
          fun t' => if t' = J.mapLocal (fun x => π x) U₀ s₀ then 1 else 0 := by
        rw [point, push_indicator]
      exact congrFun e t'

end QuotientPush

open MaltsevClosure QuotientPush in
/-- The image of the non-empty fixpoint of a coset instance under surjective homomorphisms of the
domains is a non-empty `Coh_k`-family of the refined quotient instance, which is a coset
instance. -/
theorem thm_2_3_2_proved (J : Instance) (hJ : J.IsCoset) (r k : ℕ) (hr : J.Arity r) (hrk : r ≤ k)
    (hacc : J.Accepts k) (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]
    [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x) (hπ : ∀ x, Function.Surjective (π x)) :
    (J.quotInst K' π (J.cohFixpoint k) r).IsCoset ∧
    (J.quotInst K' π (J.cohFixpoint k) r).IsCohFamily k
      (fun U => J.mapLocal (fun x => π x) U '' J.cohFixpoint k U) ∧
    (J.mapLocal (fun x => π x) ∅ '' J.cohFixpoint k ∅).Nonempty := by
  refine ⟨?_, image_isCohFamily π (cohFixpoint_isCohFamily J k) r, hacc.image _⟩
  have image : ∀ U : Finset J.X, U.card ≤ k →
      ∃ (H : Subgroup (∀ x : U, K' x)) (g : ∀ x : U, K' x),
        J.mapLocal (fun x => π x) U '' J.cohFixpoint k U = g • (H : Set (∀ x : U, K' x)) := by
    intro U hU
    obtain ⟨H, g, e⟩ := thm_2_3_1_proved J hJ k hacc U hU
    exact ⟨H.map (mapHom π U), mapHom π U g, image_coset (mapHom π U) _ H g e⟩
  intro c
  cases c with
  | inl c => exact image (J.scope c) ((hr c).trans hrk)
  | inr V => exact image V.1 (V.2.trans hrk)

open MaltsevClosure QuotientPush in
/-- On every set of at most `r` variables the image of the fixpoint is the fixpoint of the refined
quotient instance. -/
theorem thm_2_3_2_small_proved (J : Instance) (hJ : J.IsCoset) (r k : ℕ) (hr : J.Arity r)
    (hrk : r ≤ k)
    (hacc : J.Accepts k) (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]
    [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x) (hπ : ∀ x, Function.Surjective (π x))
    (U : Finset J.X) (hU : U.card ≤ r) :
    (J.quotInst K' π (J.cohFixpoint k) r).cohFixpoint k U =
      J.mapLocal (fun x => π x) U '' J.cohFixpoint k U := by
  apply Set.Subset.antisymm
  · rintro t' ⟨-, T, hT, ht'⟩
    exact hT.subset_localSol U (hU.trans hrk) ht' (Sum.inr ⟨U, hU⟩) (Finset.Subset.refl U)
  · exact subset_cohFixpoint (image_isCohFamily π (cohFixpoint_isCohFamily J k) r) U
      (hU.trans hrk)

end CosetCSP
