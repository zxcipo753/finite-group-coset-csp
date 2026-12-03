import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Integer witness transport through a parent-context map, and the finite
   incidence calculation used after filtering a two-field witness at a pin. -/
namespace NoncentralPins

open scoped BigOperators

/-- The section type at each context already includes its surviving support.
The preorder indexes only contexts of the specified width. -/
structure Family (C : Type*) [Preorder C] where
  Section : C → Type*
  res : {U V : C} → U ≤ V → Section V → Section U

abbrev IntTables {C : Type*} [Preorder C] (S : Family C) :=
  (U : C) → S.Section U →₀ ℤ

def Compatible {C : Type*} [Preorder C] (S : Family C) (w : IntTables S) : Prop :=
  ∀ (U V : C) (h : U ≤ V), Finsupp.mapDomain (S.res h) (w V) = w U

structure Stable {C : Type*} [Preorder C] (S : Family C) : Prop where
  nonempty : ∀ U, Nonempty (S.Section U)
  extend : ∀ (U V : C) (h : U ≤ V), Function.Surjective (S.res h)
  pin : ∀ (U : C) (s : S.Section U),
    ∃ w : IntTables S, Compatible S w ∧ w U = Finsupp.single s 1

/-- Children may share a parent. A surjective natural map from the parent
sections over their owner contexts transfers an individual integer witness
to every child section. -/
theorem stableImage {C D : Type*} [Preorder C] [Preorder D]
    (S : Family C) (T : Family D) (parent : D → C)
    (mon : Monotone parent)
    (push : (U : D) → S.Section (parent U) → T.Section U)
    (onto : ∀ U, Function.Surjective (push U))
    (natural : ∀ (U V : D) (h : U ≤ V) (s : S.Section (parent V)),
      T.res h (push V s) = push U (S.res (mon h) s))
    (hs : Stable S) : Stable T := by
  classical
  refine ⟨fun U => (hs.nonempty (parent U)).map (push U), ?_, ?_⟩
  · intro U V h t
    obtain ⟨s, rfl⟩ := onto U t
    obtain ⟨v, hv⟩ := hs.extend _ _ (mon h) s
    exact ⟨push V v, (natural U V h v).trans (congrArg (push U) hv)⟩
  · intro U t
    obtain ⟨s, rfl⟩ := onto U t
    obtain ⟨w, hw, hpin⟩ := hs.pin _ s
    refine ⟨fun V => Finsupp.mapDomain (push V) (w (parent V)), ?_, ?_⟩
    · intro X Y h
      have square : (T.res h) ∘ (push Y) = (push X) ∘ (S.res (mon h)) :=
        funext (natural X Y h)
      rw [← Finsupp.mapDomain_comp, square, Finsupp.mapDomain_comp, hw _ _ (mon h)]
    · change Finsupp.mapDomain (push U) (w (parent U)) = Finsupp.single (push U s) 1
      rw [hpin, Finsupp.mapDomain_single]

/-- On a connected monochromatic component a pin gives unit branch mass.
Once its marginals give the vertex equations, no nonzero total charge is
possible. Neither the number of vertices nor the field is fixed here. -/
theorem noPinnedFlow {K V E : Type*} [CommRing K] [Fintype V] [Fintype E]
    (incidence : V → E → K) (charge : V → K)
    (balanced : ∀ e, (∑ v, incidence v e) = 0)
    (wrongCharge : (∑ v, charge v) ≠ 0) :
    ¬ ∃ z : E → K, ∀ v, (∑ e, incidence v e * z e) = charge v := by
  rintro ⟨z, hz⟩
  apply wrongCharge
  calc
    (∑ v, charge v) = ∑ v, ∑ e, incidence v e * z e := by simp only [hz]
    _ = ∑ e, ∑ v, incidence v e * z e := Finset.sum_comm
    _ = ∑ e, (∑ v, incidence v e) * z e := by simp only [Finset.sum_mul]
    _ = 0 := by simp [balanced]

#print axioms stableImage
#print axioms noPinnedFlow

end NoncentralPins
