import LocalConsistency
import Mathlib.Data.Fintype.Sum

/-! Conditioning integral witnesses at a joint pin. Restricting a signed
table to a fibre before taking its marginal is essential. -/
namespace Question13.Coh
noncomputable section
open Finset

namespace Table
variable {A B C : Type*}

def mask (p : A → B) (b : B) (w : A →₀ ℤ) : A →₀ ℤ := by
  classical
  exact w.filter (fun t => p t = b)

theorem mask_single (p : A → B) {a : A} {b : B} (h : p a = b) (z : ℤ) :
    mask p b (Finsupp.single a z) = Finsupp.single a z := by
  classical
  exact Finsupp.filter_single_of_pos _ h

theorem mask_support (p : A → B) (b : B) (w : A →₀ ℤ) {a : A}
    (ha : a ∈ (mask p b w).support) : a ∈ w.support ∧ p a = b := by
  classical
  by_cases h : p a = b
  · exact ⟨by simpa [Finsupp.mem_support_iff,mask,Finsupp.filter_apply,h] using ha,h⟩
  · simp [Finsupp.mem_support_iff,mask,Finsupp.filter_apply,h] at ha

theorem map_mask (f : A → C) (p : C → B) (b : B) (w : A →₀ ℤ) :
    Finsupp.mapDomain f (mask (p ∘ f) b w) = mask p b (Finsupp.mapDomain f w) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp [mask,Finsupp.filter_zero]
  | add u v hu hv =>
      simp only [mask,Finsupp.filter_add,Finsupp.mapDomain_add] at *
      exact congrArg₂ (· + ·) hu hv
  | single a z =>
    by_cases h : p (f a) = b
    · simp only [Finsupp.mapDomain_single,mask_single p h,mask_single (p ∘ f) h]
    · simp [mask,Finsupp.mapDomain_single,Finsupp.filter_single_of_neg,h]

theorem mask_mass (p : A → B) (b : B) (w : A →₀ ℤ)
    (h : Finsupp.mapDomain p w = Finsupp.single b 1) :
    mass (mask p b w) = Finsupp.single () 1 := by
  have e : Finsupp.mapDomain p (mask p b w) = Finsupp.single b 1 := by
    change Finsupp.mapDomain p (mask (id ∘ p) b w) = _
    rw [map_mask,h]
    exact mask_single id (a := b) rfl 1
  calc mass (mask p b w) = mass (Finsupp.mapDomain p (mask p b w)) :=
         Finsupp.mapDomain_comp (f := p) (g := fun _ => ())
       _ = _ := by rw [e]; exact Finsupp.mapDomain_single
end Table

variable {X : Type} {D : X → Type} [DecidableEq X]

/-- Add the individual unary pins on T as ordinary primitive constraints. -/
def Instance.pin (P : Instance X D) (T : Finset X) (s : Local D T) : Instance X D where
  C := P.C ⊕ T
  finiteC := by
    letI := Fintype.ofFinite P.C
    exact Finite.of_fintype _
  scope
    | .inl c => P.scope c
    | .inr i => {i.1}
  rel := by
    intro c
    cases c with
    | inl a => exact P.rel a
    | inr i => exact {u | u ⟨i.1,mem_singleton_self _⟩ = s i}

omit [DecidableEq X] in
theorem Instance.sol_pin {P : Instance X D} {T : Finset X} {s : Local D T} {a : ∀ x, D x} :
    a ∈ (P.pin T s).Sol ↔ a ∈ P.Sol ∧ proj T a = s := by
  constructor
  · exact fun h => ⟨fun c => h (.inl c),funext fun i => h (.inr i)⟩
  · rintro ⟨h,rfl⟩ (c | i)
    · exact h c
    · rfl

namespace Family
variable {P : Instance X D} {k l : ℕ}
def joint (T : Finset X) (bound : T.card + l ≤ k) (U : Ctx X l) : Ctx X k :=
  ⟨T ∪ U.1,(card_union_le _ _).trans ((Nat.add_le_add_left U.2 _).trans bound)⟩

def slice (F : Family P k) (T : Finset X) (bound : T.card + l ≤ k) (s : Local D T)
    (hs : s ∈ F.kept ⟨T,(Nat.le_add_right _ _).trans bound⟩) : Family (P.pin T s) l := by
  classical
  let J := joint T bound
  let T' : Ctx X k := ⟨T,(Nat.le_add_right _ _).trans bound⟩
  let left (U : Ctx X l) : T ⊆ (J U).1 := subset_union_left
  let right (U : Ctx X l) : U.1 ⊆ (J U).1 := subset_union_right
  let inc {U V : Ctx X l} (h : U.1 ⊆ V.1) : (J U).1 ⊆ (J V).1 :=
    union_subset_union (Subset.rfl) h
  let K : Kept D l := fun U =>
    {t | ∃ v ∈ F.kept (J U), res (left U) v = s ∧ res (right U) v = t}
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro U
    obtain ⟨v,hv,hit⟩ := F.up T' (J U) (left U) s hs
    exact ⟨_,v,hv,hit,rfl⟩
  · rintro U _ ⟨v,hv,hit,rfl⟩ (c | i) h
    · exact F.legal _ _ hv c (h.trans (right U))
    · exact congrFun hit i
  · rintro U V h _ ⟨v,hv,hit,rfl⟩
    exact ⟨res (inc h) v,F.down _ _ _ _ hv,hit,rfl⟩
  · rintro U V h _ ⟨v,hv,hit,rfl⟩
    obtain ⟨w,hw,e⟩ := F.up _ _ (inc h) v hv
    exact ⟨_,⟨w,hw,(congrArg (res (left U)) e).trans hit,rfl⟩,congrArg (res (right U)) e⟩
  · rintro U₀ _ ⟨v,hv,hit,rfl⟩
    obtain ⟨w,hw,hpin⟩ := F.pinned (J U₀) v hv
    let M (U : Ctx X l) := Table.mask (res (left U)) s (w (J U))
    have small : w T' = Finsupp.single s 1 := by
      rw [← hw.marginal T' (J U₀) (left U₀),hpin,Finsupp.mapDomain_single,hit]
    have consistent (U V : Ctx X l) (h : U.1 ⊆ V.1) :
        Finsupp.mapDomain (res (inc h)) (M V) = M U := by
      change Finsupp.mapDomain (res (inc h))
        (Table.mask (res (left U) ∘ res (inc h)) s (w (J V))) = _
      rw [Table.map_mask,hw.marginal (J U) (J V)]
    refine ⟨fun U => Finsupp.mapDomain (res (right U)) (M U), ⟨?_,?_,?_⟩, ?_⟩
    · intro U t ht
      obtain ⟨y,hy,ey⟩ := mem_image.mp (Finsupp.mapDomain_support ht)
      obtain ⟨yw,ys⟩ := Table.mask_support _ _ _ hy
      exact ⟨y,hw.support _ _ yw,ys,ey⟩
    · intro U
      unfold mass
      rw [← Finsupp.mapDomain_comp]
      exact Table.mask_mass (res (left U)) s _ ((hw.marginal T' (J U) (left U)).trans small)
    · intro U V h
      rw [← consistent U V h, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    · dsimp only [M]
      rw [hpin,Table.mask_single _ hit,Finsupp.mapDomain_single]
end Family

end
end Question13.Coh
