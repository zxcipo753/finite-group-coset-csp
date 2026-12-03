/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.QuotientPush

/-!
# Solving the instances over a class solves the instances over its quotients

An instance whose domain groups are quotients of finite groups is pulled back along the quotient
maps. A `Coh_k`-family of the first gives one of the second: its sets are the preimages, and the
pinned `ℤ`-affine solutions are lifted along sections chosen variable by variable, through the
pinned tuple. A solution of the second maps to a solution of the first.
-/

open scoped Pointwise

namespace CosetCSP

namespace QuotientReduction

open MaltsevClosure

variable (J : Instance) (L : J.X → Type) [∀ x, Group (L x)] [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] (q : ∀ x, L x →* J.K x)

/-- The instance over the groups `L x` pulled back from `J` along the maps `q x`. -/
abbrev pulled : Instance where
  X := J.X
  K := L
  C := J.C
  scope := J.scope
  rel := fun c => {t | (fun v : J.scope c => q v.1 (t v)) ∈ J.rel c}

theorem pulled_isCoset (hq : ∀ x, Function.Surjective (q x)) (hJ : J.IsCoset) :
    (pulled J L q).IsCoset := by
  intro c
  obtain ⟨H, g, h⟩ := hJ c
  let f : (∀ v : J.scope c, L v.1) →* J.Local (J.scope c) :=
    Pi.monoidHom fun v : J.scope c => (q v.1).comp (Pi.evalMonoidHom (fun w : J.scope c => L w.1) v)
  have lift : ∀ v : J.scope c, ∃ a : L v.1, q v.1 a = g v := fun v => hq v.1 (g v)
  choose g' hg' using lift
  have hfg : f g' = g := funext hg'
  refine ⟨H.comap f, g', Set.ext fun (t : ∀ v : J.scope c, L v.1) => ?_⟩
  change f t ∈ J.rel c ↔ t ∈ g' • (H.comap f : Set (∀ v : J.scope c, L v.1))
  rw [h]
  constructor
  · rintro ⟨a, ha, hat⟩
    refine ⟨g'⁻¹ * t, ?_, mul_inv_cancel_left g' t⟩
    have hat' : g * a = f t := hat
    change f (g'⁻¹ * t) ∈ H
    rw [map_mul, map_inv, hfg, ← hat', inv_mul_cancel_left]
    exact ha
  · rintro ⟨b, hb, rfl⟩
    refine ⟨f b, hb, ?_⟩
    change g * f b = f (g' * b)
    rw [map_mul, hfg]

/-- A surjection has a section which takes a prescribed value at the image of one chosen point. -/
theorem exists_section_through {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (P : Prop) (a : P → A) :
    ∃ σ : B → A, (∀ b, f (σ b) = b) ∧ ∀ h : P, σ (f (a h)) = a h := by
  classical
  choose τ hτ using hf
  by_cases hP : P
  · refine ⟨Function.update τ (f (a hP)) (a hP), fun b => ?_, fun _ => Function.update_self _ _ _⟩
    by_cases hb : b = f (a hP)
    · rw [hb, Function.update_self]
    · rw [Function.update_of_ne hb]
      exact hτ b
  · exact ⟨τ, hτ, fun h => absurd h hP⟩

theorem pulled_isCohFamily(hq : ∀ x, Function.Surjective (q x)) {k : ℕ} {S : J.Family}
    (hS : J.IsCohFamily k S) :
    (pulled J L q).IsCohFamily k (fun U => {t | (fun v : U => q v.1 (t v)) ∈ S U}) where
  subset_localSol := fun (U : Finset J.X) hU t ht (c : J.C) h =>
    hS.subset_localSol _ ((Finset.card_le_card h).trans hU)
      (hS.restrict_mem U _ h hU _ ht) c (Finset.Subset.refl _)
  restrict_mem := fun (U W : Finset J.X) h hU t ht => hS.restrict_mem U W h hU _ ht
  exists_extension := fun (U W : Finset J.X) h hU (s : ∀ v : W, L v.1) hs => by
    obtain ⟨u, hu, hus⟩ := hS.exists_extension U W h hU _ hs
    have lift : ∀ v : U, ∃ a : L v.1, q v.1 a = u v ∧ ∀ hv : v.1 ∈ W, a = s ⟨v.1, hv⟩ := by
      intro v
      by_cases hv : v.1 ∈ W
      · exact ⟨s ⟨v.1, hv⟩, (congrFun hus ⟨v.1, hv⟩).symm, fun _ => rfl⟩
      · obtain ⟨a, ha⟩ := hq v.1 (u v)
        exact ⟨a, ha, fun h' => absurd h' hv⟩
    choose t ht using lift
    refine ⟨t, ?_, funext fun w => (ht ⟨w.1, h w.2⟩).2 w.2⟩
    change (fun v : U => q v.1 (t v)) ∈ S U
    rw [show (fun v : U => q v.1 (t v)) = u from funext fun v => (ht v).1]
    exact hu
  exists_pinned := fun (U₀ : Finset J.X) hU₀ (s₀ : ∀ v : U₀, L v.1) hs => by
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ _ hs
    have section_ : ∀ x : J.X, ∃ σ : J.K x → L x, (∀ a, q x (σ a) = a) ∧
        ∀ hx : x ∈ U₀, σ (q x (s₀ ⟨x, hx⟩)) = s₀ ⟨x, hx⟩ := fun x =>
      exists_section_through (q x) (hq x) (x ∈ U₀) (fun hx => s₀ ⟨x, hx⟩)
    choose σ hσ using section_
    let up : ∀ U : Finset J.X, J.Local U → (∀ v : U, L v.1) := fun U t v => σ v.1 (t v)
    let lifted : ∀ U : Finset J.X, (∀ v : U, L v.1) → ℤ := fun U => push (up U) (w U)
    refine ⟨lifted, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro (U : Finset J.X) hU t' ht'
      refine push_eq_zero _ _ _ fun t e => ?_
      refine hw.support U hU t fun ht => ht' ?_
      change (fun v : U => q v.1 (t' v)) ∈ S U
      rw [show (fun v : U => q v.1 (t' v)) = t from
        funext fun v => by rw [← e]; exact (hσ v.1).1 (t v)]
      exact ht
    · intro (U : Finset J.X) hU
      exact (sum_push _ _).trans (hw.sum_one U hU)
    · intro (U : Finset J.X) (W : Finset J.X) h hU s' _
      have m : push (J.restrict h) (w U) = w W :=
        funext (marginal_all hS.restrict_mem hw U W h hU)
      have eq : push (fun (t' : ∀ v : U, L v.1) (x : W) => t' ⟨x.1, h x.2⟩) (push (up U) (w U)) =
          push (up W) (w W) := by
        rw [← m, push_comp, push_comp]
        rfl
      exact congrFun eq s'
    · intro t'
      have point : w U₀ = fun t => if t = (fun v : U₀ => q v.1 (s₀ v)) then 1 else 0 := funext hp
      have back : up U₀ (fun v : U₀ => q v.1 (s₀ v)) = s₀ := funext fun v => (hσ v.1).2 v.2
      have eq : push (up U₀) (w U₀) = fun t' => if t' = s₀ then 1 else 0 := by
        rw [point, push_indicator, back]
      exact congrFun eq t'

end QuotientReduction

open QuotientReduction in
/-- If `Coh_k` solves the `r`-ary coset instances over a class `𝒦`, and every group of a class `𝒬`
is a quotient of a finite group of `𝒦`, then it solves the `r`-ary coset instances over `𝒬`. -/
theorem cohSolves_quotients {𝒦 𝒬 : GroupClass} {r k : ℕ}
    (hcover : ∀ (Q : Type) [Group Q], 𝒬 Q →
      ∃ (G : Type) (_ : Group G) (_ : Finite G), 𝒦 G ∧ ∃ f : G →* Q, Function.Surjective f)
    (h : CohSolves 𝒦 r k) : CohSolves 𝒬 r k := by
  refine ⟨h.1, fun J hJ hover har hacc => ?_⟩
  have hdom := fun x : J.X => hcover (J.K x) (hover x)
  choose L instG instF hL q hq using hdom
  classical
  haveI : ∀ x, Fintype (L x) := fun x => Fintype.ofFinite _
  have solved : (pulled J L q).Sol.Nonempty := by
    refine h.2 (pulled J L q) (pulled_isCoset J L q hq hJ) hL har ?_
    obtain ⟨t, ht⟩ := hacc
    have lift : ∀ v : (∅ : Finset J.X), ∃ a : L v.1, q v.1 a = t v := fun v => hq v.1 (t v)
    choose t' ht' using lift
    refine ⟨t', by simp, _, pulled_isCohFamily J L q hq
      (MaltsevClosure.cohFixpoint_isCohFamily J k), ?_⟩
    change (fun v : (∅ : Finset J.X) => q v.1 (t' v)) ∈ J.cohFixpoint k ∅
    rw [show (fun v : (∅ : Finset J.X) => q v.1 (t' v)) = t from funext ht']
    exact ht
  obtain ⟨y, hy⟩ := solved
  exact ⟨fun x => q x (y x), fun c => hy c⟩

end CosetCSP
