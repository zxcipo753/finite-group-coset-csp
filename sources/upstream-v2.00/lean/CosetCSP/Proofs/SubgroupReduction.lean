/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.QuotientPush

/-!
# Solving the instances over a group solves the instances over its subgroups

An instance whose domain groups embed into a finite group `Γ` is turned into an instance over `Γ`:
its constraints are carried over by the embeddings, and every variable gets the unary constraint
"the value lies in the image of the embedding". The two instances have the same solvability, and a
`Coh_k`-family of the first gives one of the second.
-/

open scoped Pointwise

namespace CosetCSP

namespace SubgroupReduction

open MaltsevClosure QuotientPush

variable (J : Instance) (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] (e : ∀ x, J.K x →* Γ)

/-- The instance over `Γ` obtained from `J` through the embeddings `e x` of the domain groups. -/
def embedded : Instance where
  X := J.X
  K := fun _ => Γ
  fintypeK := fun _ => (inferInstance : Fintype Γ)
  decEqK := fun _ => (inferInstance : DecidableEq Γ)
  C := J.C ⊕ J.X
  fintypeC := inferInstance
  scope := Sum.elim J.scope (fun x => {x})
  rel := fun c => match c with
    | .inl c => J.mapLocal (fun x => e x) (J.scope c) '' J.rel c
    | .inr x => {t | t ⟨x, Finset.mem_singleton_self x⟩ ∈ Set.range (e x)}

theorem embedded_isCoset (hJ : J.IsCoset) : (embedded J Γ e).IsCoset := by
  intro c
  cases c with
  | inl c =>
    obtain ⟨H, g, h⟩ := hJ c
    exact ⟨_, _, image_coset (Pi.monoidHom fun v : J.scope c =>
      (e v.1).comp (Pi.evalMonoidHom (fun w : J.scope c => J.K w.1) v)) (J.rel c) H g h⟩
  | inr x =>
    refine ⟨(e x).range.comap (Pi.evalMonoidHom (fun _ : ({x} : Finset J.X) => Γ)
      ⟨x, Finset.mem_singleton_self x⟩), 1, ?_⟩
    rw [one_smul]
    rfl

theorem embedded_arity {r : ℕ} (hr : 1 ≤ r) (har : J.Arity r) : (embedded J Γ e).Arity r := by
  intro c
  cases c with
  | inl c => exact har c
  | inr x => exact (Finset.card_singleton x).le.trans hr

theorem embedded_isCohFamily {k : ℕ} {S : J.Family} (hS : J.IsCohFamily k S) :
    (embedded J Γ e).IsCohFamily k (fun U => J.mapLocal (fun x => e x) U '' S U) where
  subset_localSol U hU := by
    rintro _ ⟨t, ht, rfl⟩ c h
    cases c with
    | inl c =>
      exact ⟨J.restrict h t, hS.subset_localSol _ ((Finset.card_le_card h).trans hU)
        (hS.restrict_mem U _ h hU t ht) c (Finset.Subset.refl _), rfl⟩
    | inr x => exact ⟨t ⟨x, h (Finset.mem_singleton_self x)⟩, rfl⟩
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
    let pushed : ∀ U : Finset J.X, (∀ _ : U, Γ) → ℤ :=
      fun U => push (J.mapLocal (fun x => e x) U) (w U)
    refine ⟨pushed, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro (U : Finset J.X) hU t' ht'
      refine push_eq_zero _ _ _ fun t he => ?_
      exact hw.support U hU t fun ht => ht' ⟨t, ht, he⟩
    · intro (U : Finset J.X) hU
      have total : ∑ t' : (∀ _ : U, Γ), pushed U t' = 1 :=
        (sum_push _ _).trans (hw.sum_one U hU)
      exact total
    · intro (U : Finset J.X) (W : Finset J.X) h hU s' _
      have m : push (J.restrict h) (w U) = w W :=
        funext (marginal_all hS.restrict_mem hw U W h hU)
      have eq : push (fun (t' : ∀ _ : U, Γ) (x : W) => t' ⟨x.1, h x.2⟩)
            (push (J.mapLocal (fun x => e x) U) (w U)) =
          push (J.mapLocal (fun x => e x) W) (w W) := by
        rw [← m, push_comp, push_comp]
        rfl
      exact congrFun eq s'
    · intro t'
      have point : w U₀ = fun t => if t = s₀ then 1 else 0 := funext hp
      have eq : push (J.mapLocal (fun x => e x) U₀) (w U₀) =
          fun t' => if t' = J.mapLocal (fun x => e x) U₀ s₀ then 1 else 0 := by
        rw [point, push_indicator]
      exact congrFun eq t'

theorem embedded_sol (he : ∀ x, Function.Injective (e x)) (h : (embedded J Γ e).Sol.Nonempty) :
    J.Sol.Nonempty := by
  obtain ⟨y, hy⟩ := h
  have hrange : ∀ x : J.X, ∃ a : J.K x, e x a = y x := fun x => hy (Sum.inr x)
  choose z hz using hrange
  refine ⟨z, fun c => ?_⟩
  obtain ⟨t, ht, heq⟩ := hy (Sum.inl c)
  have : t = J.proj (J.scope c) z := by
    funext v
    apply he v.1
    exact (congrFun heq v).trans (hz v.1).symm
  exact this ▸ ht

end SubgroupReduction

open SubgroupReduction in
/-- If `Coh_k` solves the `r`-ary coset instances over a finite group `Γ`, `r ≥ 1`, then it solves
the `r`-ary coset instances over the subgroups of `Γ`. -/
theorem cohSolves_subgroups (Γ : Type) [Group Γ] [Finite Γ] {r k : ℕ} (hr : 1 ≤ r)
    (h : CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k) :
    CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup Γ, Nonempty (K ≃* H)) r k := by
  refine ⟨h.1, fun J hJ hover har hacc => ?_⟩
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ
  have hdom : ∀ x : J.X, ∃ f : J.K x →* Γ, Function.Injective f := by
    intro x
    obtain ⟨H, ⟨iso⟩⟩ := hover x
    exact ⟨H.subtype.comp iso.toMonoidHom, H.subtype_injective.comp iso.injective⟩
  choose e he using hdom
  refine embedded_sol J Γ e he (h.2 (embedded J Γ e) (embedded_isCoset J Γ e hJ)
    (fun _ => ⟨MulEquiv.refl Γ⟩) (embedded_arity J Γ e hr har) ?_)
  obtain ⟨t, ht⟩ := hacc
  exact ⟨J.mapLocal (fun x => e x) ∅ t, by simp, _,
    embedded_isCohFamily J Γ e (MaltsevClosure.cohFixpoint_isCohFamily J k), t, ht, rfl⟩

end CosetCSP
