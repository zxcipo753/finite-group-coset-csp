/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh
import CosetCSP.Proofs.Fixpoint
import CosetCSP.Proofs.MaltsevClosure

/-!
# Tagging the variables whose domain is a given group

Let `Γ` be a finite group with a normal subgroup `N` whose proper subgroups all lie in a class `𝒦`.
A coset instance over `𝒦` together with the groups isomorphic to `Γ`, accepted by cohomological
`k`-consistency, is replaced by an accepted coset instance in which every domain group either lies
in `𝒦`, or is isomorphic to `Γ` and the unary set of the fixpoint projects onto `Γ / N`.

The new instance translates every domain by an element `g x` and restricts it to a subgroup `Q x`.
-/

open scoped Pointwise

namespace CosetCSP

namespace Tagging

/-! ## The translated and restricted instance -/

/-- The subgroups of a finite group are finite types. -/
noncomputable local instance (G : Type) [Group G] [Finite G] (H : Subgroup G) : Fintype H :=
  Fintype.ofFinite _

/-- The instance `J` translated on the left by the inverse of `g` and restricted to the subgroups
`Q x`: a tuple `t` of elements of the subgroups satisfies a constraint when the tuple `g * t`
satisfies it in `J`. -/
@[reducible] noncomputable def shiftInst (J : Instance) (g : J.Assignment)
    (Q : ∀ x, Subgroup (J.K x)) : Instance where
  X := J.X
  K := fun x => Q x
  C := J.C
  scope := J.scope
  rel := fun c => {t | (fun x : J.scope c => g x.1 * ((t x : Q x.1) : J.K x.1)) ∈ J.rel c}

variable {J : Instance} {g : J.Assignment} {Q : ∀ x, Subgroup (J.K x)}

/-- The tuple `g * t` of the instance `J` that belongs to a tuple `t` of the new instance. -/
def lift (g : J.Assignment) (Q : ∀ x, Subgroup (J.K x)) (U : Finset J.X)
    (t : (shiftInst J g Q).Local U) : J.Local U :=
  fun x => g x.1 * ((t x : Q x.1) : J.K x.1)

/-- The map `t ↦ g * t` is injective. -/
theorem lift_injective (g : J.Assignment) (Q : ∀ x, Subgroup (J.K x)) (U : Finset J.X) :
    Function.Injective (lift g Q U) := by
  intro a b h
  funext x
  exact Subtype.ext (mul_left_cancel (congrFun h x))

/-- A tuple whose translate by the inverse of `g` lies in the subgroups is of the form `g * t`. -/
theorem mem_range_lift {U : Finset J.X} (s : J.Local U)
    (hs : ∀ x : U, (g x.1)⁻¹ * s x ∈ Q x.1) : s ∈ Set.range (lift g Q U) :=
  ⟨fun x => ⟨(g x.1)⁻¹ * s x, hs x⟩, funext fun x => mul_inv_cancel_left (g x.1) (s x)⟩

/-- The new instance of a coset instance is a coset instance, as soon as no relation is empty. -/
theorem shiftInst_isCoset (hJ : J.IsCoset)
    (hne : ∀ c : J.C, ∃ t : (shiftInst J g Q).Local (J.scope c),
      lift g Q (J.scope c) t ∈ J.rel c) :
    (shiftInst J g Q).IsCoset := by
  intro c
  refine MaltsevClosure.exists_coset_of_maltsev _ (hne c) fun a ha b hb d hd => ?_
  change lift g Q (J.scope c) (a * b⁻¹ * d) ∈ J.rel c
  have e : lift g Q (J.scope c) (a * b⁻¹ * d) =
      lift g Q (J.scope c) a * (lift g Q (J.scope c) b)⁻¹ * lift g Q (J.scope c) d := by
    funext x
    change g x.1 * (((a x : Q x.1) : J.K x.1) * ((b x : Q x.1) : J.K x.1)⁻¹ *
        ((d x : Q x.1) : J.K x.1)) =
      g x.1 * ((a x : Q x.1) : J.K x.1) * (g x.1 * ((b x : Q x.1) : J.K x.1))⁻¹ *
        (g x.1 * ((d x : Q x.1) : J.K x.1))
    group
  rw [e]
  exact def_2_1_maltsev_proved J hJ c _ _ _ ha hb hd

/-- A solution of the new instance gives a solution of `J`. -/
theorem shiftInst_sol (h : (shiftInst J g Q).Sol.Nonempty) : J.Sol.Nonempty := by
  obtain ⟨y, hy⟩ := h
  exact ⟨fun x => g x * ((y x : Q x) : J.K x), fun c => hy c⟩

/-! ## The family of the new instance -/

/-- The family of the new instance: the tuples `t` with `g * t` in the family `S`. -/
def pullFamily (g : J.Assignment) (Q : ∀ x, Subgroup (J.K x)) (S : J.Family) :
    (shiftInst J g Q).Family :=
  fun U => {t | lift g Q U t ∈ S U}

/-- Summing over the tuples of the new instance is summing over the tuples of `J`, for a function
that vanishes on the tuples not of the form `g * t`. -/
theorem sum_lift (g : J.Assignment) (Q : ∀ x, Subgroup (J.K x)) (U : Finset J.X)
    (f : J.Local U → ℤ) (hf : ∀ s ∉ Set.range (lift g Q U), f s = 0) :
    ∑ t : (shiftInst J g Q).Local U, f (lift g Q U t) = ∑ s : J.Local U, f s :=
  Fintype.sum_of_injective (lift g Q U) (lift_injective g Q U)
    (fun t => f (lift g Q U t)) f hf (fun _ => rfl)

/-- If every tuple of a `Coh_k`-family `S` is of the form `g * t`, then the tuples `t` with `g * t`
in `S` form a `Coh_k`-family of the new instance. -/
theorem pullFamily_isCohFamily {k : ℕ} {S : J.Family} (hS : J.IsCohFamily k S)
    (hrange : ∀ U : Finset J.X, U.card ≤ k → S U ⊆ Set.range (lift g Q U)) :
    (shiftInst J g Q).IsCohFamily k (pullFamily g Q S) where
  subset_localSol := fun U hU _ ht c h => hS.subset_localSol U hU ht c h
  restrict_mem := fun U W h hU _ ht => hS.restrict_mem U W h hU _ ht
  exists_extension := by
    intro U W h hU s hs
    obtain ⟨t, ht, hres⟩ := hS.exists_extension U W h hU (lift g Q W s) hs
    obtain ⟨t', rfl⟩ := hrange U hU ht
    have heq : lift g Q W ((shiftInst J g Q).restrict h t') = lift g Q W s := hres
    exact ⟨t', ht, lift_injective g Q W heq⟩
  exists_pinned := by
    intro U₀ hU₀ s₀ hs₀
    obtain ⟨w, hw, hpin⟩ := hS.exists_pinned U₀ hU₀ (lift g Q U₀ s₀) hs₀
    have hvanish : ∀ U : Finset J.X, U.card ≤ k →
        ∀ s ∉ Set.range (lift g Q U), w U s = 0 :=
      fun U hU s hs => hw.support U hU s (fun hmem => hs (hrange U hU hmem))
    refine ⟨fun U t => w U (lift g Q U t), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun U hU t ht => hw.support U hU (lift g Q U t) ht
    · exact fun U hU => (sum_lift g Q U (w U) (hvanish U hU)).trans (hw.sum_one U hU)
    · intro U W h hU s hs
      refine Eq.trans ?_ (hw.marginal U W h hU (lift g Q W s) hs)
      refine Eq.trans ?_ (sum_lift g Q U
        (fun t => if J.restrict h t = lift g Q W s then w U t else 0)
        (fun t ht => by simp only [hvanish U hU t ht, ite_self]))
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : J.restrict h (lift g Q U t) = lift g Q W s ↔
          (shiftInst J g Q).restrict h t = s :=
        (lift_injective g Q W).eq_iff (a := (shiftInst J g Q).restrict h t) (b := s)
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (e.2 h1) h2
      · exact absurd (e.1 h2) h1
      · rfl
    · intro t
      refine (hpin (lift g Q U₀ t)).trans ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (lift_injective g Q U₀ h1) h2
      · exact absurd (congrArg (lift g Q U₀) h2) h1
      · rfl

/-! ## The choice of the translation and of the subgroup -/

/-- The set of the values at `x` of the tuples of the fixpoint on the single variable `x`. -/
def unary (J : Instance) (k : ℕ) (x : J.X) : Set (J.K x) :=
  (fun t : J.Local {x} => t ⟨x, Finset.mem_singleton_self x⟩) '' J.cohFixpoint k {x}

/-- The domain group of `x` is isomorphic to `Γ`, in such a way that the unary set of the fixpoint
projects onto `Γ / N`. -/
def Full {Γ : Type} [Group Γ] (N : Subgroup Γ) (J : Instance) (k : ℕ) (x : J.X) : Prop :=
  ∃ ψ : J.K x ≃* Γ, ∀ γ : Γ, ∃ s ∈ unary J k x, ∃ n ∈ N, ψ s = γ * n

/-- For every variable there are an element `a` and a subgroup `H` of the domain group such that the
unary set of the fixpoint lies in the coset `a H`; with `a = 1` and `H` everything when the variable
is full or its domain group lies in `𝒦`; and with `H` in `𝒦` when the variable is not full. -/
theorem exists_shift (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    {Γ : Type} [Group Γ] (N : Subgroup Γ) (hsubΓ : ∀ H : Subgroup Γ, H ≠ ⊤ → 𝒦 H)
    (J : Instance) (hJ : J.IsCoset) (k : ℕ) (hacc : J.Accepts k) (x : J.X)
    (hx : ({x} : Finset J.X).card ≤ k) (hover : 𝒦 (J.K x) ∨ Nonempty (J.K x ≃* Γ)) :
    ∃ (a : J.K x) (H : Subgroup (J.K x)), (∀ s ∈ unary J k x, a⁻¹ * s ∈ H) ∧
      (Full N J k x ∨ 𝒦 (J.K x) → a = 1 ∧ H = ⊤) ∧ (¬ Full N J k x → 𝒦 H) := by
  by_cases hgood : Full N J k x ∨ 𝒦 (J.K x)
  · refine ⟨1, ⊤, fun _ _ => Subgroup.mem_top _, fun _ => ⟨rfl, rfl⟩, fun hfull => ?_⟩
    exact hiso (J.K x) (⊤ : Subgroup (J.K x)) (hgood.resolve_left hfull)
      ⟨Subgroup.topEquiv.symm⟩
  · have hne : (unary J k x).Nonempty :=
      ((def_2_2_nonempty_iff_proved J k).2 hacc {x} hx).image _
    have hmaltsev : ∀ a ∈ unary J k x, ∀ b ∈ unary J k x, ∀ c ∈ unary J k x,
        a * b⁻¹ * c ∈ unary J k x := by
      rintro _ ⟨ta, hta, rfl⟩ _ ⟨tb, htb, rfl⟩ _ ⟨tc, htc, rfl⟩
      exact ⟨ta * tb⁻¹ * tc, MaltsevClosure.cohFixpoint_maltsev hJ k {x} hx hta htb htc, rfl⟩
    obtain ⟨H, a, hcoset⟩ := MaltsevClosure.exists_coset_of_maltsev _ hne hmaltsev
    refine ⟨a, H, fun s hs => ?_, fun h => absurd h hgood, fun _ => ?_⟩
    · rw [hcoset, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hs
      exact hs
    · obtain ⟨ψ⟩ := hover.resolve_left (fun h => hgood (Or.inr h))
      have htop : H ≠ ⊤ := by
        intro htop
        refine hgood (Or.inl ⟨ψ, fun γ => ⟨ψ.symm γ, ?_, 1, N.one_mem, by simp⟩⟩)
        rw [hcoset, htop, Set.mem_smul_set_iff_inv_smul_mem]
        exact Subgroup.mem_top _
      have hmap : H.map ψ.toMonoidHom ≠ ⊤ := fun h =>
        htop (Subgroup.map_injective (f := ψ.toMonoidHom) ψ.injective
          (h.trans (Subgroup.map_top_of_surjective ψ.toMonoidHom ψ.surjective).symm))
      exact hiso (H.map ψ.toMonoidHom) H (hsubΓ _ hmap) ⟨(ψ.subgroupMap H).symm⟩

end Tagging

open Tagging in
/-- Tagging: an accepted coset instance over the class `𝒦` and the groups isomorphic to `Γ` can be
replaced by an accepted coset instance of the same arity, whose solutions give solutions of the
first one, such that every domain group either lies in `𝒦` (and is tagged by the trivial subgroup),
or is isomorphic to `Γ`, is tagged by the preimage of `N`, and the unary set of the fixpoint
projects onto `Γ / N`. -/
theorem exists_tagged (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (Γ : Type) [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal]
    (hsubΓ : ∀ H : Subgroup Γ, H ≠ ⊤ → 𝒦 H)
    (J : Instance) (hJ : J.IsCoset)
    (hover : J.Over (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)))
    (r k : ℕ) (hr : J.Arity r) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hacc : J.Accepts k) :
    ∃ (J' : Instance) (Z : ∀ x, Subgroup (J'.K x)) (_ : ∀ x, (Z x).Normal),
      J'.IsCoset ∧ J'.Arity r ∧ J'.Accepts k ∧ (J'.Sol.Nonempty → J.Sol.Nonempty) ∧
      ∀ x : J'.X,
        (Z x = ⊥ ∧ 𝒦 (J'.K x)) ∨
        (∃ ψ : J'.K x ≃* Γ, Z x = N.comap ψ.toMonoidHom ∧
          ∀ γ : Γ, ∃ t ∈ J'.cohFixpoint k {x}, ∃ n ∈ N,
            ψ (t ⟨x, Finset.mem_singleton_self x⟩) = γ * n) := by
  have hcard : ∀ x : J.X, ({x} : Finset J.X).card ≤ k := fun x => by
    rw [Finset.card_singleton]
    exact hr1.trans hrk
  have hfix := def_2_2_fixpoint_isCohFamily_proved J k
  choose g Q hmem hkeep hsmall using fun x : J.X =>
    exists_shift 𝒦 hiso N hsubΓ J hJ k hacc x (hcard x) (hover x)
  have hrange : ∀ U : Finset J.X, U.card ≤ k →
      J.cohFixpoint k U ⊆ Set.range (lift g Q U) := by
    intro U hU s hs
    refine mem_range_lift s fun x => hmem x.1 _ ?_
    have hx : {x.1} ⊆ U := Finset.singleton_subset_iff.mpr x.2
    exact ⟨J.restrict hx s, hfix.restrict_mem U _ hx hU s hs, rfl⟩
  have hpull := pullFamily_isCohFamily hfix hrange
  have hcoset : (shiftInst J g Q).IsCoset := by
    refine shiftInst_isCoset hJ fun c => ?_
    have hc : (J.scope c).card ≤ k := (hr c).trans hrk
    obtain ⟨s, hs⟩ := (def_2_2_nonempty_iff_proved J k).2 hacc (J.scope c) hc
    obtain ⟨t, rfl⟩ := hrange _ hc hs
    exact ⟨t, hfix.subset_localSol _ hc hs c (Finset.Subset.refl _)⟩
  have haccept : (shiftInst J g Q).Accepts k := by
    have h0 : (∅ : Finset J.X).card ≤ k := by simp
    obtain ⟨s, hs⟩ := id hacc
    obtain ⟨t, rfl⟩ := hrange _ h0 hs
    exact (def_2_2_accepts_iff_proved _ k).2 ⟨_, hpull, t, hs⟩
  have htag : ∀ x : (shiftInst J g Q).X, ∃ Z : Subgroup ((shiftInst J g Q).K x), Z.Normal ∧
      ((Z = ⊥ ∧ 𝒦 ((shiftInst J g Q).K x)) ∨
        (∃ ψ : (shiftInst J g Q).K x ≃* Γ, Z = N.comap ψ.toMonoidHom ∧
          ∀ γ : Γ, ∃ t ∈ (shiftInst J g Q).cohFixpoint k {x}, ∃ n ∈ N,
            ψ (t ⟨x, Finset.mem_singleton_self x⟩) = γ * n)) := by
    intro x
    by_cases hfull : Full N J k x
    · obtain ⟨hg, hQ⟩ := hkeep x (Or.inl hfull)
      obtain ⟨ψ, hψ⟩ := hfull
      let ψ' : Q x ≃* Γ := (MulEquiv.subgroupCongr hQ).trans (Subgroup.topEquiv.trans ψ)
      refine ⟨N.comap ψ'.toMonoidHom, inferInstance, Or.inr ⟨ψ', rfl, fun γ => ?_⟩⟩
      obtain ⟨s, ⟨t, ht, rfl⟩, n, hn, e⟩ := hψ γ
      obtain ⟨t', rfl⟩ := hrange {x} (hcard x) ht
      refine ⟨t', def_2_2_fixpoint_largest_proved _ k _ hpull {x} (hcard x) ht, n, hn, ?_⟩
      rw [← e]
      change ψ ((t' ⟨x, Finset.mem_singleton_self x⟩ : Q x) : J.K x) =
        ψ (g x * ((t' ⟨x, Finset.mem_singleton_self x⟩ : Q x) : J.K x))
      rw [hg, one_mul]
    · exact ⟨⊥, inferInstance, Or.inl ⟨rfl, hsmall x hfull⟩⟩
  choose Z hZnormal hZ using htag
  exact ⟨shiftInst J g Q, Z, hZnormal, hcoset, hr, haccept, shiftInst_sol, hZ⟩

end CosetCSP
