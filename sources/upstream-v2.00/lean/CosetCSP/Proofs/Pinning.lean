/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh
import CosetCSP.Defs.Constructions

/-!
# Exact Pinning-Lifting (Theorem 2.3(3))

First the facts that are needed about integer weights, `ℤ`-affine solutions and the fixpoint of
cohomological `k`-consistency. Then the family on a pinned instance, and the induction on the number
of pinned variables.
-/

namespace CosetCSP

namespace PinningAux

/-! ## The image of integer weights along a map -/

/-- The image of integer weights along a map: the weight of `t` is the sum of the weights of the
elements that map to `t`. -/
def mapWeight {α β : Type*} [Fintype α] [DecidableEq β] (ρ : α → β) (g : α → ℤ) (t : β) : ℤ :=
  ∑ u, if ρ u = t then g u else 0

/-- Summing the image weights over a condition is summing the weights over the pulled back
condition. -/
theorem sum_ite_mapWeight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (ρ : α → β)
    (g : α → ℤ) (Q : β → Prop) [DecidablePred Q] :
    (∑ t, if Q t then mapWeight ρ g t else 0) = ∑ u, if Q (ρ u) then g u else 0 := by
  have h : ∀ t, (if Q t then mapWeight ρ g t else 0) =
      ∑ u, if ρ u = t then (if Q (ρ u) then g u else 0) else 0 := by
    intro t
    unfold mapWeight
    by_cases hQ : Q t
    · rw [ite_eq_left hQ]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : ρ u = t
      · subst hu
        simp [hQ]
      · simp [hu]
    · rw [ite_eq_right hQ]
      refine (Finset.sum_eq_zero (fun u _ => ?_)).symm
      by_cases hu : ρ u = t
      · subst hu
        simp [hQ]
      · simp [hu]
  simp only [h]
  rw [Finset.sum_comm]
  simp

/-- The image weights have the same total sum. -/
theorem sum_mapWeight {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (ρ : α → β)
    (g : α → ℤ) : ∑ t, mapWeight ρ g t = ∑ u, g u := by
  simpa using sum_ite_mapWeight ρ g (fun _ => True)

/-- The image of an indicator is the indicator of the image. -/
theorem mapWeight_indicator {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (ρ : α → β) (u₀ : α) (t : β) :
    mapWeight ρ (fun u => if u = u₀ then 1 else 0) t = if t = ρ u₀ then 1 else 0 := by
  simp only [mapWeight]
  rw [Finset.sum_eq_single u₀]
  · simp [eq_comm]
  · intro u _ hu
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ u₀) h

/-! ## `ℤ`-affine solutions -/

/-- On a family closed under restriction, the marginal identity of an affine solution holds at every
tuple of the smaller set, inside the family or not. -/
theorem marginal_all (J : Instance) {k : ℕ} {S : J.Family}
    (hS : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ t ∈ S U, J.restrict h t ∈ S W)
    {w : J.Weights} (hw : J.IsAffineSol k S w) {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k)
    (s : J.Local W) : mapWeight (J.restrict h) (w U) s = w W s := by
  by_cases hs : s ∈ S W
  · exact hw.marginal U W h hU s hs
  · rw [hw.support W (le_trans (Finset.card_le_card h) hU) s hs]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    by_cases e : J.restrict h t = s
    · rw [ite_eq_left e]
      exact hw.support U hU t (fun ht => hs (e ▸ hS U W h hU t ht))
    · rw [ite_eq_right e]

/-- Summing the weights on `U` over a condition on the restriction to `W` is summing the weights on
`W` over that condition. -/
theorem sum_ite_restrict (J : Instance) {k : ℕ} {S : J.Family}
    (hS : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ t ∈ S U, J.restrict h t ∈ S W)
    {w : J.Weights} (hw : J.IsAffineSol k S w) {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k)
    (Q : J.Local W → Prop) [DecidablePred Q] :
    (∑ t : J.Local U, if Q (J.restrict h t) then w U t else 0) =
      ∑ s : J.Local W, if Q s then w W s else 0 := by
  rw [← sum_ite_mapWeight (J.restrict h) (w U) Q]
  exact Finset.sum_congr rfl (fun s _ => by rw [marginal_all J hS hw h hU s])

/-- Extension by zero: an affine solution on a smaller family that is closed under restriction is an
affine solution on the larger family. -/
theorem affine_mono (J : Instance) {k : ℕ} {T S : J.Family}
    (hT : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ t ∈ T U, J.restrict h t ∈ T W)
    (hsub : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S U)
    {w : J.Weights} (hw : J.IsAffineSol k T w) : J.IsAffineSol k S w where
  support := fun U hU t ht => hw.support U hU t (fun h => ht (hsub U hU h))
  sum_one := hw.sum_one
  marginal := fun _ _ h hU s _ => marginal_all J hT hw h hU s

/-! ## `Coh_k`-families and the fixpoint -/

/-- A `Coh_k`-family is a `Coh_l`-family for every smaller width `l`. -/
theorem cohFamily_mono (J : Instance) {k l : ℕ} (hlk : l ≤ k) {S : J.Family}
    (hS : J.IsCohFamily k S) : J.IsCohFamily l S where
  subset_localSol := fun U hU => hS.subset_localSol U (hU.trans hlk)
  restrict_mem := fun U W h hU => hS.restrict_mem U W h (hU.trans hlk)
  exists_extension := fun U W h hU => hS.exists_extension U W h (hU.trans hlk)
  exists_pinned := fun U₀ hU₀ s₀ hs₀ => by
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ (hU₀.trans hlk) s₀ hs₀
    exact ⟨w, ⟨fun U hU => hw.support U (hU.trans hlk), fun U hU => hw.sum_one U (hU.trans hlk),
      fun U W h hU => hw.marginal U W h (hU.trans hlk)⟩, hp⟩

/-- The fixpoint is a `Coh_k`-family. -/
theorem fixpoint_isCoh (J : Instance) (k : ℕ) : J.IsCohFamily k (J.cohFixpoint k) := by
  have hsub : ∀ S : J.Family, J.IsCohFamily k S → ∀ U : Finset J.X, U.card ≤ k →
      S U ⊆ J.cohFixpoint k U := fun S hS U hU t ht => ⟨hU, S, hS, ht⟩
  refine
    { subset_localSol := ?_, restrict_mem := ?_, exists_extension := ?_, exists_pinned := ?_ }
  · rintro U _ t ⟨hU, S, hS, ht⟩
    exact hS.subset_localSol U hU ht
  · rintro U W h _ t ⟨hU, S, hS, ht⟩
    exact hsub S hS W (le_trans (Finset.card_le_card h) hU) (hS.restrict_mem U W h hU t ht)
  · rintro U W h hU s ⟨_, S, hS, hs⟩
    obtain ⟨t, ht, e⟩ := hS.exists_extension U W h hU s hs
    exact ⟨t, hsub S hS U hU ht, e⟩
  · rintro U₀ _ s₀ ⟨hU₀, S, hS, hs⟩
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ s₀ hs
    exact ⟨w, affine_mono J hS.restrict_mem (hsub S hS) hw, hp⟩

/-- A `Coh_k`-family with a non-empty set at the empty set of variables makes `Coh_k` accept. -/
theorem accepts_of_family (J : Instance) {k : ℕ} {S : J.Family} (hS : J.IsCohFamily k S)
    (hne : (S ∅).Nonempty) : J.Accepts k := by
  obtain ⟨t, ht⟩ := hne
  exact ⟨t, by simp, S, hS, ht⟩

/-- Soundness: the restrictions of a solution lie in the fixpoint. -/
theorem proj_mem_fixpoint (J : Instance) (k : ℕ) {y : J.Assignment} (hy : y ∈ J.Sol)
    (U : Finset J.X) (hU : U.card ≤ k) : J.proj U y ∈ J.cohFixpoint k U := by
  refine ⟨hU, fun W => {J.proj W y}, ?_, rfl⟩
  have hr : ∀ (U W : Finset J.X) (h : W ⊆ U), J.restrict h (J.proj U y) = J.proj W y :=
    fun _ _ _ => rfl
  refine
    { subset_localSol := ?_, restrict_mem := ?_, exists_extension := ?_, exists_pinned := ?_ }
  · intro U _ t ht c h
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact hy c
  · intro U W h _ t ht
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact Set.mem_singleton_iff.mpr (hr U W h)
  · intro U W h _ s hs
    exact ⟨J.proj U y, rfl, (hr U W h).trans (Set.mem_singleton_iff.mp hs).symm⟩
  · intro U₀ _ s₀ hs₀
    rw [Set.mem_singleton_iff] at hs₀
    subst hs₀
    refine ⟨fun U t => if t = J.proj U y then 1 else 0, ?_, fun t => rfl⟩
    refine { support := ?_, sum_one := ?_, marginal := ?_ }
    · intro U _ t ht
      exact ite_eq_right ht
    · intro U _
      simp
    · intro U W h _ s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      refine (mapWeight_indicator (J.restrict h) (J.proj U y) (J.proj W y)).trans ?_
      simp [hr]

/-! ## The family on a pinned instance -/

/-- The family for the instance pinned at `x`: the tuples on `U` that are restrictions of a tuple of
the family on `U` with `x` added which takes the value `a` at `x`. -/
def sliceFamily (J : Instance) (x : J.X) (a : J.K x) (S : J.Family) : J.Family :=
  fun U => {t | ∃ u ∈ S (insert x U),
    J.restrict (Finset.subset_insert x U) u = t ∧ u ⟨x, Finset.mem_insert_self x U⟩ = a}

/-- The weights for the instance pinned at `x`: on `U`, the image of the weights on `U` with `x`
added, taken over the tuples with value `a` at `x`. -/
def sliceWeights (J : Instance) (x : J.X) (a : J.K x) (w : J.Weights) : J.Weights :=
  fun U => mapWeight (J.restrict (Finset.subset_insert x U))
    (fun u => if u ⟨x, Finset.mem_insert_self x U⟩ = a then w (insert x U) u else 0)

/-- The slice of a `Coh_{n+1}`-family at `(x, a)` is a `Coh_n`-family of the pinned instance. -/
theorem slice_isCoh (J : Instance) (x : J.X) (a : J.K x) {n : ℕ} {S : J.Family}
    (hS : J.IsCohFamily (n + 1) S) : (J.pin x a).IsCohFamily n (sliceFamily J x a S) := by
  have hcard : ∀ U : Finset J.X, U.card ≤ n → (insert x U).card ≤ n + 1 := fun U hU =>
    (Finset.card_insert_le x U).trans (Nat.succ_le_succ hU)
  have hrestrict : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ n →
      ∀ t ∈ sliceFamily J x a S U, J.restrict h t ∈ sliceFamily J x a S W := by
    rintro U W h hU t ⟨u, hu, rfl, hux⟩
    exact ⟨J.restrict (Finset.insert_subset_insert x h) u,
      hS.restrict_mem _ _ (Finset.insert_subset_insert x h) (hcard U hU) u hu, rfl, hux⟩
  have hext : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ n → ∀ s ∈ sliceFamily J x a S W,
      ∃ t ∈ sliceFamily J x a S U, J.restrict h t = s := by
    rintro U W h hU s ⟨v, hv, rfl, hvx⟩
    obtain ⟨u, hu, e⟩ := hS.exists_extension (insert x U) (insert x W)
      (Finset.insert_subset_insert x h) (hcard U hU) v hv
    refine ⟨J.restrict (Finset.subset_insert x U) u, ⟨u, hu, rfl, ?_⟩, ?_⟩
    · exact (congrFun e ⟨x, Finset.mem_insert_self x W⟩).trans hvx
    · rw [← e]
      rfl
  have hpinned : ∀ U₀ : Finset J.X, U₀.card ≤ n → ∀ s₀ ∈ sliceFamily J x a S U₀,
      ∃ w : J.Weights, J.IsAffineSol n (sliceFamily J x a S) w ∧ J.IsPinned w U₀ s₀ := by
    rintro U₀ hU₀ s₀ ⟨u₀, hu₀, rfl, hux⟩
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned (insert x U₀) (hcard U₀ hU₀) u₀ hu₀
    refine ⟨sliceWeights J x a w, ?_, ?_⟩
    · refine { support := ?_, sum_one := ?_, marginal := ?_ }
      · intro U hU t ht
        simp only [sliceWeights, mapWeight]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases h1 : J.restrict (Finset.subset_insert x U) u = t
        · by_cases h2 : u ⟨x, Finset.mem_insert_self x U⟩ = a
          · have h0 : w (insert x U) u = 0 :=
              hw.support _ (hcard U hU) u (fun hu => ht ⟨u, hu, h1, h2⟩)
            simp [h0]
          · simp [h2]
        · simp [h1]
      · intro U hU
        have key : ∀ V : Finset J.X, V.card ≤ n →
            (∑ u : J.Local (insert x V),
              if u ⟨x, Finset.mem_insert_self x V⟩ = a then w (insert x V) u else 0) =
            ∑ v : J.Local {x},
              if v ⟨x, Finset.mem_singleton_self x⟩ = a then w {x} v else 0 := fun V hV =>
          sum_ite_restrict J hS.restrict_mem hw
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x V)) (hcard V hV)
            (fun v => v ⟨x, Finset.mem_singleton_self x⟩ = a)
        simp only [sliceWeights]
        rw [sum_mapWeight, key U hU, ← key U₀ hU₀, Finset.sum_eq_single u₀]
        · rw [ite_eq_left hux, hp u₀, ite_eq_left rfl]
        · intro u _ hne
          rw [hp u, ite_eq_right hne, ite_self]
        · intro h
          exact absurd (Finset.mem_univ u₀) h
      · intro U V h hU s _
        simp only [sliceWeights]
        rw [sum_ite_mapWeight (J.restrict (Finset.subset_insert x U)) _
          (fun t => J.restrict h t = s)]
        have this := sum_ite_restrict J hS.restrict_mem hw (Finset.insert_subset_insert x h)
          (hcard U hU) (fun v => J.restrict (Finset.subset_insert x V) v = s ∧
            v ⟨x, Finset.mem_insert_self x V⟩ = a)
        simp only [ite_and] at this
        exact this
    · intro t
      have hg : (fun u : J.Local (insert x U₀) =>
            if u ⟨x, Finset.mem_insert_self x U₀⟩ = a then w (insert x U₀) u else 0) =
          fun u => if u = u₀ then 1 else 0 := by
        funext u
        by_cases h : u = u₀
        · rw [h, ite_eq_left hux]
          exact hp u₀
        · rw [hp u, ite_eq_right h, ite_self]
      simp only [sliceWeights]
      rw [hg]
      exact mapWeight_indicator _ _ _
  refine
    { subset_localSol := ?_, restrict_mem := hrestrict, exists_extension := hext,
      exists_pinned := ?_ }
  · intro U hU t ht c h
    obtain ⟨u, hu, rfl, hux⟩ := ht
    cases c with
    | none => exact hux
    | some c =>
      exact hS.subset_localSol (insert x U) (hcard U hU) hu c
        (Finset.Subset.trans h (Finset.subset_insert x U))
  · intro U₀ hU₀ s₀ hs₀
    obtain ⟨w, hw, hp⟩ := hpinned U₀ hU₀ s₀ hs₀
    exact ⟨w, ⟨hw.support, hw.sum_one, hw.marginal⟩, hp⟩

/-! ## Induction on the number of pinned variables -/

/-- If `Coh_{k'}` solves a class closed under pinning, then in a `Coh_{k'+m}`-family of an instance
of the class every tuple on at most `m` variables is the restriction of a solution. -/
theorem family_subset_proj_sol (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty) (m : ℕ) :
    ∀ J : Instance, 𝒞 J → ∀ S : J.Family, J.IsCohFamily (k' + m) S →
      ∀ U₀ : Finset J.X, U₀.card ≤ m → S U₀ ⊆ J.proj U₀ '' J.Sol := by
  induction m with
  | zero =>
    intro J hJ S hS U₀ hU₀ s₀ hs₀
    have h0 : U₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU₀)
    subst h0
    obtain ⟨y, hy⟩ := hsolve J hJ (accepts_of_family J hS ⟨s₀, hs₀⟩)
    refine ⟨y, hy, ?_⟩
    funext z
    exact absurd z.2 (Finset.notMem_empty _)
  | succ m ih =>
    intro J hJ S hS U₀ hU₀ s₀ hs₀
    rcases U₀.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ih J hJ S (cohFamily_mono J (by omega) hS) U₀ (by simp [h0]) hs₀
    · have hS' : J.IsCohFamily (k' + m + 1) S := hS
      have hbig : U₀.card ≤ k' + m + 1 := by omega
      have hsub : insert x (U₀.erase x) ⊆ U₀ := by rw [Finset.insert_erase hx]
      have ht : J.restrict (Finset.erase_subset x U₀) s₀ ∈
          sliceFamily J x (s₀ ⟨x, hx⟩) S (U₀.erase x) :=
        ⟨J.restrict hsub s₀, hS'.restrict_mem U₀ _ hsub hbig s₀ hs₀, rfl, rfl⟩
      have hcard : (U₀.erase x).card ≤ m := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy, hyt⟩ := ih (J.pin x (s₀ ⟨x, hx⟩)) (hpin J hJ _ _)
        (sliceFamily J x (s₀ ⟨x, hx⟩) S) (slice_isCoh J x _ hS') (U₀.erase x) hcard ht
      refine ⟨y, fun c => hy (some c), ?_⟩
      funext z
      by_cases hz : z.1 = x
      · have h1 : y x = s₀ ⟨x, hx⟩ := hy none
        have h2 : z = ⟨x, hx⟩ := Subtype.ext hz
        rw [h2]
        exact h1
      · have hz' : z.1 ∈ U₀.erase x := Finset.mem_erase.mpr ⟨hz, z.2⟩
        exact congrFun hyt ⟨z.1, hz'⟩

end PinningAux

open PinningAux

/-- Theorem 2.3(3), Exact Pinning-Lifting, containment: if `Coh_{k'}` solves a class of instances
that is closed under pinning, then for an instance of the class every `Coh_{k'+m}`-family consists,
on every set of at most `m` variables, of restrictions of solutions. -/
theorem thm_2_3_3_family_proved (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (S : J.Family) (hS : J.IsCohFamily (k' + m) S)
    (U₀ : Finset J.X) (hU₀ : U₀.card ≤ m) : S U₀ ⊆ J.proj U₀ '' J.Sol :=
  family_subset_proj_sol 𝒞 hpin k' hsolve m J hJ S hS U₀ hU₀

/-- Theorem 2.3(3), Exact Pinning-Lifting, for the fixpoint: on every set of at most `m` variables
the fixpoint of `Coh_{k'+m}` is exactly the set of restrictions of the solutions. -/
theorem thm_2_3_3_proved (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (U₀ : Finset J.X) (hU₀ : U₀.card ≤ m) :
    J.cohFixpoint (k' + m) U₀ = J.proj U₀ '' J.Sol := by
  apply Set.Subset.antisymm
  · exact thm_2_3_3_family_proved 𝒞 hpin k' m hsolve J hJ _ (fixpoint_isCoh J (k' + m)) U₀ hU₀
  · rintro _ ⟨y, hy, rfl⟩
    exact proj_mem_fixpoint J (k' + m) hy U₀ (by omega)

/-- Theorem 2.3(3), Exact Pinning-Lifting, equality on a constraint: if a set of a
`Coh_{k'+m}`-family is imposed as a constraint of the instance, on a scope of at most `m` variables,
then it is exactly the set of restrictions of the solutions. -/
theorem thm_2_3_3_constraint_proved (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (S : J.Family) (hS : J.IsCohFamily (k' + m) S)
    (c : J.C) (hc : J.rel c = S (J.scope c)) (hcard : (J.scope c).card ≤ m) :
    S (J.scope c) = J.proj (J.scope c) '' J.Sol := by
  apply Set.Subset.antisymm
  · exact thm_2_3_3_family_proved 𝒞 hpin k' m hsolve J hJ S hS _ hcard
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hc]
    exact hy c

end CosetCSP
