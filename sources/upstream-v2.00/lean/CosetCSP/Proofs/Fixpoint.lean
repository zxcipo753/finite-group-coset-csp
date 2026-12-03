/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic
import CosetCSP.Defs.Coh

/-!
# The claims made inside Definition 2.1 and Definition 2.2

The Maltsev operation preserves coset relations; the fixpoint of cohomological `k`-consistency is
the largest `Coh_k`-family; the algorithm is sound; and every run of the removal process ends at the
fixpoint.
-/

open scoped Pointwise

namespace CosetCSP

namespace Instance

variable {J : Instance} {k : ℕ}

/-! ## Affine solutions and changes of the family -/

/-- A `ℤ`-affine `k`-solution on a `k`-consistent family `T` is a `ℤ`-affine `k`-solution on every
family that contains `T` on the sets of at most `k` variables. -/
theorem IsAffineSol.of_subfamily {S T : J.Family} {w : J.Weights}
    (hw : J.IsAffineSol k T w) (hT : J.IsConsistentFamily k T)
    (hsub : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S U) : J.IsAffineSol k S w where
  support := fun U hU t ht => hw.support U hU t (fun htT => ht (hsub U hU htT))
  sum_one := hw.sum_one
  marginal := by
    intro U W h hU s _
    by_cases hsT : s ∈ T W
    · exact hw.marginal U W h hU s hsT
    · have hW : W.card ≤ k := (Finset.card_le_card h).trans hU
      rw [hw.support W hW s hsT]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      split_ifs with hts
      · refine hw.support U hU t (fun htT => hsT ?_)
        rw [← hts]
        exact hT.restrict_mem U W h hU t htT
      · rfl

/-- Being a `ℤ`-affine `k`-solution depends only on the sets of the family on at most `k`
variables. -/
theorem IsAffineSol.congr_family {S T : J.Family} {w : J.Weights}
    (hw : J.IsAffineSol k S w) (hST : ∀ U : Finset J.X, U.card ≤ k → S U = T U) :
    J.IsAffineSol k T w where
  support := fun U hU t ht => hw.support U hU t (by rw [hST U hU]; exact ht)
  sum_one := hw.sum_one
  marginal := fun U W h hU s hs => hw.marginal U W h hU s
    (by rw [hST W ((Finset.card_le_card h).trans hU)]; exact hs)

/-! ## The family and the weights of a solution -/

/-- The family of a global assignment: on every set, the one restriction of the assignment. -/
def solutionFamily (J : Instance) (y : J.Assignment) : J.Family :=
  fun U => {J.proj U y}

/-- The indicator weights of a global assignment: weight `1` on its restrictions, `0` elsewhere. -/
def solutionWeights (J : Instance) (y : J.Assignment) : J.Weights :=
  fun U t => if t = J.proj U y then 1 else 0

/-- The indicator weights of an assignment are a `ℤ`-affine `k`-solution on its family. -/
theorem isAffineSol_solutionWeights (J : Instance) (k : ℕ) (y : J.Assignment) :
    J.IsAffineSol k (J.solutionFamily y) (J.solutionWeights y) where
  support := by
    intro U _ t ht
    have hne : t ≠ J.proj U y := ht
    simp [solutionWeights, hne]
  sum_one := by
    intro U _
    simp [solutionWeights]
  marginal := by
    intro U W h _ s hs
    obtain rfl : s = J.proj W y := hs
    have hr : J.restrict h (J.proj U y) = J.proj W y := rfl
    rw [Finset.sum_eq_single (J.proj U y)]
    · simp [solutionWeights, hr]
    · intro t _ ht
      simp [solutionWeights, ht]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- The family of a solution is a `Coh_k`-family. -/
theorem isCohFamily_solutionFamily (J : Instance) (k : ℕ) (y : J.Assignment) (hy : y ∈ J.Sol) :
    J.IsCohFamily k (J.solutionFamily y) where
  subset_localSol := by
    intro U _ t ht
    obtain rfl : t = J.proj U y := ht
    intro c _
    exact hy c
  restrict_mem := by
    intro U W h _ t ht
    obtain rfl : t = J.proj U y := ht
    exact (rfl : J.restrict h (J.proj U y) = J.proj W y)
  exists_extension := by
    intro U W h _ s hs
    obtain rfl : s = J.proj W y := hs
    exact ⟨J.proj U y, rfl, rfl⟩
  exists_pinned := by
    intro U₀ _ s₀ hs₀
    obtain rfl : s₀ = J.proj U₀ y := hs₀
    exact ⟨J.solutionWeights y, J.isAffineSol_solutionWeights k y, fun _ => rfl⟩

/-! ## Runs of the removal process -/

/-- The first rule removes no tuple of a `k`-consistent family `T` from a family that contains
`T`. -/
theorem not_removableByRuleOne_of_subfamily {S T : J.Family} (hT : J.IsConsistentFamily k T)
    (hsub : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S U) {U : Finset J.X} (hU : U.card ≤ k)
    {t : J.Local U} (ht : t ∈ T U) : ¬ J.RemovableByRuleOne k S U t := by
  rintro (⟨W, h, hnot⟩ | ⟨U', h, hU', hnot⟩)
  · exact hnot (hsub W ((Finset.card_le_card h).trans hU) (hT.restrict_mem U W h hU t ht))
  · obtain ⟨t', ht', hres⟩ := hT.exists_extension U' U h hU' t ht
    exact hnot ⟨t', hsub U' hU' ht', hres⟩

/-- Neither rule removes a tuple of a `Coh_k`-family `T` from a family that contains `T`. -/
theorem not_removable_of_subfamily {S T : J.Family} (hT : J.IsCohFamily k T)
    (hsub : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S U) {U : Finset J.X} (hU : U.card ≤ k)
    {t : J.Local U} (ht : t ∈ T U) : ¬ J.Removable k S U t := by
  rintro (h | h | h)
  · exact not_removableByRuleOne_of_subfamily hT.toIsConsistentFamily hsub hU ht (Or.inl h)
  · exact not_removableByRuleOne_of_subfamily hT.toIsConsistentFamily hsub hU ht (Or.inr h)
  · obtain ⟨w, hw, hpin⟩ := hT.exists_pinned U hU t ht
    exact h ⟨w, hw.of_subfamily hT.toIsConsistentFamily hsub, hpin⟩

/-- In a run of a removal process every later family lies inside the first one. -/
theorem removalRun_subset_start {n : ℕ} {S : ℕ → J.Family}
    (hmono : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k → S (i + 1) U ⊆ S i U) :
    ∀ i ≤ n, ∀ U : Finset J.X, U.card ≤ k → S i U ⊆ S 0 U := by
  intro i
  induction i with
  | zero => intro _ U _; exact subset_rfl
  | succ i ih =>
    intro hi U hU
    exact (hmono i hi U hU).trans (ih (Nat.le_of_succ_le hi) U hU)

/-- A run of a removal process keeps a family `T` that lies in the first family, when the rule `R`
removes no tuple of `T` from any family that contains `T`. -/
theorem subset_removalRun {n : ℕ} {S : ℕ → J.Family} {T : J.Family}
    {R : J.Family → ∀ U : Finset J.X, J.Local U → Prop}
    (hzero : ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S 0 U)
    (hstep : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k →
      ∀ t ∈ S i U, t ∉ S (i + 1) U → R (S i) U t)
    (hkeep : ∀ F : J.Family, (∀ U : Finset J.X, U.card ≤ k → T U ⊆ F U) →
      ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ T U, ¬ R F U t) :
    ∀ i ≤ n, ∀ U : Finset J.X, U.card ≤ k → T U ⊆ S i U := by
  intro i
  induction i with
  | zero => intro _; exact hzero
  | succ i ih =>
    intro hi U hU t ht
    have hsub := ih (Nat.le_of_succ_le hi)
    by_contra hnot
    exact hkeep (S i) hsub U hU t ht (hstep i hi U hU t (hsub U hU ht) hnot)

/-- The family `F` cut down to the sets of at most `k` variables. -/
def truncateFamily (J : Instance) (k : ℕ) (F : J.Family) : J.Family :=
  fun U => {t | U.card ≤ k ∧ t ∈ F U}

/-- A family inside the starting sets from which the first rule removes nothing is, after cutting it
down to the sets of at most `k` variables, a `k`-consistent family. -/
theorem isConsistentFamily_truncateFamily {F : J.Family}
    (hloc : ∀ U : Finset J.X, U.card ≤ k → F U ⊆ J.localSol U)
    (hstable : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ F U, ¬ J.RemovableByRuleOne k F U t) :
    J.IsConsistentFamily k (J.truncateFamily k F) where
  subset_localSol := fun U hU _ ht => hloc U hU ht.2
  restrict_mem := by
    intro U W h hU t ht
    refine ⟨(Finset.card_le_card h).trans hU, ?_⟩
    by_contra hnot
    exact hstable U hU t ht.2 (Or.inl ⟨W, h, hnot⟩)
  exists_extension := by
    intro U W h hU s hs
    by_contra hnot
    refine hstable W hs.1 s hs.2 (Or.inr ⟨U, h, hU, ?_⟩)
    rintro ⟨t, ht, hres⟩
    exact hnot ⟨t, ⟨hU, ht⟩, hres⟩

/-- A family inside the starting sets from which neither rule removes anything is, after cutting it
down to the sets of at most `k` variables, a `Coh_k`-family. -/
theorem isCohFamily_truncateFamily {F : J.Family}
    (hloc : ∀ U : Finset J.X, U.card ≤ k → F U ⊆ J.localSol U)
    (hstable : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ F U, ¬ J.Removable k F U t) :
    J.IsCohFamily k (J.truncateFamily k F) where
  toIsConsistentFamily := isConsistentFamily_truncateFamily hloc
    (fun U hU t ht hrem => hstable U hU t ht (hrem.imp_right Or.inl))
  exists_pinned := by
    intro U₀ hU₀ s₀ hs₀
    have hex : ∃ w : J.Weights, J.IsAffineSol k F w ∧ J.IsPinned w U₀ s₀ := by
      by_contra hnot
      exact hstable U₀ hU₀ s₀ hs₀.2 (Or.inr (Or.inr hnot))
    obtain ⟨w, hw, hpin⟩ := hex
    refine ⟨w, hw.congr_family (fun U hU => ?_), hpin⟩
    ext t
    exact ⟨fun ht => ⟨hU, ht⟩, fun ht => ht.2⟩

end Instance

/-! ## The statements -/

/-- The operation `a b⁻¹ d`, taken coordinatewise, preserves every constraint relation of a coset
instance. -/
theorem def_2_1_maltsev_proved (J : Instance) (hJ : J.IsCoset) (c : J.C)
    (a b d : J.Local (J.scope c)) (ha : a ∈ J.rel c) (hb : b ∈ J.rel c) (hd : d ∈ J.rel c) :
    a * b⁻¹ * d ∈ J.rel c := by
  obtain ⟨H, g, hrel⟩ := hJ c
  rw [hrel] at ha hb hd ⊢
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at ha hb hd ⊢
  have key : g⁻¹ * (a * b⁻¹ * d) = (g⁻¹ * a) * (g⁻¹ * b)⁻¹ * (g⁻¹ * d) := by group
  rw [key]
  exact H.mul_mem (H.mul_mem ha (H.inv_mem hb)) hd

/-- `Coh_k`-stable families are closed under arbitrary coordinatewise union. -/
theorem def_2_2_union_closed_proved (J : Instance) (k : ℕ) (ℱ : Set J.Family)
    (hℱ : ∀ S ∈ ℱ, J.IsCohFamily k S) :
    J.IsCohFamily k (fun U => ⋃ S ∈ ℱ, S U) where
  subset_localSol := by
    rintro U hU t ht
    rcases Set.mem_iUnion₂.mp ht with ⟨S, hSℱ, htS⟩
    exact (hℱ S hSℱ).subset_localSol U hU htS
  restrict_mem := by
    rintro U W h hU t ht
    rcases Set.mem_iUnion₂.mp ht with ⟨S, hSℱ, htS⟩
    exact Set.mem_iUnion₂.mpr ⟨S, hSℱ, (hℱ S hSℱ).restrict_mem U W h hU t htS⟩
  exists_extension := by
    rintro U W h hU s hs
    rcases Set.mem_iUnion₂.mp hs with ⟨S, hSℱ, hsS⟩
    obtain ⟨t, htS, hres⟩ := (hℱ S hSℱ).exists_extension U W h hU s hsS
    exact ⟨t, Set.mem_iUnion₂.mpr ⟨S, hSℱ, htS⟩, hres⟩
  exists_pinned := by
    rintro U₀ hU₀ s₀ hs₀
    rcases Set.mem_iUnion₂.mp hs₀ with ⟨S, hSℱ, hs₀S⟩
    obtain ⟨w, hw, hpin⟩ := (hℱ S hSℱ).exists_pinned U₀ hU₀ s₀ hs₀S
    exact ⟨w, hw.of_subfamily (hℱ S hSℱ).toIsConsistentFamily
      (fun U _ t ht => Set.mem_iUnion₂.mpr ⟨S, hSℱ, ht⟩), hpin⟩

/-- The fixpoint is itself a `Coh_k`-family. -/
theorem def_2_2_fixpoint_isCohFamily_proved (J : Instance) (k : ℕ) :
    J.IsCohFamily k (J.cohFixpoint k) where
  subset_localSol := by
    rintro U hU t ⟨_, S, hS, ht⟩
    exact hS.subset_localSol U hU ht
  restrict_mem := by
    rintro U W h hU t ⟨_, S, hS, ht⟩
    exact ⟨(Finset.card_le_card h).trans hU, S, hS, hS.restrict_mem U W h hU t ht⟩
  exists_extension := by
    rintro U W h hU s ⟨_, S, hS, hs⟩
    obtain ⟨t, ht, hres⟩ := hS.exists_extension U W h hU s hs
    exact ⟨t, ⟨hU, S, hS, ht⟩, hres⟩
  exists_pinned := by
    rintro U₀ hU₀ s₀ ⟨_, S, hS, hs⟩
    obtain ⟨w, hw, hpin⟩ := hS.exists_pinned U₀ hU₀ s₀ hs
    exact ⟨w, hw.of_subfamily hS.toIsConsistentFamily
      (fun U hU t ht => ⟨hU, S, hS, ht⟩), hpin⟩

/-- The fixpoint is the largest `Coh_k`-family. -/
theorem def_2_2_fixpoint_largest_proved (J : Instance) (k : ℕ) (S : J.Family)
    (hS : J.IsCohFamily k S) (U : Finset J.X) (hU : U.card ≤ k) : S U ⊆ J.cohFixpoint k U :=
  fun _ ht => ⟨hU, S, hS, ht⟩

/-- `Coh_k` accepts if and only if a non-empty `Coh_k`-family exists. -/
theorem def_2_2_accepts_iff_proved (J : Instance) (k : ℕ) :
    J.Accepts k ↔ ∃ S : J.Family, J.IsCohFamily k S ∧ (S ∅).Nonempty := by
  constructor
  · intro h
    exact ⟨J.cohFixpoint k, def_2_2_fixpoint_isCohFamily_proved J k, h⟩
  · rintro ⟨S, hS, t, ht⟩
    exact ⟨t, by simp, S, hS, ht⟩

/-- Every set of the fixpoint on at most `k` variables is non-empty exactly when the algorithm
accepts. -/
theorem def_2_2_nonempty_iff_proved (J : Instance) (k : ℕ) :
    (∀ U : Finset J.X, U.card ≤ k → (J.cohFixpoint k U).Nonempty) ↔ J.Accepts k := by
  constructor
  · intro h
    exact h ∅ (by simp)
  · rintro ⟨s, hs⟩ U hU
    obtain ⟨t, ht, _⟩ := (def_2_2_fixpoint_isCohFamily_proved J k).exists_extension U ∅
      (Finset.empty_subset U) hU s hs
    exact ⟨t, ht⟩

/-- The restrictions of a solution lie in the fixpoint. -/
theorem def_2_2_sound_fixpoint_proved (J : Instance) (k : ℕ) (y : J.Assignment) (hy : y ∈ J.Sol)
    (U : Finset J.X) (hU : U.card ≤ k) : J.proj U y ∈ J.cohFixpoint k U :=
  ⟨hU, J.solutionFamily y, J.isCohFamily_solutionFamily k y hy, rfl⟩

/-- An instance with a solution is accepted. -/
theorem def_2_2_sound_proved (J : Instance) (k : ℕ) (h : J.Sol.Nonempty) : J.Accepts k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨J.proj ∅ y, def_2_2_sound_fixpoint_proved J k y hy ∅ (by simp)⟩

/-- The fixpoint of the first rule alone is a `k`-consistent family. -/
theorem def_2_2_consFixpoint_isConsistent_proved (J : Instance) (k : ℕ) :
    J.IsConsistentFamily k (J.consFixpoint k) where
  subset_localSol := by
    rintro U hU t ⟨_, S, hS, ht⟩
    exact hS.subset_localSol U hU ht
  restrict_mem := by
    rintro U W h hU t ⟨_, S, hS, ht⟩
    exact ⟨(Finset.card_le_card h).trans hU, S, hS, hS.restrict_mem U W h hU t ht⟩
  exists_extension := by
    rintro U W h hU s ⟨_, S, hS, hs⟩
    obtain ⟨t, ht, hres⟩ := hS.exists_extension U W h hU s hs
    exact ⟨t, ⟨hU, S, hS, ht⟩, hres⟩

/-- The fixpoint of the first rule alone is the greatest `k`-consistent family. -/
theorem def_2_2_consFixpoint_largest_proved (J : Instance) (k : ℕ) (S : J.Family)
    (hS : J.IsConsistentFamily k S) (U : Finset J.X) (hU : U.card ≤ k) :
    S U ⊆ J.consFixpoint k U :=
  fun _ ht => ⟨hU, S, hS, ht⟩

/-- `ℤ`-affine `k`-consistency is sound: an instance with a solution is accepted. -/
theorem def_2_2_affine_sound_proved (J : Instance) (k : ℕ) (h : J.Sol.Nonempty) :
    J.AffineAccepts k := by
  obtain ⟨y, hy⟩ := h
  have hcons := (J.isCohFamily_solutionFamily k y hy).toIsConsistentFamily
  exact ⟨J.solutionWeights y, (J.isAffineSol_solutionWeights k y).of_subfamily hcons
    (fun U hU => def_2_2_consFixpoint_largest_proved J k _ hcons U hU)⟩

/-- Every run of the removal process, from the starting sets until neither rule removes anything,
ends at the fixpoint. -/
theorem def_2_2_iteration_proved (J : Instance) (k n : ℕ) (S : ℕ → J.Family)
    (hstart : ∀ U : Finset J.X, U.card ≤ k → S 0 U = J.localSol U)
    (hstep : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k →
      S (i + 1) U ⊆ S i U ∧ ∀ t ∈ S i U, t ∉ S (i + 1) U → J.Removable k (S i) U t)
    (hend : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ S n U, ¬ J.Removable k (S n) U t)
    (U : Finset J.X) (hU : U.card ≤ k) : S n U = J.cohFixpoint k U := by
  have hfix := def_2_2_fixpoint_isCohFamily_proved J k
  have hkept : J.cohFixpoint k U ⊆ S n U := by
    refine Instance.subset_removalRun (R := J.Removable k) (T := J.cohFixpoint k) ?_
      (fun i hi V hV => (hstep i hi V hV).2)
      (fun F hF V hV t ht => Instance.not_removable_of_subfamily hfix hF hV ht) n le_rfl U hU
    intro V hV
    rw [hstart V hV]
    exact hfix.subset_localSol V hV
  have hloc : ∀ V : Finset J.X, V.card ≤ k → S n V ⊆ J.localSol V := by
    intro V hV
    rw [← hstart V hV]
    exact Instance.removalRun_subset_start (fun i hi W hW => (hstep i hi W hW).1) n le_rfl V hV
  have hcoh := Instance.isCohFamily_truncateFamily hloc hend
  refine Set.Subset.antisymm (fun t ht => ?_) hkept
  exact def_2_2_fixpoint_largest_proved J k _ hcoh U hU ⟨hU, ht⟩

/-- Every run of the first rule alone, from the starting sets until it removes nothing, ends at the
greatest `k`-consistent family. -/
theorem def_2_2_iteration_ruleOne_proved (J : Instance) (k n : ℕ) (S : ℕ → J.Family)
    (hstart : ∀ U : Finset J.X, U.card ≤ k → S 0 U = J.localSol U)
    (hstep : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k →
      S (i + 1) U ⊆ S i U ∧ ∀ t ∈ S i U, t ∉ S (i + 1) U → J.RemovableByRuleOne k (S i) U t)
    (hend : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ S n U, ¬ J.RemovableByRuleOne k (S n) U t)
    (U : Finset J.X) (hU : U.card ≤ k) : S n U = J.consFixpoint k U := by
  have hfix := def_2_2_consFixpoint_isConsistent_proved J k
  have hkept : J.consFixpoint k U ⊆ S n U := by
    refine Instance.subset_removalRun (R := J.RemovableByRuleOne k) (T := J.consFixpoint k) ?_
      (fun i hi V hV => (hstep i hi V hV).2)
      (fun F hF V hV t ht => Instance.not_removableByRuleOne_of_subfamily hfix hF hV ht)
      n le_rfl U hU
    intro V hV
    rw [hstart V hV]
    exact hfix.subset_localSol V hV
  have hloc : ∀ V : Finset J.X, V.card ≤ k → S n V ⊆ J.localSol V := by
    intro V hV
    rw [← hstart V hV]
    exact Instance.removalRun_subset_start (fun i hi W hW => (hstep i hi W hW).1) n le_rfl V hV
  have hcons := Instance.isConsistentFamily_truncateFamily hloc hend
  refine Set.Subset.antisymm (fun t ht => ?_) hkept
  exact def_2_2_consFixpoint_largest_proved J k _ hcons U hU ⟨hU, ht⟩

end CosetCSP
