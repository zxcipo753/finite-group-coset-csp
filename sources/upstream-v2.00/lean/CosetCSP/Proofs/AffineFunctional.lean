/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh
import CosetCSP.Proofs.PGroupRetraction

/-!
# An integer solution as a linear functional on functions of the assignments

A `ℤ`-affine `k`-solution on a `k`-consistent family gives every function of the assignments an
expectation modulo `p`. On a function of at most `k` variables it is the weighted sum over the
tuples on these variables. The expectation of `1` is `1`, and the expectation of a local
consequence of a constraint is `0`. With the local retraction of coset systems over `p`-groups this
gives the width bound of Theorem 2.4(1).
-/

namespace CosetCSP

/-! ## Inclusion and exclusion over the subsets of a set -/

section Mobius

variable {X A : Type*} [DecidableEq X] [AddCommGroup A]

/-- The alternating sum of `g` over the subsets of `V`. -/
def mobius (g : Finset X → A) (V : Finset X) : A :=
  ∑ W ∈ V.powerset, (-1 : ℤ) ^ (V \ W).card • g W

theorem mobius_insert (g : Finset X → A) {x : X} {V : Finset X} (hx : x ∉ V) :
    mobius g (insert x V) = mobius (fun W => g (insert x W)) V - mobius g V := by
  unfold mobius
  rw [Finset.sum_powerset_insert hx]
  have h1 : ∑ W ∈ V.powerset, (-1 : ℤ) ^ (insert x V \ W).card • g W =
      - ∑ W ∈ V.powerset, (-1 : ℤ) ^ (V \ W).card • g W := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hxW : x ∉ W := fun h => hx (Finset.mem_powerset.mp hW h)
    have e : insert x V \ W = insert x (V \ W) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, hy⟩
      · rintro (h | ⟨h, hy⟩)
        · exact ⟨Or.inl h, h ▸ hxW⟩
        · exact ⟨Or.inr h, hy⟩
    rw [e, Finset.card_insert_of_notMem (by simp [hx]), pow_succ, mul_neg_one, neg_smul]
  have h2 : ∑ W ∈ V.powerset, (-1 : ℤ) ^ (insert x V \ insert x W).card • g (insert x W) =
      ∑ W ∈ V.powerset, (-1 : ℤ) ^ (V \ W).card • g (insert x W) := by
    refine Finset.sum_congr rfl fun W _ => ?_
    have e : insert x V \ insert x W = V \ W := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h | h, hne, hW⟩
        · exact absurd h hne
        · exact ⟨h, hW⟩
      · rintro ⟨hV, hW⟩
        exact ⟨Or.inr hV, fun h => hx (h ▸ hV), hW⟩
    rw [e]
  rw [h1, h2]
  abel

/-- The alternating sums over all subsets of `U` add up to the value at `U`. -/
theorem sum_mobius (U : Finset X) (g : Finset X → A) : ∑ V ∈ U.powerset, mobius g V = g U := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp [mobius]
  | insert x U hx ih =>
    have e : ∑ V ∈ U.powerset, mobius g (insert x V) =
        ∑ V ∈ U.powerset, (mobius (fun W => g (insert x W)) V - mobius g V) :=
      Finset.sum_congr rfl fun V hV =>
        mobius_insert g fun h => hx (Finset.mem_powerset.mp hV h)
    rw [Finset.sum_powerset_insert hx, e, Finset.sum_sub_distrib, add_sub_cancel, ih]

end Mobius

/-! ## Cutting an assignment down to a set of variables -/

section Cut

variable {X : Type*} [DecidableEq X] {K : X → Type*} [∀ x, Group (K x)] {p : ℕ} [Fact p.Prime]

/-- The assignment that agrees with `σ` on `W` and is trivial elsewhere. -/
def cut (W : Finset X) (σ : ∀ x, K x) : ∀ x, K x := fun x => if x ∈ W then σ x else 1

theorem dependsOn_comp_cut (f : (∀ x, K x) → ZMod p) (W : Finset X) :
    DependsOn (f ∘ cut W) (W : Set X) := by
  intro σ τ h
  refine congrArg f (funext fun x => ?_)
  unfold cut
  split_ifs with hx
  · exact h x hx
  · rfl

theorem comp_cut_eq_self {f : (∀ x, K x) → ZMod p} {U : Finset X}
    (hf : DependsOn f (U : Set X)) : f ∘ cut U = f := by
  funext σ
  refine hf fun x hx => ?_
  unfold cut
  exact if_pos (Finset.mem_coe.mp hx)

theorem comp_cut_insert {f : (∀ x, K x) → ZMod p} {U : Finset X}
    (hf : DependsOn f (U : Set X)) {x : X} (hx : x ∉ U) (W : Finset X) :
    f ∘ cut (insert x W) = f ∘ cut W := by
  funext σ
  refine hf fun y hy => ?_
  have hne : y ≠ x := fun h => hx (h ▸ Finset.mem_coe.mp hy)
  simp [cut, hne]

variable (p K) in
/-- The part of a function that lives exactly on the variables of `V`. -/
def mobiusCut (V : Finset X) :
    ((∀ x, K x) → ZMod p) →ₗ[ZMod p] ((∀ x, K x) → ZMod p) :=
  ∑ W ∈ V.powerset, (-1 : ℤ) ^ (V \ W).card • LinearMap.funLeft (ZMod p) (ZMod p) (cut W)

theorem mobiusCut_apply (V : Finset X) (f : (∀ x, K x) → ZMod p) :
    mobiusCut K p V f = mobius (fun W => f ∘ cut W) V := by
  unfold mobiusCut mobius
  rw [LinearMap.sum_apply]
  rfl

theorem dependsOn_mobiusCut (V : Finset X) (f : (∀ x, K x) → ZMod p) :
    DependsOn (mobiusCut K p V f) (V : Set X) := by
  intro σ τ h
  rw [mobiusCut_apply]
  unfold mobius
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun W hW => ?_
  have e : (f ∘ cut W) σ = (f ∘ cut W) τ :=
    dependsOn_comp_cut f W fun x hx => h x (Finset.mem_powerset.mp hW hx)
  simp only [Pi.smul_apply, e]

theorem mobiusCut_eq_zero {f : (∀ x, K x) → ZMod p} {U V : Finset X}
    (hf : DependsOn f (U : Set X)) (hV : ¬ V ⊆ U) : mobiusCut K p V f = 0 := by
  obtain ⟨x, hxV, hxU⟩ := Finset.not_subset.mp hV
  rw [mobiusCut_apply, ← Finset.insert_erase hxV,
    mobius_insert _ (Finset.notMem_erase x V), sub_eq_zero]
  exact congrArg (fun g => mobius g (V.erase x)) (funext fun W => comp_cut_insert hf hxU W)

end Cut

/-! ## The expectation -/

namespace Instance

variable (J : Instance) (p : ℕ) [Fact p.Prime]

/-- The assignment that agrees with `t` on `U` and is trivial elsewhere. -/
def extend {U : Finset J.X} (t : J.Local U) : J.Assignment :=
  fun x => if h : x ∈ U then t ⟨x, h⟩ else 1

theorem proj_extend {U : Finset J.X} (t : J.Local U) : J.proj U (J.extend t) = t := by
  funext x
  exact dif_pos x.2

theorem proj_extend_restrict {U W : Finset J.X} (h : W ⊆ U) (t : J.Local U) :
    J.proj W (J.extend t) = J.restrict h t := by
  funext x
  exact dif_pos (h x.2)

/-- The weighted sum of a function over the tuples on `U`. -/
def meanOn (w : J.Weights) (U : Finset J.X) : (J.Assignment → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ t : J.Local U, (w U t : ZMod p) • LinearMap.proj (J.extend t)

theorem meanOn_apply (w : J.Weights) (U : Finset J.X) (f : J.Assignment → ZMod p) :
    J.meanOn p w U f = ∑ t : J.Local U, (w U t : ZMod p) * f (J.extend t) := by
  unfold meanOn
  rw [LinearMap.sum_apply]
  rfl

/-- The expectation of a function under the weights, assembled from its parts on the sets of at
most `k` variables. -/
def mean (k : ℕ) (w : J.Weights) : (J.Assignment → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ V ∈ (Finset.univ : Finset J.X).powerset.filter (fun V => V.card ≤ k),
    (J.meanOn p w V) ∘ₗ (mobiusCut J.K p V)

variable {J}

/-- On a consistent family the marginal condition holds for every tuple, inside the family or
not. -/
theorem marginal_all {k : ℕ} {S : J.Family} {w : J.Weights} (hS : J.IsConsistentFamily k S)
    (hw : J.IsAffineSol k S w) {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k)
    (s : J.Local W) : (∑ t : J.Local U, if J.restrict h t = s then w U t else 0) = w W s := by
  by_cases hs : s ∈ S W
  · exact hw.marginal U W h hU s hs
  · rw [hw.support W ((Finset.card_le_card h).trans hU) s hs]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with e
    · exact hw.support U hU t fun ht => hs (e ▸ hS.restrict_mem U W h hU t ht)
    · rfl

variable {p}

theorem meanOn_eq_of_subset {k : ℕ} {S : J.Family} {w : J.Weights} (hS : J.IsConsistentFamily k S)
    (hw : J.IsAffineSol k S w) {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k)
    {f : J.Assignment → ZMod p} (hf : DependsOn f (W : Set J.X)) :
    J.meanOn p w U f = J.meanOn p w W f := by
  have e : ∀ t : J.Local U, f (J.extend t) = f (J.extend (J.restrict h t)) := by
    intro t
    refine hf fun x hx => ?_
    have hxW : x ∈ W := Finset.mem_coe.mp hx
    simp [extend, restrict, hxW, h hxW]
  rw [J.meanOn_apply, J.meanOn_apply]
  calc ∑ t : J.Local U, (w U t : ZMod p) * f (J.extend t)
      = ∑ t : J.Local U, ∑ s : J.Local W,
          if J.restrict h t = s then (w U t : ZMod p) * f (J.extend s) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), e t]
    _ = ∑ s : J.Local W, (w W s : ZMod p) * f (J.extend s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← marginal_all hS hw h hU s, Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp

/-- On a function of at most `k` variables the expectation is the weighted sum on these
variables. -/
theorem mean_eq_meanOn {k : ℕ} {S : J.Family} {w : J.Weights} (hS : J.IsConsistentFamily k S)
    (hw : J.IsAffineSol k S w) {U : Finset J.X} (hU : U.card ≤ k)
    {f : J.Assignment → ZMod p} (hf : DependsOn f (U : Set J.X)) :
    J.mean p k w f = J.meanOn p w U f := by
  have hsub : U.powerset ⊆
      (Finset.univ : Finset J.X).powerset.filter (fun V => V.card ≤ k) := by
    intro V hV
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ V, (Finset.card_le_card (Finset.mem_powerset.mp hV)).trans hU⟩
  unfold mean
  rw [LinearMap.sum_apply, ← Finset.sum_subset hsub]
  · have e : ∀ V ∈ U.powerset, (J.meanOn p w V ∘ₗ mobiusCut J.K p V) f =
        J.meanOn p w U (mobiusCut J.K p V f) := fun V hV =>
      (meanOn_eq_of_subset hS hw (Finset.mem_powerset.mp hV) hU (dependsOn_mobiusCut V f)).symm
    rw [Finset.sum_congr rfl e, ← map_sum]
    refine congrArg _ ?_
    simp only [mobiusCut_apply]
    rw [sum_mobius, comp_cut_eq_self hf]
  · intro V _ hV
    rw [LinearMap.comp_apply, mobiusCut_eq_zero hf (fun h => hV (Finset.mem_powerset.mpr h)),
      map_zero]

theorem mean_one {k : ℕ} {S : J.Family} {w : J.Weights} (hS : J.IsConsistentFamily k S)
    (hw : J.IsAffineSol k S w) : J.mean p k w 1 = 1 := by
  have h0 : (∅ : Finset J.X).card ≤ k := by simp
  have hdep : DependsOn (1 : J.Assignment → ZMod p) ((∅ : Finset J.X) : Set J.X) :=
    fun _ _ _ => rfl
  rw [mean_eq_meanOn hS hw h0 hdep, J.meanOn_apply]
  simp only [Pi.one_apply, mul_one]
  rw [← Int.cast_sum, hw.sum_one ∅ h0, Int.cast_one]

/-! ## The coset system of an instance -/

variable (J)

/-- The projection of the assignments onto the tuples on `U`, as a homomorphism. -/
def projHom (U : Finset J.X) : J.Assignment →* J.Local U :=
  MonoidHom.mk' (J.proj U) fun _ _ => rfl

/-- The constraints of a coset instance, written on assignments. -/
noncomputable def toSystem (hJ : J.IsCoset) {r : ℕ} (hr : J.Arity r) : CosetSystem J.K J.C r where
  scope := J.scope
  card_scope := hr
  point c := J.extend (hJ c).choose_spec.choose
  sub c := ((hJ c).choose).comap (J.projHom (J.scope c))
  cyl c a ha := by
    have h1 : J.projHom (J.scope c) a = 1 := funext fun x => ha x.1 x.2
    rw [Subgroup.mem_comap, h1]
    exact one_mem _

theorem toSystem_sat (hJ : J.IsCoset) {r : ℕ} (hr : J.Arity r) (c : J.C) (σ : J.Assignment) :
    (J.toSystem hJ hr).Sat c σ ↔ J.proj (J.scope c) σ ∈ J.rel c := by
  have hrel := (hJ c).choose_spec.choose_spec
  have h1 : J.projHom (J.scope c) ((J.extend (hJ c).choose_spec.choose)⁻¹ * σ) =
      (hJ c).choose_spec.choose⁻¹ * J.proj (J.scope c) σ := by
    rw [map_mul, map_inv]
    exact congrArg (fun a => a⁻¹ * J.proj (J.scope c) σ) (J.proj_extend _)
  have h2 : J.proj (J.scope c) σ ∈ J.rel c ↔
      (hJ c).choose_spec.choose⁻¹ * J.proj (J.scope c) σ ∈ (hJ c).choose := by
    conv_lhs => rw [hrel]
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  rw [h2, ← h1]
  rfl

variable {J}

/-- The expectation vanishes on the local consequences of the constraints. -/
theorem mean_eq_zero_of_mem_der {k : ℕ} {S : J.Family} {w : J.Weights}
    (hS : J.IsConsistentFamily k S) (hw : J.IsAffineSol k S w) (hJ : J.IsCoset) {r : ℕ}
    (hr : J.Arity r) {f : J.Assignment → ZMod p} (hf : f ∈ Der p (J.toSystem hJ hr) k) :
    J.mean p k w f = 0 := by
  have h : Der p (J.toSystem hJ hr) k ≤ LinearMap.ker (J.mean p k w) := by
    unfold Der
    rw [Submodule.span_le]
    rintro f ⟨c, U, hsub, hU, hdep, h0⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mean_eq_meanOn hS hw hU hdep, J.meanOn_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t ∈ S U
    · have hsat : (J.toSystem hJ hr).Sat c (J.extend t) := by
        rw [toSystem_sat]
        have hsc : J.scope c ⊆ U := hsub
        rw [J.proj_extend_restrict hsc]
        exact hS.subset_localSol U hU ht c hsc
      rw [h0 _ hsat, mul_zero]
    · rw [hw.support U hU t ht, Int.cast_zero, zero_mul]
  exact h hf

end Instance

/-! ## The width bound over `p`-groups -/

/-- For domain groups of order at most `p ^ L` and arity `r` there is a width `k` such that a coset
instance with a `ℤ`-affine `k`-solution on a `k`-consistent family has a solution, and such that
every sum of functions of at most `r` variables that vanishes on all solutions has expectation `0`
under that `ℤ`-affine solution. -/
theorem exists_width_pGroup (p : ℕ) [Fact p.Prime] (L r : ℕ) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Arity r →
      (∀ x, ∃ e ≤ L, Nat.card (J.K x) = p ^ e) →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty ∧
          ∀ F ∈ Loc p J.K r, (∀ y ∈ J.Sol, F y = 0) → J.mean p k w F = 0 := by
  obtain ⟨δ, κ, k₀, h⟩ := exists_dichotomy.{0, 0, 0} p L r
  refine ⟨max r (max k₀ (κ r)), le_max_left _ _, fun J hJ hr hcard S w hS hw => ?_⟩
  rcases h J.X J.K J.C (J.toSystem hJ hr) hcard with h1 | ⟨π, hπ, hsat⟩
  · exfalso
    have h2 := Instance.mean_eq_zero_of_mem_der hS hw hJ hr
      (der_mono ((le_max_left _ _).trans (le_max_right r _)) h1)
    rw [Instance.mean_one hS hw] at h2
    exact one_ne_zero h2
  · have hsol : ∀ σ, π σ ∈ J.Sol := fun σ c => (J.toSystem_sat hJ hr c (π σ)).mp (hsat σ c)
    refine ⟨⟨π 1, hsol 1⟩, fun F hF h0 => ?_⟩
    have h2 := (hπ r F hF).2
    have h3 : F ∘ π = 0 := funext fun σ => h0 _ (hsol σ)
    rw [h3, zero_sub, Submodule.neg_mem_iff] at h2
    exact Instance.mean_eq_zero_of_mem_der hS hw hJ hr
      (der_mono ((le_max_right _ _).trans (le_max_right r _)) h2)

end CosetCSP
