/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Polynomials
import CosetCSP.Proofs.Theorem24

/-!
# Theorem 2.4(1): Nullstellensatz representations of bounded scope-width

The function form of the dichotomy over `p`-groups gives a function in the local consequences of the
constraints. This module turns such a function into a Nullstellensatz representation of bounded
scope-width:

* a function of the coordinates of a set `U` of variables which vanishes wherever a constraint with
  scope in `U` holds is the value of a combination of coset-defining polynomials of that constraint,
  with coefficients in the coordinates of `U` (indicator polynomials of the points of `U`);
* a polynomial that vanishes at all points is a combination of field equations, and the reduction of
  a monomial does not enlarge its set of variables.
-/

namespace CosetCSP

namespace PolyRep

open MvPolynomial

variable {J : Instance} {p : ℕ} [Fact p.Prime] (κ : J.Coordinates p)

/-! ## Values of polynomials on assignments -/

/-- The function on assignments given by a polynomial in the coordinates. -/
noncomputable def values :
    MvPolynomial κ.Var (ZMod p) →ₗ[ZMod p] (J.Assignment → ZMod p) where
  toFun P y := eval (κ.point y) P
  map_add' P Q := funext fun y => map_add _ P Q
  map_smul' a P := funext fun y => by simp [smul_eval]

theorem values_apply (P : MvPolynomial κ.Var (ZMod p)) (y : J.Assignment) :
    values κ P y = eval (κ.point y) P := rfl

theorem polyVars_subset_iff (P : MvPolynomial κ.Var (ZMod p)) (U : Finset J.X) :
    κ.polyVars P ⊆ U ↔ ∀ v ∈ P.vars, v.1 ∈ U :=
  Finset.image_subset_iff

/-- A polynomial in the coordinates of `U` sees only the values on `U`. -/
theorem eval_point_congr {P : MvPolynomial κ.Var (ZMod p)} {U : Finset J.X}
    (hP : κ.polyVars P ⊆ U) {σ τ : J.Assignment} (h : ∀ x ∈ U, σ x = τ x) :
    eval (κ.point σ) P = eval (κ.point τ) P := by
  refine eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
  unfold Instance.Coordinates.point
  rw [h v.1 ((polyVars_subset_iff κ P U).mp hP v hv)]

omit [Fact p.Prime] in
/-- Every point of the coordinate space is the point of an assignment. -/
theorem exists_point_eq (a : κ.Var → ZMod p) : ∃ y : J.Assignment, κ.point y = a := by
  refine ⟨fun x => (κ.coord x).symm fun j => a ⟨x, j⟩, funext fun v => ?_⟩
  unfold Instance.Coordinates.point
  rw [Equiv.apply_symm_apply]

theorem monomialVars_subset_polyVars {P : MvPolynomial κ.Var (ZMod p)} {m : κ.Var →₀ ℕ}
    (hm : m ∈ P.support) : κ.monomialVars m ⊆ κ.polyVars P :=
  Finset.image_subset_image fun _ hv => (mem_vars_iff_mem_support _).mpr ⟨m, hm, hv⟩

theorem polyVars_monomial (m : κ.Var →₀ ℕ) {a : ZMod p} (ha : a ≠ 0) :
    κ.polyVars (monomial m a) = κ.monomialVars m := by
  classical
  unfold Instance.Coordinates.polyVars Instance.Coordinates.monomialVars
  rw [vars_monomial ha]

theorem values_monomial_mem_loc (m : κ.Var →₀ ℕ) (a : ZMod p) {r : ℕ}
    (hm : (κ.monomialVars m).card ≤ r) : values κ (monomial m a) ∈ Loc p J.K r := by
  by_cases ha : a = 0
  · rw [ha, monomial_zero, map_zero]
    exact Submodule.zero_mem _
  · refine mem_loc_of_dependsOn (κ.monomialVars m) hm fun σ τ h => ?_
    exact eval_point_congr κ (polyVars_monomial κ m ha).le fun x hx => h x hx

/-- A polynomial of group-variable degree at most `r` is a sum of functions of at most `r`
variables. -/
theorem values_mem_loc {F : MvPolynomial κ.Var (ZMod p)} {r : ℕ} (hF : κ.GroupDegreeLE r F) :
    values κ F ∈ Loc p J.K r := by
  rw [F.as_sum, map_sum]
  exact Submodule.sum_mem _ fun m hm => values_monomial_mem_loc κ m _ (hF m hm)

/-! ## Representations as a subspace -/

variable (gen : J.C → Set (MvPolynomial κ.Var (ZMod p)))

/-- The polynomials with a representation of scope-width at most `k`. -/
noncomputable def represented (k : ℕ) : Submodule (ZMod p) (MvPolynomial κ.Var (ZMod p)) where
  carrier := {F | κ.HasRepresentation gen k F}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
  add_mem' := by
    rintro F F' ⟨n, Q, A, hA, hF, hW⟩ ⟨n', Q', A', hA', hF', hW'⟩
    refine ⟨n + n', Fin.append Q Q', Fin.append A A', fun i => ?_, ?_, fun i => ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hA j
      · simpa only [Fin.append_right] using hA' j
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← hF, ← hF']
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hW j
      · simpa only [Fin.append_right] using hW' j
  smul_mem' := by
    rintro a F ⟨n, Q, A, hA, hF, hW⟩
    refine ⟨n, fun i => a • Q i, A, hA, ?_, fun i m hm => hW i m (support_smul hm)⟩
    simp only [hF, Finset.smul_sum, smul_mul_assoc]

/-- One product of a coefficient and a generator, all in the coordinates of at most `k`
variables. -/
theorem mul_mem_represented {k : ℕ} {Q A : MvPolynomial κ.Var (ZMod p)}
    (hA : (∃ c, A ∈ gen c) ∨ ∃ v, A = κ.fieldEquation v) (U : Finset J.X) (hU : U.card ≤ k)
    (hQU : κ.polyVars Q ⊆ U) (hAU : κ.polyVars A ⊆ U) : Q * A ∈ represented κ gen k := by
  refine ⟨1, fun _ => Q, fun _ => A, fun _ => hA, by simp, fun _ m hm => ?_⟩
  exact (Finset.card_le_card (Finset.union_subset
    ((monomialVars_subset_polyVars κ hm).trans hQU) hAU)).trans hU

theorem groupDegreeLE_of_represented {k : ℕ} {F : MvPolynomial κ.Var (ZMod p)}
    (hF : F ∈ represented κ gen k) : κ.GroupDegreeLE k F := by
  classical
  obtain ⟨n, Q, A, -, rfl, hW⟩ := hF
  intro m hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hi)
  refine (Finset.card_le_card ?_).trans (hW i a ha)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  · exact Finset.mem_union_right _ (monomialVars_subset_polyVars κ hb
      (Finset.mem_image_of_mem _ h))

/-! ## Field equations -/

theorem polyVars_fieldEquation (v : κ.Var) : κ.polyVars (κ.fieldEquation v) ⊆ {v.1} := by
  classical
  rw [polyVars_subset_iff]
  intro u hu
  unfold Instance.Coordinates.fieldEquation at hu
  rcases Finset.mem_union.mp (vars_sub_subset _ hu) with h | h
  · have h' := vars_pow _ _ h
    rw [vars_X, Finset.mem_singleton] at h'
    simp [h']
  · rw [vars_X, Finset.mem_singleton] at h
    simp [h]

theorem eval_fieldEquation (v : κ.Var) (a : κ.Var → ZMod p) :
    eval a (κ.fieldEquation v) = 0 := by
  simp [Instance.Coordinates.fieldEquation, ZMod.pow_card]

/-- Modulo the field equations every monomial equals a monomial with exponents below `p` in no
further variables. -/
theorem exists_reduced_monomial {k : ℕ} (m : κ.Var →₀ ℕ) (hm : (κ.monomialVars m).card ≤ k) :
    ∃ m' : κ.Var →₀ ℕ, (∀ v, m' v < p) ∧
      values κ (monomial m 1) = values κ (monomial m' 1) ∧
      monomial m 1 - monomial m' 1 ∈ represented κ gen k := by
  classical
  have hp : p.Prime := Fact.out
  induction hn : m.degree using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases hlt : ∀ v, m v < p
    · exact ⟨m, hlt, rfl, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · push Not at hlt
      obtain ⟨v, hv⟩ := hlt
      set m₁ := m - Finsupp.single v p with hm₁
      have hsplit : m₁ + Finsupp.single v p = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv)
      set m₂ := m₁ + Finsupp.single v 1 with hm₂
      have hvm : v ∈ m.support := Finsupp.mem_support_iff.mpr (by
        have := hp.two_le
        omega)
      have h1 : m₁.support ⊆ m.support := Finsupp.support_tsub
      have h2 : m₂.support ⊆ m.support := by
        refine Finsupp.support_add.trans (Finset.union_subset h1 ?_)
        refine Finsupp.support_single_subset.trans ?_
        simpa using Finsupp.mem_support_iff.mp hvm
      have hdeg : m₂.degree < n := by
        have e1 : m₁.degree + p = n := by
          rw [← hn]
          conv_rhs => rw [← hsplit]
          rw [map_add, Finsupp.degree_single]
        have e2 : m₂.degree = m₁.degree + 1 := by
          rw [hm₂, map_add, Finsupp.degree_single]
        have := hp.two_le
        omega
      have hstep : monomial m (1 : ZMod p) - monomial m₂ 1 =
          monomial m₁ 1 * κ.fieldEquation v := by
        unfold Instance.Coordinates.fieldEquation
        rw [mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial, one_mul,
          hsplit]
      obtain ⟨m', hm', hval, hmem⟩ := ih m₂.degree hdeg m₂
        ((Finset.card_le_card (Finset.image_subset_image h2)).trans hm) rfl
      refine ⟨m', hm', ?_, ?_⟩
      · rw [← hval]
        refine funext fun y => sub_eq_zero.mp ?_
        rw [values_apply, values_apply, ← map_sub, hstep, map_mul, eval_fieldEquation, mul_zero]
      · rw [← sub_add_sub_cancel _ (monomial m₂ (1 : ZMod p))]
        refine Submodule.add_mem _ ?_ hmem
        rw [hstep]
        refine mul_mem_represented κ gen (Or.inr ⟨v, rfl⟩) (κ.monomialVars m) hm ?_ ?_
        · rw [polyVars_monomial κ m₁ one_ne_zero]
          exact Finset.image_subset_image h1
        · refine (polyVars_fieldEquation κ v).trans ?_
          rw [Finset.singleton_subset_iff]
          exact Finset.mem_image_of_mem _ hvm

/-- A polynomial of group-variable degree at most `k` that vanishes at all points is represented
with scope-width at most `k` (by the field equations alone). -/
theorem mem_represented_of_values_eq_zero {k : ℕ} {D : MvPolynomial κ.Var (ZMod p)}
    (hD : κ.GroupDegreeLE k D) (h0 : values κ D = 0) : D ∈ represented κ gen k := by
  classical
  have hp : p.Prime := Fact.out
  have h : ∀ m : D.support, ∃ m' : κ.Var →₀ ℕ, (∀ v, m' v < p) ∧
      values κ (monomial m.1 1) = values κ (monomial m' 1) ∧
      monomial m.1 1 - monomial m' 1 ∈ represented κ gen k :=
    fun m => exists_reduced_monomial κ gen m.1 (hD m.1 m.2)
  choose red hlt hval hmem using h
  set R : MvPolynomial κ.Var (ZMod p) := ∑ m : D.support, D.coeff m.1 • monomial (red m) 1 with hR
  have hsum : D = ∑ m : D.support, D.coeff m.1 • monomial m.1 (1 : ZMod p) := by
    conv_lhs => rw [D.as_sum]
    rw [← Finset.sum_coe_sort D.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdiff : D - R = ∑ m : D.support,
      D.coeff m.1 • (monomial m.1 (1 : ZMod p) - monomial (red m) 1) := by
    conv_lhs => enter [1]; rw [hsum]
    rw [hR, ← Finset.sum_sub_distrib]
    simp only [smul_sub]
  have hRval : values κ R = 0 := by
    have e : values κ R = values κ D := by
      conv_rhs => rw [hsum]
      rw [hR, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, map_smul, hval m]
    rw [e, h0]
  have hR0 : R = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset R (fun _ => Finset.univ) (fun v => ?_)
      fun a _ => ?_
    · rw [Finset.card_univ, ZMod.card, degreeOf_lt_iff hp.pos]
      intro m hm
      obtain ⟨m₀, -, hm₀⟩ := Finset.mem_biUnion.mp (support_sum hm)
      have := support_monomial_subset (support_smul hm₀)
      rw [Finset.mem_singleton] at this
      rw [this]
      exact hlt m₀ v
    · obtain ⟨y, rfl⟩ := exists_point_eq κ a
      exact congrFun hRval y
  rw [← sub_zero D, ← hR0, hdiff]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hmem m)

/-! ## Indicator polynomials of points -/

/-- The polynomial that is `1` on the assignments which agree with `σ₀` on `U` and `0` on all
others. -/
noncomputable def indicator (U : Finset J.X) (σ₀ : J.Assignment) :
    MvPolynomial κ.Var (ZMod p) :=
  ∏ v ∈ Finset.univ.filter (fun v : κ.Var => v.1 ∈ U),
    (1 - (X v - C (κ.point σ₀ v)) ^ (p - 1))

theorem polyVars_indicator (U : Finset J.X) (σ₀ : J.Assignment) :
    κ.polyVars (indicator κ U σ₀) ⊆ U := by
  classical
  rw [polyVars_subset_iff]
  intro u hu
  obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp (vars_prod _ hu)
  rcases Finset.mem_union.mp (vars_sub_subset _ huv) with h | h
  · simp at h
  · have h' := vars_pow _ _ h
    rcases Finset.mem_union.mp (vars_sub_subset _ h') with h'' | h''
    · rw [vars_X, Finset.mem_singleton] at h''
      rw [h'']
      exact (Finset.mem_filter.mp hv).2
    · simp at h''

theorem eval_indicator_of_agree {U : Finset J.X} {σ σ₀ : J.Assignment}
    (h : ∀ x ∈ U, σ x = σ₀ x) : eval (κ.point σ) (indicator κ U σ₀) = 1 := by
  have hp : p.Prime := Fact.out
  unfold indicator
  rw [map_prod]
  refine Finset.prod_eq_one fun v hv => ?_
  have e : κ.point σ v = κ.point σ₀ v := by
    unfold Instance.Coordinates.point
    rw [h v.1 (Finset.mem_filter.mp hv).2]
  have h1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  rw [map_sub, map_one, map_pow, map_sub, eval_X, eval_C, e, sub_self, zero_pow h1, sub_zero]

theorem eval_indicator_of_ne {U : Finset J.X} {σ σ₀ : J.Assignment} {x : J.X} (hx : x ∈ U)
    (h : σ x ≠ σ₀ x) : eval (κ.point σ) (indicator κ U σ₀) = 0 := by
  have h1 : κ.coord x (σ x) ≠ κ.coord x (σ₀ x) := fun e => h ((κ.coord x).injective e)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
  unfold indicator
  rw [map_prod]
  refine Finset.prod_eq_zero (i := ⟨x, j⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) ?_
  have e : κ.point σ ⟨x, j⟩ - κ.point σ₀ ⟨x, j⟩ ≠ 0 := sub_ne_zero.mpr hj
  rw [map_sub, map_one, map_pow, map_sub, eval_X, eval_C, ZMod.pow_card_sub_one_eq_one e,
    sub_self]

/-! ## Local consequences are represented -/

variable {gen}

/-- A function of the variables of `U` that vanishes wherever a constraint with scope in `U` holds
is the value of a represented polynomial. -/
theorem exists_represented_of_vanishing (hgen : κ.IsDefining gen) {k : ℕ} (c : J.C)
    (U : Finset J.X) (hsub : J.scope c ⊆ U) (hU : U.card ≤ k) (g : J.Assignment → ZMod p)
    (hg : DependsOn g (U : Set J.X))
    (h0 : ∀ σ, J.proj (J.scope c) σ ∈ J.rel c → g σ = 0) :
    ∃ P ∈ represented κ gen k, values κ P = g := by
  classical
  have key : ∀ t : J.Local U, ∃ P ∈ represented κ gen k,
      values κ P = fun σ => if J.proj U σ = t then g (J.extend t) else 0 := by
    intro t
    by_cases ht : g (J.extend t) = 0
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      funext σ
      simp [ht]
    have hns : J.proj (J.scope c) (J.extend t) ∉ J.rel c := fun h => ht (h0 _ h)
    rw [← hgen.forall_eval_eq_zero_iff] at hns
    push Not at hns
    obtain ⟨A, hA, hne⟩ := hns
    have hAU : κ.polyVars A ⊆ U := (hgen.polyVars_subset c A hA).trans hsub
    set a := eval (κ.point (J.extend t)) A with ha
    refine ⟨(C (g (J.extend t) * a⁻¹) * indicator κ U (J.extend t)) * A, ?_, ?_⟩
    · refine mul_mem_represented κ gen (Or.inl ⟨c, hA⟩) U hU ?_ hAU
      rw [C_mul']
      refine (polyVars_subset_iff κ _ U).mpr fun v hv => ?_
      obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).mp hv
      exact (polyVars_subset_iff κ _ U).mp (polyVars_indicator κ U (J.extend t)) v
        ((mem_vars_iff_mem_support v).mpr ⟨d, support_smul hd, hvd⟩)
    · funext σ
      rw [values_apply, map_mul, map_mul, eval_C]
      split_ifs with h
      · have hag : ∀ x ∈ U, σ x = J.extend t x := by
          intro x hx
          have e := congrFun (h.trans (J.proj_extend t).symm) ⟨x, hx⟩
          exact e
        rw [eval_indicator_of_agree κ hag, eval_point_congr κ hAU hag, ← ha, mul_one,
          inv_mul_cancel_right₀ hne]
      · have : ∃ x ∈ U, σ x ≠ J.extend t x := by
          by_contra hcon
          push Not at hcon
          refine h (Eq.trans ?_ (J.proj_extend t))
          exact funext fun x => hcon x.1 x.2
        obtain ⟨x, hx, hxne⟩ := this
        rw [eval_indicator_of_ne κ hx hxne, mul_zero, zero_mul]
  choose P hP hval using key
  refine ⟨∑ t, P t, Submodule.sum_mem _ fun t _ => hP t, ?_⟩
  rw [map_sum]
  funext σ
  rw [Finset.sum_apply]
  simp only [hval]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  refine hg fun x hx => ?_
  exact congrFun (J.proj_extend (J.proj U σ)) ⟨x, hx⟩

/-- Every local consequence of the constraints is the value of a represented polynomial. -/
theorem der_le_map_represented (hgen : κ.IsDefining gen) (hJ : J.IsCoset) {r : ℕ}
    (hr : J.Arity r) (k : ℕ) :
    Der p (J.toSystem hJ hr) k ≤ (represented κ gen k).map (values κ) := by
  unfold Der
  rw [Submodule.span_le]
  rintro f ⟨c, U, hsub, hU, hdep, h0⟩
  exact exists_represented_of_vanishing κ hgen c U hsub hU f hdep fun σ hσ =>
    h0 σ ((J.toSystem_sat hJ hr c σ).mpr hσ)

/-- A polynomial of group-variable degree at most `k` whose values are a local consequence of width
`k` has a representation of scope-width at most `k`. -/
theorem mem_represented_of_values_mem_der (hgen : κ.IsDefining gen) (hJ : J.IsCoset) {r : ℕ}
    (hr : J.Arity r) {k : ℕ} {F : MvPolynomial κ.Var (ZMod p)} (hF : κ.GroupDegreeLE k F)
    (h : values κ F ∈ Der p (J.toSystem hJ hr) k) : F ∈ represented κ gen k := by
  classical
  obtain ⟨P, hP, hPF⟩ := der_le_map_represented κ hgen hJ hr k h
  have hD : κ.GroupDegreeLE k (F - P) := by
    intro m hm
    rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
    · exact hF m h
    · exact groupDegreeLE_of_represented κ gen hP m h
  have h0 : values κ (F - P) = 0 := by rw [map_sub, hPF, sub_self]
  have := Submodule.add_mem _ hP (mem_represented_of_values_eq_zero κ gen hD h0)
  rwa [add_sub_cancel] at this

/-- A local consequence of the constraints vanishes on every common solution. -/
theorem apply_eq_zero_of_mem_der {X : Type*} {K : X → Type*} [∀ x, Group (K x)] {ι : Type*}
    {r k : ℕ} {T : CosetSystem K ι r} {f : (∀ x, K x) → ZMod p} (hf : f ∈ Der p T k)
    {σ : ∀ x, K x} (hσ : ∀ c, T.Sat c σ) : f σ = 0 := by
  unfold Der at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c, U, -, -, -, h0⟩ := hf
    exact h0 σ (hσ c)
  | zero => rfl
  | add f g _ _ ihf ihg => simp [ihf, ihg]
  | smul a f _ ih => simp [ih]

end PolyRep

theorem thm_2_4_1_nullstellensatz_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι]
    (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ)
    (_hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (gen : J.C → Set (MvPolynomial κ.Var (ZMod p))), κ.IsDefining gen →
      ∀ F : MvPolynomial κ.Var (ZMod p), κ.GroupDegreeLE r F →
        (∀ y ∈ J.Sol, MvPolynomial.eval (κ.point y) F = 0) → κ.HasRepresentation gen k F := by
  obtain ⟨L, hL⟩ := exists_card_bound p G hG
  obtain ⟨δ, bound, k₀, h⟩ := exists_dichotomy.{0, 0, 0} p L r
  refine ⟨max r (max k₀ (bound r)), le_max_left _ _,
    fun J hJ hO hA hne κ gen hgen F hF h0 => ?_⟩
  rcases h J.X J.K J.C (J.toSystem hJ hA) (card_of_over p G hL hO) with h1 | ⟨π, hπ, hsat⟩
  · obtain ⟨y, hy⟩ := hne
    have := PolyRep.apply_eq_zero_of_mem_der h1 (σ := y) fun c =>
      (J.toSystem_sat hJ hA c y).mpr (hy c)
    exact absurd this one_ne_zero
  · have hsol : ∀ σ, π σ ∈ J.Sol := fun σ c => (J.toSystem_sat hJ hA c (π σ)).mp (hsat σ c)
    have h2 := (hπ r _ (PolyRep.values_mem_loc κ hF)).2
    have h3 : PolyRep.values κ F ∘ π = 0 := funext fun σ => h0 _ (hsol σ)
    rw [h3, zero_sub, Submodule.neg_mem_iff] at h2
    exact PolyRep.mem_represented_of_values_mem_der κ hgen hJ hA
      (fun m hm => (hF m hm).trans (le_max_left _ _))
      (der_mono ((le_max_right _ _).trans (le_max_right r _)) h2)

theorem thm_2_4_1_nullstellensatz_one_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι]
    (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ)
    (_hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      ¬ J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (gen : J.C → Set (MvPolynomial κ.Var (ZMod p))), κ.IsDefining gen →
        κ.HasRepresentation gen k 1 := by
  obtain ⟨L, hL⟩ := exists_card_bound p G hG
  obtain ⟨δ, bound, k₀, h⟩ := exists_dichotomy.{0, 0, 0} p L r
  refine ⟨max r k₀, le_max_left _ _, fun J hJ hO hA hne κ gen hgen => ?_⟩
  rcases h J.X J.K J.C (J.toSystem hJ hA) (card_of_over p G hL hO) with h1 | ⟨π, _, hsat⟩
  · have hdeg : κ.GroupDegreeLE (max r k₀) 1 := by
      classical
      intro m hm
      rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
      simp [hm, Instance.Coordinates.monomialVars]
    have hval : PolyRep.values κ 1 = 1 := funext fun σ => by
      rw [PolyRep.values_apply, map_one, Pi.one_apply]
    refine PolyRep.mem_represented_of_values_mem_der κ hgen hJ hA hdeg ?_
    rw [hval]
    exact der_mono (le_max_right _ _) h1
  · exact (hne ⟨π 1, fun c => (J.toSystem_sat hJ hA c (π 1)).mp (hsat 1 c)⟩).elim

end CosetCSP
