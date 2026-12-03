/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.CocycleExact
import CosetCSP.Proofs.Theorem24

/-!
# Descent to the `p`-parts

The common step of Proposition 3.2 and Lemma 3.3. Let an instance be in standard shifted form, with
the quotient groups split coordinatewise into a `p`-part and a `p'`-part, and let `N ≤ H̄` be a
subgroup that splits accordingly. An `N`-invariant linear functional on `V_cok` that vanishes on the
values of the cocycle at the `p`-elements of `N` vanishes on `c*`, if some consistent family with
an integer solution lies over `N`. The proof passes the integer solution to an instance over the
`p`-parts and applies Theorem 2.4(1) there.
-/

open scoped Pointwise

namespace CosetCSP

namespace Instance

variable (J : Instance)

/-! ## Sums against an integer solution -/

variable {J}

/-- On a consistent family the marginal condition holds for every tuple. -/
theorem marginal_sum {k : ℕ} {S : J.Family} {w : J.Weights} (hS : J.IsConsistentFamily k S)
    (hw : J.IsAffineSol k S w) {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k) {A : Type*}
    [AddCommGroup A] (f : J.Local W → A) :
    ∑ t : J.Local U, w U t • f (J.restrict h t) = ∑ u : J.Local W, w W u • f u := by
  classical
  have e : ∀ t : J.Local U, w U t • f (J.restrict h t) =
      ∑ u : J.Local W, (if J.restrict h t = u then w U t else 0) • f u := by
    intro t
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • f u) ?_
  rw [← marginal_all hS hw h hU u]

variable (J)

/-! ## Passing a family and its solution to other domains -/

/-- An instance on the same variables with other domains and constraints. -/
@[reducible] noncomputable def reDomain (K' : J.X → Type) [∀ x, Group (K' x)]
    [∀ x, Fintype (K' x)] (C' : Type) [Fintype C'] (scope' : C' → Finset J.X)
    (rel' : ∀ c, Set (∀ x : scope' c, K' x)) : Instance where
  X := J.X
  fintypeX := J.fintypeX
  decEqX := J.decEqX
  K := K'
  fintypeK x := inferInstance
  decEqK _ := Classical.decEq _
  C := C'
  scope := scope'
  rel := rel'

variable {J} {K' : J.X → Type} [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]

/-- The coordinatewise image of a family. -/
def imageFamily (α : ∀ x, J.K x → K' x) (S : J.Family) :
    ∀ U : Finset J.X, Set (∀ x : U, K' x) :=
  fun U => (fun (t : J.Local U) (x : U) => α x.1 (t x)) '' S U

/-- The image of a system of integer weights. -/
noncomputable def imageWeights (α : ∀ x, J.K x → K' x) (w : J.Weights) :
    ∀ U : Finset J.X, (∀ x : U, K' x) → ℤ := fun U a => by
  classical
  exact ∑ t : J.Local U, if (fun x : U => α x.1 (t x)) = a then w U t else 0

theorem sum_imageWeights (α : ∀ x, J.K x → K' x) (w : J.Weights) (U : Finset J.X)
    [Fintype (∀ x : U, K' x)] {A : Type*} [AddCommGroup A] (f : (∀ x : U, K' x) → A) :
    ∑ a : ∀ x : U, K' x, imageWeights α w U a • f a =
      ∑ t : J.Local U, w U t • f (fun x : U => α x.1 (t x)) := by
  classical
  have e : ∀ a : ∀ x : U, K' x, imageWeights α w U a • f a =
      ∑ t : J.Local U, if (fun x : U => α x.1 (t x)) = a
        then w U t • f (fun x : U => α x.1 (t x)) else 0 := by
    intro a
    unfold imageWeights
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [h]
    · exact zero_smul ℤ (f a)
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

variable {C' : Type} [Fintype C'] {scope' : C' → Finset J.X}
  {rel' : ∀ c, Set (∀ x : scope' c, K' x)}

theorem isConsistentFamily_image {k : ℕ} {S : J.Family} (hS : J.IsConsistentFamily k S)
    (α : ∀ x, J.K x → K' x)
    (hα : ∀ c, ∀ t ∈ S (scope' c), (fun x : scope' c => α x.1 (t x)) ∈ rel' c) :
    (J.reDomain K' C' scope' rel').IsConsistentFamily k (imageFamily (J := J) α S) where
  subset_localSol U hU := by
    rintro _ ⟨t, ht, rfl⟩ c h
    exact hα c _ (hS.restrict_mem U (scope' c) h hU t ht)
  restrict_mem U W h hU := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hS.restrict_mem U W h hU t ht, rfl⟩
  exists_extension U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hS.exists_extension U W h hU s hs
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

theorem isAffineSol_image {k : ℕ} {S : J.Family} {w : J.Weights}
    (hS : J.IsConsistentFamily k S) (hw : J.IsAffineSol k S w) (α : ∀ x, J.K x → K' x) :
    (J.reDomain K' C' scope' rel').IsAffineSol k (imageFamily (J := J) α S)
      (imageWeights (J := J) α w) where
  support U hU a ha := by
    classical
    unfold imageWeights
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · exact hw.support U hU t fun ht => ha ⟨t, ht, h⟩
    · rfl
  sum_one U hU := by
    classical
    have h := sum_imageWeights (J := J) (K' := K') α w U (fun _ => (1 : ℤ))
    simp only [smul_eq_mul, mul_one] at h
    convert h.trans (hw.sum_one U hU)
  marginal U W h hU s _ := by
    classical
    have h1 := sum_imageWeights (J := J) (K' := K') α w U
      (fun a => if (fun x : W => a ⟨x.1, h x.2⟩) = s then (1 : ℤ) else 0)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    have h2 := marginal_sum hS hw h hU
      (fun u => if (fun x : W => α x.1 (u x)) = s then (1 : ℤ) else 0)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h2
    have h3 : imageWeights (J := J) α w W s =
        ∑ u : J.Local W, if (fun x : W => α x.1 (u x)) = s then w W u else 0 := by
      unfold imageWeights
      exact Finset.sum_congr rfl fun u _ => by congr
    refine Eq.trans ?_ h3.symm
    have h4 : (∑ t : J.Local U,
          if (fun x : W => (fun y : U => α y.1 (t y)) ⟨x.1, h x.2⟩) = s then w U t else 0) =
        ∑ u : J.Local W, if (fun x : W => α x.1 (u x)) = s then w W u else 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h2
      exact if_congr Iff.rfl rfl rfl
    refine Eq.trans ?_ (h1.trans h4)
    refine Finset.sum_congr (by ext; simp) fun a _ => ?_
    exact if_congr Iff.rfl rfl rfl

end Instance

/-! ## Coordinatewise splitting into `p`-part and `p'`-part -/

/-- Hall alignment: Sylow `p`-subgroups `Q x` and `p'`-subgroups `R x` with `L x = Q x R x`,
chosen so that the subgroup `H` of the product splits coordinatewise. -/
theorem exists_split (p : ℕ) [Fact p.Prime] {X : Type} [Finite X] (L : X → Type)
    [∀ x, Group (L x)] [∀ x, Finite (L x)] [∀ x, Group.IsSolvable (L x)]
    (H : Subgroup (∀ x, L x)) :
    ∃ Q R : ∀ x, Subgroup (L x), (∀ x, IsPGroup p (Q x)) ∧ (∀ x, (Nat.card (R x)).Coprime p) ∧
      (∀ x (u : L x), ∃ a ∈ Q x, ∃ b ∈ R x, u = a * b) ∧
      ∀ h ∈ H, ∃ a ∈ H, ∃ b ∈ H, h = a * b ∧ (∀ x, a x ∈ Q x) ∧ ∀ x, b x ∈ R x := by
  -- first choices, and a conjugate of `H` that splits along them
  have hQ0 : ∀ x, ∃ Q0 : Subgroup (L x), IsSylowIn p Q0 ⊤ := by
    intro x
    obtain ⟨P⟩ : Nonempty (Sylow p (L x)) := inferInstance
    refine ⟨P, le_top, P.isPGroup', (P : Subgroup (L x)).index, ?_, ?_⟩
    · rw [Subgroup.card_top, mul_comm, Subgroup.card_mul_index]
    · exact (Nat.coprime_comm.mp ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index))
  choose Q0 hQ0 using hQ0
  have hR0 : ∀ x, ∃ R0 : Subgroup (L x), IsHallPrimeIn p R0 ⊤ := by
    intro x
    obtain ⟨R0, h⟩ := exists_isHallPrime p (L x)
    obtain ⟨n, hn⟩ := h.index_pow
    refine ⟨R0, le_top, ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h.not_dvd).symm, n, ?_⟩
    rw [Subgroup.card_top, ← hn, mul_comm, Subgroup.card_mul_index]
  choose R0 hR0 using hR0
  obtain ⟨g, P, R', hprod, hP, hR, hPs, hRh, _⟩ := lem_3_1_proved p L Q0 R0 hQ0 hR0 H
  let Q : ∀ x, Subgroup (L x) := fun x => (Q0 x).comap (MulAut.conj (g x)).toMonoidHom
  let R : ∀ x, Subgroup (L x) := fun x => (R0 x).comap (MulAut.conj (g x)).toMonoidHom
  have hQcard : ∀ x, Nat.card (Q x) = Nat.card (Q0 x) := fun x =>
    Nat.card_congr ((MulAut.conj (g x)).toEquiv.subtypeEquiv fun _ => Iff.rfl)
  have hRcard : ∀ x, Nat.card (R x) = Nat.card (R0 x) := fun x =>
    Nat.card_congr ((MulAut.conj (g x)).toEquiv.subtypeEquiv fun _ => Iff.rfl)
  have hQp : ∀ x, IsPGroup p (Q x) := by
    intro x
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hQ0 x).2.1
    exact IsPGroup.of_card ((hQcard x).trans hn)
  have hRco : ∀ x, (Nat.card (R x)).Coprime p := fun x => by
    rw [hRcard x]
    exact (hR0 x).2.1
  refine ⟨Q, R, hQp, hRco, fun x u => ?_, fun h hh => ?_⟩
  · -- `L x` is the product of its two parts
    have hdisj : Disjoint (Q x) (R x) := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hQp x)
      exact Subgroup.disjoint_of_coprime_natCard
        (by rw [hn]; exact Nat.Coprime.pow_left n (hRco x).symm)
    have hcard : Nat.card (Q x) * Nat.card (R x) = Nat.card (L x) := by
      obtain ⟨_, _, m, hm, hmc⟩ := hQ0 x
      obtain ⟨_, hco, n, hn⟩ := hR0 x
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hQ0 x).2.1
      rw [Subgroup.card_top] at hm hn
      rw [hQcard x, hRcard x]
      have hp : p.Prime := Fact.out
      have h1 : Nat.card (R0 x) ∣ m := by
        refine Nat.Coprime.dvd_of_dvd_mul_right (n := Nat.card (Q0 x)) ?_ ?_
        · rw [ha]
          exact Nat.Coprime.pow_right a hco
        · rw [← hm, hn]
          exact dvd_mul_left _ _
      have h2 : m ∣ Nat.card (R0 x) := by
        refine Nat.Coprime.dvd_of_dvd_mul_left (m := p ^ n) (Nat.Coprime.pow_right n hmc) ?_
        rw [← hn, hm]
        exact dvd_mul_right _ _
      rw [Nat.dvd_antisymm h1 h2, mul_comm, ← hm]
    have hcompl : Subgroup.IsComplement' (Q x) (R x) :=
      Subgroup.isComplement'_of_card_mul_and_disjoint hcard hdisj
    obtain ⟨⟨a, b⟩, hab⟩ := hcompl.surjective u
    exact ⟨a, a.2, b, b.2, hab.symm⟩
  · have h1 : MulAut.conj g h ∈ H.map (MulAut.conj g).toMonoidHom := ⟨h, hh, rfl⟩
    rw [← SetLike.mem_coe, ← hprod] at h1
    obtain ⟨a, ha, b, hb, e⟩ := h1
    have hback : ∀ c ∈ H.map (MulAut.conj g).toMonoidHom, (MulAut.conj g).symm c ∈ H := by
      rintro _ ⟨c, hc, rfl⟩
      change (MulAut.conj g).symm (MulAut.conj g c) ∈ H
      rwa [MulEquiv.symm_apply_apply]
    refine ⟨(MulAut.conj g).symm a, hback a (hPs.1 ha), (MulAut.conj g).symm b,
      hback b (hRh.1 hb), ?_, fun x => ?_, fun x => ?_⟩
    · rw [← map_mul]
      have e' : a * b = MulAut.conj g h := e
      rw [e', MulEquiv.symm_apply_apply]
    · change MulAut.conj (g x) (((MulAut.conj g).symm a) x) ∈ Q0 x
      have e2 : MulAut.conj (g x) (((MulAut.conj g).symm a) x) = a x := by
        have h := congrFun ((MulAut.conj g).apply_symm_apply a) x
        exact h
      rw [e2]
      exact hP ha x (Set.mem_univ x)
    · change MulAut.conj (g x) (((MulAut.conj g).symm b) x) ∈ R0 x
      have e2 : MulAut.conj (g x) (((MulAut.conj g).symm b) x) = b x := by
        have h := congrFun ((MulAut.conj g).apply_symm_apply b) x
        exact h
      rw [e2]
      exact hR hb x (Set.mem_univ x)

namespace ShiftedForm

variable {p : ℕ} [Fact p.Prime] (D : ShiftedForm p)

omit [Fact p.Prime] in
/-- The product formula for powers in left normal form. -/
theorem ι_mul_pow (x : D.J.X) (a : D.A x) (s : D.J.K x) (n : ℕ) :
    (D.ι x (Multiplicative.ofAdd a) * s) ^ n =
      D.ι x (Multiplicative.ofAdd (∑ j ∈ Finset.range n, (D.π x s) ^ j • a)) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := D.ι_smul x (s ^ n) a
    rw [map_pow] at h
    rw [pow_succ, ih, Finset.sum_range_succ, ofAdd_add, map_mul, h, pow_succ]
    group

/-- Over a `p'`-subgroup of a quotient group the quotient map has a homomorphic section. -/
theorem exists_hom_section (x : D.J.X) (R : Subgroup (D.Q x)) (hR : (Nat.card R).Coprime p) :
    ∃ s : R →* D.J.K x, ∀ b : R, D.π x (s b) = b := by
  have : Finite (D.Q x) := Finite.of_surjective (D.π x) (D.π_surjective x)
  set G : Subgroup (D.J.K x) := R.comap (D.π x) with hG
  set f : G →* R := (D.π x).subgroupComap R with hf
  have hfs : Function.Surjective f :=
    MonoidHom.subgroupComap_surjective_of_surjective _ _ (D.π_surjective x)
  have hker : IsPGroup p f.ker := by
    rintro ⟨g, hg⟩
    refine ⟨1, Subtype.ext (Subtype.ext ?_)⟩
    have h1 : D.π x (g : D.J.K x) = 1 := congrArg (fun z : R => (z : D.Q x)) hg
    have h2 : (g : D.J.K x) ∈ (D.ι x).range := by
      rw [D.range_ι]
      exact h1
    obtain ⟨a, ha⟩ := h2
    change (g : D.J.K x) ^ p ^ 1 = 1
    rw [pow_one, ← ha, ← map_pow]
    have h3 : a ^ p = 1 := by
      have h4 : p • a.toAdd = 0 := ZModModule.char_nsmul_eq_zero p a.toAdd
      exact congrArg Multiplicative.ofAdd h4
    rw [h3, map_one]
  have hco : (Nat.card f.ker).Coprime f.ker.index := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hker
    have hidx : f.ker.index = Nat.card R := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfs, Subgroup.card_top]
    rw [hn, hidx]
    exact Nat.Coprime.pow_left n hR.symm
  obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime hco
  have hbij : Function.Bijective (f.comp C.subtype) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_one _).mpr fun c hc => ?_
      have h1 : (c : G) ∈ f.ker ⊓ C := ⟨hc, c.2⟩
      rw [hC.disjoint.eq_bot, Subgroup.mem_bot] at h1
      exact Subtype.ext h1
    · rw [← hC.symm.index_eq_card, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfs,
        Subgroup.card_top]
  set e := MulEquiv.ofBijective (f.comp C.subtype) hbij with he
  refine ⟨G.subtype.comp (C.subtype.comp e.symm.toMonoidHom), fun b => ?_⟩
  exact congrArg (fun z : R => (z : D.Q x)) (e.apply_symm_apply b)

end ShiftedForm

/-! ## The descent -/

/-- The width `k` serves the expectation clause of Theorem 2.4(1) for the satisfiable coset
instances of arity `r` over the class `𝒦`: a finite sum of functions of at most `r` variables each
that vanishes on all solutions has expectation `0` modulo `p` under every `ℤ`-affine `k`-solution
on every `k`-consistent family. -/
def ExpectationWidth (p : ℕ) (𝒦 : GroupClass) (r k : ℕ) : Prop :=
  ∀ J : Instance, J.IsCoset → J.Over 𝒦 → J.Arity r → J.Sol.Nonempty →
    ∀ (E : Type) [Fintype E] (T : E → Finset J.X) (f : ∀ e, J.Local (T e) → ZMod p),
      (∀ e, (T e).card ≤ r) → (∀ y ∈ J.Sol, ∑ e, f e (J.proj (T e) y) = 0) →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        ∑ e, ∑ t : J.Local (T e), (w (T e) t : ZMod p) * f e t = 0

/-- Over groups of order `p ^ e` with `e ≤ L` there is such a width. -/
theorem exists_expectationWidth (p : ℕ) [Fact p.Prime] (L r : ℕ) :
    ∃ k : ℕ, r ≤ k ∧ ExpectationWidth p
      (fun (K : Type) [Group K] => ∃ e ≤ L, Nat.card K = p ^ e) r k := by
  obtain ⟨k, hk, h⟩ := exists_width_pGroup p L r
  refine ⟨k, hk, fun J hJ hO hA _ E _ T f hT hf S w hS hw => ?_⟩
  set F : E → J.Assignment → ZMod p := fun d σ => f d (J.proj (T d) σ) with hFdef
  have hdep : ∀ d, DependsOn (F d) (T d : Set J.X) := fun d σ τ e =>
    congrArg (f d) (funext fun x => e x.1 x.2)
  have hF : ∑ d, F d ∈ Loc p J.K r :=
    Submodule.sum_mem _ fun d _ => mem_loc_of_dependsOn (T d) (hT d) (hdep d)
  have h0 := (h J hJ hA hO S w hS hw).2 _ hF
    (fun y hy => by rw [Finset.sum_apply]; exact hf y hy)
  rw [map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Instance.mean_eq_meanOn hS hw ((hT d).trans hk) (hdep d), J.meanOn_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hFdef, J.proj_extend]

/-- Descent to the `p`-parts, from a width for the expectation clause over a class that contains
the groups `Qp x`. -/
theorem descent_of_width (p : ℕ) [Fact p.Prime] (r k₀ : ℕ) (𝒬 : GroupClass)
    (hwidth : ExpectationWidth p 𝒬 r k₀) (k : ℕ) (hrk : r ≤ k) (hk : k₀ ≤ k) :
    ∀ (D : ShiftedForm p), D.J.Arity r →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
      (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
    ∀ Qp Rr : ∀ x, Subgroup (D.Q x), (∀ x, IsPGroup p (Qp x)) → (∀ x, 𝒬 (Qp x)) →
      (∀ x, (Nat.card (Rr x)).Coprime p) →
      (∀ x (u : D.Q x), ∃ a ∈ Qp x, ∃ b ∈ Rr x, u = a * b) →
    ∀ N : Subgroup (∀ x, D.Q x), N ≤ D.Hbar →
      (∀ n ∈ N, ∃ a ∈ N, ∃ b ∈ N, n = a * b ∧ (∀ x, a x ∈ Qp x) ∧ ∀ x, b x ∈ Rr x) →
    ∀ lam : V →ₗ[ZMod p] ZMod p,
      (∀ h : D.Hbar, (h : ∀ x, D.Q x) ∈ N → ∀ v, lam (h • v) = lam v) →
      (∀ h : D.Hbar, (h : ∀ x, D.Q x) ∈ N → (∀ x, (h : ∀ x, D.Q x) x ∈ Qp x) →
        lam (Φ h) = 0) →
    ∀ (I : Type) [Finite I] (T : I → Finset D.J.X), (∀ i, (T i).card ≤ r) →
      (∀ q : ∀ x, D.Q x, (∀ x, q x ∈ Qp x) →
        (∀ i, ∃ n ∈ N, (∀ x, n x ∈ Qp x) ∧ ∀ x ∈ T i, q x = n x) → q ∈ N) →
    ∀ (S : D.J.Family) (w : D.J.Weights), D.J.IsConsistentFamily k S → D.J.IsAffineSol k S w →
      (∀ i, ∀ t ∈ S (T i), ∃ n ∈ N, ∀ x : T i, D.π x.1 (t x) = n x.1) →
      (∀ c, ∀ t ∈ S (D.J.scope c), ∃ n ∈ N, ∀ x : D.J.scope c, D.π x.1 (t x) = n x.1) →
      lam (D.cstar M) = 0 := by
  intro D hr V _ _ _ M Φ hΦ Qp Rr hQp h𝒬 hRr hfacQ N hN hfacN lam hinv hΦ0
    I _ T hT hclosed S w hS hw hlocT hlocC
  classical
  have hp : p.Prime := Fact.out
  have : Fintype I := Fintype.ofFinite I
  have hfinQ : ∀ x, Finite (D.Q x) := fun x => Finite.of_surjective (D.π x) (D.π_surjective x)
  have : ∀ x, Fintype (D.Q x) := fun x => Fintype.ofFinite _
  -- the two factors of an element of a quotient group
  choose fa hfa fb hfb hfab using hfacQ
  have hdisj : ∀ x (u : D.Q x), u ∈ Qp x → u ∈ Rr x → u = 1 := by
    intro x u h1 h2
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp (hQp x)
    have hd : Disjoint (Qp x) (Rr x) := Subgroup.disjoint_of_coprime_natCard
      (by rw [he]; exact Nat.Coprime.pow_left e (hRr x).symm)
    exact Subgroup.disjoint_def.mp hd h1 h2
  have huniq : ∀ x (a b : D.Q x), a ∈ Qp x → b ∈ Rr x → fa x (a * b) = a ∧ fb x (a * b) = b := by
    intro x a b ha hb
    have e := hfab x (a * b)
    have h1 : a⁻¹ * fa x (a * b) = b * (fb x (a * b))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]
    have h2 : a⁻¹ * fa x (a * b) = 1 := hdisj x _ (mul_mem (inv_mem ha) (hfa x _))
      (h1 ▸ mul_mem hb (inv_mem (hfb x _)))
    have h3 : fa x (a * b) = a := (inv_mul_eq_one.mp h2).symm
    refine ⟨h3, ?_⟩
    rw [h3] at e
    exact (mul_left_cancel e).symm
  -- sections
  choose σp hσp using fun x => D.π_surjective x
  choose σR hσR using fun x => D.exists_hom_section x (Rr x) (hRr x)
  let σ : ∀ x, D.Q x → D.J.K x := fun x q => σp x (fa x q) * σR x ⟨fb x q, hfb x q⟩
  have hσ : ∀ x q, D.π x (σ x q) = q := by
    intro x q
    change D.π x (σp x (fa x q) * σR x ⟨fb x q, hfb x q⟩) = q
    rw [map_mul, hσp, hσR]
    exact (hfab x q).symm
  -- the coordinate in `Z x`
  have hcoord : ∀ x (y s : D.J.K x), D.π x y = D.π x s →
      ∃ a : D.A x, D.ι x (Multiplicative.ofAdd a) * s = y := by
    intro x y s h
    have hk : y * s⁻¹ ∈ (D.π x).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rw [← D.range_ι] at hk
    obtain ⟨a, ha⟩ := hk
    refine ⟨a.toAdd, ?_⟩
    rw [ofAdd_toAdd, ha, inv_mul_cancel_right]
  choose ζ hζ using fun x (y : D.J.K x) => hcoord x y (σ x (D.π x y)) (hσ x _).symm
  -- the functional on the constraints
  let lamC : ∀ c, D.Vloc c →ₗ[ZMod p] ZMod p := fun c =>
    lam ∘ₗ M.q ∘ₗ LinearMap.single (ZMod p) (fun c => D.Vloc c) c
  have hsum : ∀ d : ∀ c, D.Vloc c, lam (M.q d) = ∑ c, lamC c (d c) := by
    intro d
    conv_lhs => rw [← Finset.univ_sum_single d]
    rw [map_sum, map_sum]
    rfl
  have hKCZ : ∀ c (a : D.Vloc c), D.incl c a ∈ D.Hc c → lamC c a = 0 := by
    intro c a ha
    have h0 : M.q (Pi.single c a) = 0 := by
      rw [M.q_eq_zero_iff]
      refine ⟨0, fun c' => ?_⟩
      have e : (Pi.single c a : ∀ c, D.Vloc c) c' - (fun x : D.J.scope c' => (0 : ∀ x, D.A x) x.1)
          = (Pi.single c a : ∀ c, D.Vloc c) c' := sub_zero _
      rw [e]
      change D.incl c' ((Pi.single c a : ∀ c, D.Vloc c) c') ∈ D.Hc c'
      by_cases h : c' = c
      · subst h
        rw [Pi.single_eq_same]
        exact ha
      · rw [Pi.single_eq_of_ne h, D.incl_zero]
        exact one_mem _
    change lam (M.q (Pi.single c a)) = 0
    rw [h0, map_zero]
  have hNinv : ∀ c (n : ∀ x, D.Q x), n ∈ N → ∀ a : D.Vloc c,
      lamC c (fun x => n x.1 • a x) = lamC c a := by
    intro c n hn a
    have e : (Pi.single c (fun x : D.J.scope c => n x.1 • a x) : ∀ c, D.Vloc c) =
        D.act n (Pi.single c a) := by
      funext c'
      by_cases h : c' = c
      · subst h
        funext x
        change _ = n x.1 • (Pi.single c' a : ∀ c, D.Vloc c) c' x
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · funext x
        change _ = n x.1 • (Pi.single c a : ∀ c, D.Vloc c) c' x
        rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.zero_apply, smul_zero]
    change lam (M.q (Pi.single c (fun x : D.J.scope c => n x.1 • a x))) =
      lam (M.q (Pi.single c a))
    rw [e, M.q_act ⟨n, hN hn⟩]
    exact hinv ⟨n, hN hn⟩ hn _
  -- the instance over the `p`-parts
  let rel' : ∀ i : I, Set (∀ x : T i, Qp x.1) := fun i =>
    {s | ∃ n ∈ N, (∀ x, n x ∈ Qp x) ∧ ∀ x : T i, (s x : D.Q x.1) = n x.1}
  set Jp := D.J.reDomain (fun x => Qp x) I T rel' with hJp
  have hJpc : Jp.IsCoset := by
    intro i
    refine ⟨{ carrier := rel' i
              one_mem' := ⟨1, one_mem _, fun x => one_mem _, fun _ => rfl⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, 1, ?_⟩
    · rintro a b ⟨n, hn, hnQ, ha⟩ ⟨m, hm, hmQ, hb⟩
      exact ⟨n * m, mul_mem hn hm, fun x => mul_mem (hnQ x) (hmQ x), fun x =>
        congrArg₂ (· * ·) (ha x) (hb x)⟩
    · rintro a ⟨n, hn, hnQ, ha⟩
      exact ⟨n⁻¹, inv_mem hn, fun x => inv_mem (hnQ x), fun x => congrArg (·⁻¹) (ha x)⟩
    · exact (one_smul (Jp.Local (Jp.scope i)) _).symm
  let α : ∀ x, D.J.K x → Qp x := fun x y => ⟨fa x (D.π x y), hfa x _⟩
  have hα : ∀ i, ∀ t ∈ S (T i), (fun x : T i => α x.1 (t x)) ∈ rel' i := by
    intro i t ht
    obtain ⟨n, hn, h⟩ := hlocT i t ht
    obtain ⟨a, ha, b, _, e, haQ, hbR⟩ := hfacN n hn
    refine ⟨a, ha, haQ, fun x => ?_⟩
    change fa x.1 (D.π x.1 (t x)) = a x.1
    rw [h x, e]
    exact (huniq x.1 _ _ (haQ x.1) (hbR x.1)).1
  have hSp : Jp.IsConsistentFamily k (Instance.imageFamily (J := D.J) α S) :=
    Instance.isConsistentFamily_image hS α hα
  have hwp : Jp.IsAffineSol k (Instance.imageFamily (J := D.J) α S) (Instance.imageWeights (J := D.J) α w) :=
    Instance.isAffineSol_image hS hw α
  -- the function on the assignments of the `p`-parts
  have hd : ∀ c (s : ∀ x : D.J.scope c, Qp x.1), ∃ d : D.Vloc c,
      (∃ a : D.Vloc c, D.incl c a * (fun x : D.J.scope c => σp x.1 (s x)) ∈ D.Hc c) →
        D.incl c d * (fun x : D.J.scope c => σp x.1 (s x)) ∈ D.Hc c := by
    intro c s
    by_cases h : ∃ a : D.Vloc c, D.incl c a * (fun x : D.J.scope c => σp x.1 (s x)) ∈ D.Hc c
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose dC hdC using hd
  -- elements of `N` in the `p`-parts have lifts
  have hdN : ∀ c (n : ∀ x, D.Q x), n ∈ N → ∀ s : ∀ x : D.J.scope c, Qp x.1,
      (∀ x : D.J.scope c, (s x : D.Q x.1) = n x.1) →
      D.incl c (dC c s) * (fun x : D.J.scope c => σp x.1 (s x)) ∈ D.Hc c := by
    intro c n hn s hs
    refine hdC c s ?_
    obtain ⟨t, ht, htq⟩ := D.exists_lift_Hc ⟨n, hN hn⟩ c
    choose a ha using fun x : D.J.scope c => hcoord x.1 (t x) (σp x.1 (s x))
      (by rw [hσp, htq x, hs x])
    refine ⟨a, ?_⟩
    have e : D.incl c a * (fun x : D.J.scope c => σp x.1 (s x)) = t := funext ha
    rwa [e]
  let F : D.J.C → Jp.Assignment → ZMod p := fun c q => lamC c (dC c fun x => q x.1)
  have hFzero : ∀ q ∈ Jp.Sol, (∑ c, F c) q = 0 := by
    intro q hq
    set q' : ∀ x, D.Q x := fun x => (show Qp x from q x).1 with hq'
    have hq'Q : ∀ x, q' x ∈ Qp x := fun x => (show Qp x from q x).2
    have hq'N : q' ∈ N := by
      refine hclosed q' hq'Q fun i => ?_
      obtain ⟨n, hn, hnQ, h⟩ := hq i
      exact ⟨n, hn, hnQ, fun x hx => h ⟨x, hx⟩⟩
    have hΦq := hΦ ⟨q', hN hq'N⟩ (fun x => σp x (q' x)) (fun c => dC c fun x => q x.1)
      (fun x => hσp x _) (fun c => hdN c q' hq'N (fun x => q x.1) fun _ => rfl)
    have h0 := hΦ0 ⟨q', hN hq'N⟩ hq'N hq'Q
    rw [hΦq, hsum] at h0
    rw [Finset.sum_apply]
    exact h0
  have hS0 : Jp.IsConsistentFamily k₀ (Instance.imageFamily (J := D.J) α S) :=
    Instance.isConsistentFamily_mono hk hSp
  have hw0 : Jp.IsAffineSol k₀ (Instance.imageFamily (J := D.J) α S) (Instance.imageWeights (J := D.J) α w) :=
    Instance.isAffineSol_mono hk hwp
  -- the expectation over the `p`-parts vanishes
  have hJpne : Jp.Sol.Nonempty :=
    ⟨fun _ => 1, fun i => ⟨1, one_mem N, fun _ => one_mem _, fun _ => rfl⟩⟩
  have hmean : ∑ c, ∑ t : D.J.Local (D.J.scope c),
      w (D.J.scope c) t • lamC c (dC c fun x => α x.1 (t x)) = 0 := by
    have h0 := hwidth Jp hJpc h𝒬 hT hJpne D.J.C (fun c => D.J.scope c)
      (fun c s => lamC c (dC c s)) (fun c => hr c)
      (fun q hq => (Finset.sum_apply q Finset.univ F).symm.trans (hFzero q hq)) _ _ hS0 hw0
    rw [← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Instance.sum_imageWeights α w (D.J.scope c) (fun s => lamC c (dC c s))]
    exact Finset.sum_congr (by ext; simp) fun s _ => zsmul_eq_mul _ _
  -- the coordinates of a tuple of the family
  have hπι : ∀ x (a : D.A x), D.π x (D.ι x (Multiplicative.ofAdd a)) = 1 := by
    intro x a
    have h : D.ι x (Multiplicative.ofAdd a) ∈ (D.π x).ker := by
      rw [← D.range_ι]
      exact ⟨_, rfl⟩
    exact h
  have hιinj : ∀ x (a b : D.A x), D.ι x (Multiplicative.ofAdd a) =
      D.ι x (Multiplicative.ofAdd b) → a = b := fun x a b h =>
    Multiplicative.ofAdd.injective (D.ι_injective x h)
  have hkey : ∀ c, ∀ t ∈ S (D.J.scope c),
      lamC c (fun x => ζ x.1 (t x)) =
        lamC c (D.zstar c) + lamC c (dC c fun x => α x.1 (t x)) := by
    intro c t ht
    obtain ⟨n, hn, hnt⟩ := hlocC c t ht
    obtain ⟨a, haN, b, hbN, e, haQ, hbR⟩ := hfacN n hn
    set zs : D.J.Local (D.J.scope c) := D.incl c (D.zstar c) with hzs
    have hrel : zs⁻¹ * t ∈ D.Hc c := by
      have h1 := hS.subset_localSol (D.J.scope c) ((hr c).trans hrk) ht c
        (Finset.Subset.refl _)
      rw [D.rel_eq c, Set.mem_smul_set_iff_inv_smul_mem] at h1
      exact h1
    -- a lift of the `p'`-part of order prime to `p`
    obtain ⟨h', hh', hh'q⟩ := D.exists_lift_Hc ⟨b, hN hbN⟩ c
    set m : ℕ := ∏ x ∈ D.J.scope c, Nat.card (Rr x) with hm
    have hmco : Nat.Coprime p m := (Nat.Coprime.prod_left fun x _ => hRr x).symm
    have hbm : ∀ x : D.J.scope c, b x.1 ^ m = 1 := by
      intro x
      have h1 : orderOf (b x.1) ∣ Nat.card (Rr x.1) := by
        have h := orderOf_dvd_natCard (⟨b x.1, hbR x.1⟩ : Rr x.1)
        rwa [Subgroup.orderOf_mk] at h
      exact orderOf_dvd_iff_pow_eq_one.mp
        (h1.trans (Finset.dvd_prod_of_mem (fun x => Nat.card (Rr x)) x.2))
    obtain ⟨ex, he0, he1⟩ := Nat.chineseRemainder hmco 0 1
    set κ : D.J.Local (D.J.scope c) := h' ^ ex with hκ
    have hκH : κ ∈ D.Hc c := pow_mem hh' _
    have hκπ : ∀ x : D.J.scope c, D.π x.1 (κ x) = b x.1 := by
      intro x
      have h1 : D.π x.1 (h' x ^ ex) = b x.1 ^ ex := by
        rw [map_pow, hh'q x]
      change D.π x.1 (h' x ^ ex) = b x.1
      rw [h1]
      conv_rhs => rw [← pow_one (b x.1)]
      rw [pow_eq_pow_iff_modEq]
      exact he1.of_dvd (orderOf_dvd_of_pow_eq_one (hbm x))
    have hκm : ∀ x : D.J.scope c, κ x ^ m = 1 := by
      intro x
      change (h' x ^ ex) ^ m = 1
      have h1 : D.π x.1 (h' x ^ m) = 1 := by
        rw [map_pow, hh'q x]
        exact hbm x
      have h2 : h' x ^ m ∈ (D.ι x.1).range := by
        rw [D.range_ι]
        exact h1
      obtain ⟨z, hz⟩ := h2
      have h3 : (h' x ^ m) ^ p = 1 := by
        rw [← hz, ← map_pow]
        have h4 : z ^ p = 1 := by
          have h5 : p • z.toAdd = 0 := ZModModule.char_nsmul_eq_zero p z.toAdd
          exact congrArg Multiplicative.ofAdd h5
        rw [h4, map_one]
      rw [← pow_mul, mul_comm, pow_mul]
      obtain ⟨q, hq⟩ := Nat.modEq_zero_iff_dvd.mp he0
      rw [hq, pow_mul, h3, one_pow]
    set pt : D.J.Local (D.J.scope c) := zs⁻¹ * t * κ⁻¹ with hpt
    have hptH : pt ∈ D.Hc c := mul_mem hrel (inv_mem hκH)
    have hptπ : ∀ x : D.J.scope c, D.π x.1 (pt x) = a x.1 := by
      intro x
      change D.π x.1 ((D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)))⁻¹ * t x * (κ x)⁻¹) = a x.1
      rw [map_mul, map_mul, map_inv, map_inv, hπι, inv_one, one_mul, hnt x, hκπ x, e,
        Pi.mul_apply, mul_inv_cancel_right]
    choose zp hzp using fun x : D.J.scope c => hcoord x.1 (pt x) (σp x.1 (a x.1))
      (by rw [hσp, hptπ x])
    choose zk hzk using fun x : D.J.scope c => hcoord x.1 (κ x) (σR x.1 ⟨b x.1, hbR x.1⟩)
      (by rw [hσR, hκπ x])
    have hzsum : (fun x : D.J.scope c => ζ x.1 (t x)) =
        D.zstar c + zp + fun x : D.J.scope c => a x.1 • zk x := by
      funext x
      have hσt : σ x.1 (D.π x.1 (t x)) = σp x.1 (a x.1) * σR x.1 ⟨b x.1, hbR x.1⟩ := by
        have h1 : D.π x.1 (t x) = a x.1 * b x.1 := by
          rw [hnt x, e, Pi.mul_apply]
        have h2 := huniq x.1 _ _ (haQ x.1) (hbR x.1)
        have h3 : (⟨fb x.1 (a x.1 * b x.1), hfb x.1 _⟩ : Rr x.1) = ⟨b x.1, hbR x.1⟩ :=
          Subtype.ext h2.2
        change σp x.1 (fa x.1 (D.π x.1 (t x))) *
          σR x.1 ⟨fb x.1 (D.π x.1 (t x)), hfb x.1 _⟩ = _
        simp only [h1]
        rw [h2.1, h3]
      refine hιinj x.1 _ _ (mul_right_cancel (b := σ x.1 (D.π x.1 (t x))) ?_)
      rw [hζ x.1 (t x)]
      have hsmul := D.ι_smul x.1 (σp x.1 (a x.1)) (zk x)
      rw [hσp] at hsmul
      have ht' : t x = D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) * (pt x * κ x) := by
        have h1 : pt x * κ x =
            (D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)))⁻¹ * t x := by
          change (D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)))⁻¹ * t x * (κ x)⁻¹ * κ x = _
          rw [inv_mul_cancel_right]
        rw [h1, mul_inv_cancel_left]
      rw [hσt]
      change t x = D.ι x.1 (Multiplicative.ofAdd (D.zstar c x + zp x + a x.1 • zk x)) *
        (σp x.1 (a x.1) * σR x.1 ⟨b x.1, hbR x.1⟩)
      conv_lhs => rw [ht', ← hzp x, ← hzk x]
      rw [ofAdd_add, ofAdd_add, map_mul, map_mul, hsmul]
      group
    have hzpd : lamC c zp = lamC c (dC c fun x => α x.1 (t x)) := by
      have hval : ∀ x : D.J.scope c, ((α x.1 (t x) : Qp x.1) : D.Q x.1) = a x.1 := by
        intro x
        change fa x.1 (D.π x.1 (t x)) = a x.1
        rw [hnt x, e, Pi.mul_apply]
        exact (huniq x.1 _ _ (haQ x.1) (hbR x.1)).1
      have h1 := hdN c a haN (fun x => α x.1 (t x)) hval
      have e1 : (fun x : D.J.scope c => σp x.1 ((α x.1 (t x) : Qp x.1) : D.Q x.1)) =
          fun x : D.J.scope c => σp x.1 (a x.1) := funext fun x => by rw [hval x]
      rw [e1] at h1
      have h2 : D.incl c zp * (fun x : D.J.scope c => σp x.1 (a x.1)) = pt := funext hzp
      have h3 : D.incl c (zp - dC c fun x => α x.1 (t x)) ∈ D.Hc c := by
        have h4 := mul_mem (h2 ▸ hptH) (inv_mem h1)
        rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← D.incl_neg, ← D.incl_add,
          ← sub_eq_add_neg] at h4
      have h5 := hKCZ c _ h3
      rwa [map_sub, sub_eq_zero] at h5
    have hzk0 : lamC c zk = 0 := by
      have h1 : ∑ j ∈ Finset.range m, (fun x : D.J.scope c => (b x.1) ^ j • zk x) = 0 := by
        funext x
        rw [Finset.sum_apply]
        refine hιinj x.1 _ _ ?_
        have h2 := D.ι_mul_pow x.1 (zk x) (σR x.1 ⟨b x.1, hbR x.1⟩) m
        rw [hzk x, hκm x, hσR] at h2
        have h3 : σR x.1 ⟨b x.1, hbR x.1⟩ ^ m = 1 := by
          have h4 : (⟨b x.1, hbR x.1⟩ : Rr x.1) ^ m = 1 := Subtype.ext (hbm x)
          rw [← map_pow, h4, map_one]
        rw [h3, mul_one] at h2
        rw [Pi.zero_apply, ofAdd_zero, map_one]
        exact h2.symm
      have h2 := congrArg (lamC c) h1
      rw [map_sum, map_zero] at h2
      have h3 : ∀ j ∈ Finset.range m,
          lamC c (fun x : D.J.scope c => (b x.1) ^ j • zk x) = lamC c zk := fun j _ =>
        hNinv c (b ^ j) (pow_mem hbN j) zk
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have h4 : (m : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact (hp.coprime_iff_not_dvd.mp hmco)
      exact (mul_eq_zero.mp h2).resolve_left h4
    rw [hzsum, map_add, map_add, hzpd, hNinv c a haN, hzk0, add_zero]
  -- the same sum vanishes by the marginals of `w`
  let E : ∀ x, D.A x := fun y => ∑ u : D.J.Local {y},
    w {y} u • ζ y (u ⟨y, Finset.mem_singleton_self y⟩)
  have hmarg : ∀ c, ∑ t : D.J.Local (D.J.scope c),
      w (D.J.scope c) t • lamC c (fun x => ζ x.1 (t x)) = lamC c (fun x => E x.1) := by
    intro c
    let lamx : ∀ x : D.J.scope c, D.A x.1 →+ ZMod p := fun x =>
      (lamC c).toAddMonoidHom.comp (AddMonoidHom.single (fun x : D.J.scope c => D.A x.1) x)
    have hsplit : ∀ z : D.Vloc c, lamC c z = ∑ x, lamx x (z x) := by
      intro z
      conv_lhs => rw [← Finset.univ_sum_single z]
      rw [map_sum]
      rfl
    simp only [hsplit, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsub : ({x.1} : Finset D.J.X) ⊆ D.J.scope c := by simp
    have h := Instance.marginal_sum hS hw hsub ((hr c).trans hrk)
      (fun u : D.J.Local {x.1} => lamx x (ζ x.1 (u ⟨x.1, Finset.mem_singleton_self x.1⟩)))
    refine h.trans ?_
    change _ = lamx x (E x.1)
    simp only [E, map_sum, map_zsmul]
  have hzero : ∑ c, lamC c (fun x : D.J.scope c => E x.1) = 0 := by
    have h1 : M.q (D.stack E) = 0 := by
      rw [M.q_eq_zero_iff]
      refine ⟨E, fun c => ?_⟩
      have e : D.stack E c - (fun x : D.J.scope c => E x.1) = 0 := sub_self _
      rw [e]
      change D.incl c 0 ∈ D.Hc c
      rw [D.incl_zero]
      exact one_mem _
    have h2 := hsum (D.stack E)
    rw [h1, map_zero] at h2
    exact h2.symm
  have htotal : ∑ c, lamC c (D.zstar c) = 0 := by
    have h1 : ∀ c, lamC c (fun x : D.J.scope c => E x.1) = lamC c (D.zstar c) +
        ∑ t : D.J.Local (D.J.scope c),
          w (D.J.scope c) t • lamC c (dC c fun x => α x.1 (t x)) := by
      intro c
      have hck : (D.J.scope c).card ≤ k := (hr c).trans hrk
      rw [← hmarg c]
      have h2 : ∀ t : D.J.Local (D.J.scope c),
          w (D.J.scope c) t • lamC c (fun x => ζ x.1 (t x)) =
            w (D.J.scope c) t • lamC c (D.zstar c) +
              w (D.J.scope c) t • lamC c (dC c fun x => α x.1 (t x)) := by
        intro t
        by_cases ht : t ∈ S (D.J.scope c)
        · rw [hkey c t ht, smul_add]
        · rw [hw.support _ hck t ht, zero_smul, zero_smul, zero_smul, add_zero]
      rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_add_distrib, ← Finset.sum_smul,
        hw.sum_one _ hck, one_smul]
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_add_distrib, hmean, add_zero] at hzero
    exact hzero
  change lam (M.q fun c => - D.zstar c) = 0
  rw [hsum]
  simp only [map_neg, Finset.sum_neg_distrib, htotal, neg_zero]

/-- Descent to the `p`-parts, with the width taken over all groups of order `p ^ e`, `e ≤ L`. -/
theorem descent (p : ℕ) [Fact p.Prime] (L r : ℕ) :
    ∃ k₀ : ℕ, r ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    ∀ (D : ShiftedForm p), D.J.Arity r →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
      (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
    ∀ Qp Rr : ∀ x, Subgroup (D.Q x), (∀ x, ∃ e ≤ L, Nat.card (Qp x) = p ^ e) →
      (∀ x, (Nat.card (Rr x)).Coprime p) →
      (∀ x (u : D.Q x), ∃ a ∈ Qp x, ∃ b ∈ Rr x, u = a * b) →
    ∀ N : Subgroup (∀ x, D.Q x), N ≤ D.Hbar →
      (∀ n ∈ N, ∃ a ∈ N, ∃ b ∈ N, n = a * b ∧ (∀ x, a x ∈ Qp x) ∧ ∀ x, b x ∈ Rr x) →
    ∀ lam : V →ₗ[ZMod p] ZMod p,
      (∀ h : D.Hbar, (h : ∀ x, D.Q x) ∈ N → ∀ v, lam (h • v) = lam v) →
      (∀ h : D.Hbar, (h : ∀ x, D.Q x) ∈ N → (∀ x, (h : ∀ x, D.Q x) x ∈ Qp x) →
        lam (Φ h) = 0) →
    ∀ (I : Type) [Finite I] (T : I → Finset D.J.X), (∀ i, (T i).card ≤ r) →
      (∀ q : ∀ x, D.Q x, (∀ x, q x ∈ Qp x) →
        (∀ i, ∃ n ∈ N, (∀ x, n x ∈ Qp x) ∧ ∀ x ∈ T i, q x = n x) → q ∈ N) →
    ∀ (S : D.J.Family) (w : D.J.Weights), D.J.IsConsistentFamily k S → D.J.IsAffineSol k S w →
      (∀ i, ∀ t ∈ S (T i), ∃ n ∈ N, ∀ x : T i, D.π x.1 (t x) = n x.1) →
      (∀ c, ∀ t ∈ S (D.J.scope c), ∃ n ∈ N, ∀ x : D.J.scope c, D.π x.1 (t x) = n x.1) →
      lam (D.cstar M) = 0 := by
  obtain ⟨k₀, hk₀, hwidth⟩ := exists_expectationWidth p L r
  refine ⟨k₀, hk₀, fun k hk D hr V _ _ _ M Φ hΦ Qp Rr hQp hRr hfacQ => ?_⟩
  refine descent_of_width p r k₀ _ hwidth k (hk₀.trans hk) hk D hr V M Φ hΦ Qp Rr
    (fun x => ?_) hQp hRr hfacQ
  obtain ⟨e, _, he⟩ := hQp x
  exact IsPGroup.of_card he

end CosetCSP
