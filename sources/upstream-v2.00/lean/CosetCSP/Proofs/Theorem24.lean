/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.AffineFunctional
import CosetCSP.Proofs.Fixpoint

/-!
# Theorem 2.4: `p`-groups and nilpotent groups

The two function forms of Theorem 2.4(1) follow from the width bound over `p`-groups. For
Theorem 2.4(2), the `q`-parts of a coset instance over nilpotent groups are coset instances over
`q`-groups, an integer solution passes to each of them, and solutions of the parts combine to a
solution of the instance.
-/

open scoped Pointwise

namespace CosetCSP

/-! ## Theorem 2.4(1) -/

section PGroups

variable (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
  [∀ i, Finite (G i)]

theorem exists_card_bound (hG : ∀ i, IsPGroup p (G i)) :
    ∃ L : ℕ, ∀ i, ∃ e ≤ L, Nat.card (G i) = p ^ e := by
  have h : ∀ i, ∃ e : ℕ, Nat.card (G i) = p ^ e := fun i => IsPGroup.iff_card.mp (hG i)
  choose e he using h
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup e, fun i => ⟨e i, Finset.le_sup (Finset.mem_univ i), he i⟩⟩

omit [Fact p.Prime] [Finite ι] [∀ i, Finite (G i)] in
theorem card_of_over {L : ℕ} (hL : ∀ i, ∃ e ≤ L, Nat.card (G i) = p ^ e) {J : Instance}
    (hO : J.Over (familyClass G)) : ∀ x, ∃ e ≤ L, Nat.card (J.K x) = p ^ e := by
  intro x
  obtain ⟨i, ⟨f⟩⟩ := hO x
  obtain ⟨e, he, hcard⟩ := hL i
  exact ⟨e, he, (Nat.card_congr f.toEquiv).trans hcard⟩

end PGroups

theorem thm_2_4_1_refutation_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (_hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty := by
  obtain ⟨L, hL⟩ := exists_card_bound p G hG
  obtain ⟨k, hk, h⟩ := exists_width_pGroup p L r
  exact ⟨k, hk, fun J hJ hO hA S w hS hw =>
    (h J hJ hA (card_of_over p G hL hO) S w hS hw).1⟩

theorem thm_2_4_1_expectation_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (_hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (D : Type) [Fintype D] (T : D → Finset J.X) (f : ∀ d, J.Local (T d) → ZMod p),
        (∀ d, (T d).card ≤ r) →
        (∀ y ∈ J.Sol, ∑ d, f d (J.proj (T d) y) = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
          ∑ d, ∑ t : J.Local (T d), (w (T d) t : ZMod p) * f d t = 0 := by
  obtain ⟨L, hL⟩ := exists_card_bound p G hG
  obtain ⟨k, hk, h⟩ := exists_width_pGroup p L r
  refine ⟨k, hk, fun J hJ hO hA _ D _ T f hT hf S w hS hw => ?_⟩
  set F : D → J.Assignment → ZMod p := fun d σ => f d (J.proj (T d) σ) with hFdef
  have hdep : ∀ d, DependsOn (F d) (T d : Set J.X) := fun d σ τ e =>
    congrArg (f d) (funext fun x => e x.1 x.2)
  have hF : ∑ d, F d ∈ Loc p J.K r :=
    Submodule.sum_mem _ fun d _ => mem_loc_of_dependsOn (T d) (hT d) (hdep d)
  have h0 := (h J hJ hA (card_of_over p G hL hO) S w hS hw).2 _ hF
    (fun y hy => by rw [Finset.sum_apply]; exact hf y hy)
  rw [map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Instance.mean_eq_meanOn hS hw ((hT d).trans hk) (hdep d), J.meanOn_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hFdef, J.proj_extend]

/-! ## The image of an instance under endomorphisms of its domain groups -/

namespace Instance

variable (J : Instance) (φ : ∀ x, J.K x →* J.K x)

/-- The instance whose domain groups are the images of the endomorphisms `φ x`, and whose
relations are the images of the relations. -/
@[reducible] noncomputable def endoImage : Instance where
  X := J.X
  fintypeX := J.fintypeX
  decEqX := J.decEqX
  K x := (φ x).range
  groupK _ := inferInstance
  fintypeK _ := Fintype.ofFinite _
  decEqK _ := Classical.decEq _
  C := J.C
  fintypeC := J.fintypeC
  scope := J.scope
  rel c := (fun (t : J.Local (J.scope c)) (v : J.scope c) => (φ v.1).rangeRestrict (t v)) ''
    J.rel c

/-- The map of tuples induced by the endomorphisms. -/
noncomputable def endoDown (U : Finset J.X) : J.Local U →* (J.endoImage φ).Local U :=
  MonoidHom.mk' (fun t v => (φ v.1).rangeRestrict (t v))
    fun a b => funext fun v => map_mul (φ v.1).rangeRestrict (a v) (b v)

theorem endoImage_isCoset (hJ : J.IsCoset) : (J.endoImage φ).IsCoset := by
  intro c
  obtain ⟨H, g, h⟩ := hJ c
  refine ⟨H.map (J.endoDown φ (J.scope c)), J.endoDown φ (J.scope c) g, ?_⟩
  change J.endoDown φ (J.scope c) '' J.rel c = _
  rw [h, Set.image_smul_distrib, Subgroup.coe_map]

theorem endoImage_arity {r : ℕ} (hr : J.Arity r) : (J.endoImage φ).Arity r := hr

/-- The image of a family of sets of tuples. -/
def endoFamily (S : J.Family) : (J.endoImage φ).Family :=
  fun U => J.endoDown φ U '' S U

/-- The image of a system of integer weights: the weight of an image tuple is the total weight of
its preimages. -/
noncomputable def endoWeights (w : J.Weights) : (J.endoImage φ).Weights :=
  fun U s => by
    classical
    exact ∑ t : J.Local U, if J.endoDown φ U t = s then w U t else 0

variable {J}

theorem isConsistentFamily_endoFamily {k : ℕ} {S : J.Family} (hS : J.IsConsistentFamily k S) :
    (J.endoImage φ).IsConsistentFamily k (J.endoFamily φ S) where
  subset_localSol U hU := by
    rintro _ ⟨t, ht, rfl⟩ c h
    exact ⟨_, hS.subset_localSol U hU ht c h, rfl⟩
  restrict_mem U W h hU := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hS.restrict_mem U W h hU t ht, rfl⟩
  exists_extension U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hS.exists_extension U W h hU s hs
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- Summing over the image tuples with a condition is summing over the tuples with the condition on
their images. -/
theorem sum_endoWeights (w : J.Weights) (U : Finset J.X) (P : (J.endoImage φ).Local U → Prop)
    [DecidablePred P] :
    (∑ a : (J.endoImage φ).Local U, if P a then J.endoWeights φ w U a else 0) =
      ∑ t : J.Local U, if P (J.endoDown φ U t) then w U t else 0 := by
  classical
  have e : ∀ a : (J.endoImage φ).Local U, (if P a then J.endoWeights φ w U a else 0) =
      ∑ t : J.Local U, if J.endoDown φ U t = a then
        (if P (J.endoDown φ U t) then w U t else 0) else 0 := by
    intro a
    unfold endoWeights
    split_ifs with ha
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : J.endoDown φ U t = a
      · rw [if_pos h, if_pos h, if_pos (h ▸ ha)]
      · rw [if_neg h, if_neg h]
    · refine (Finset.sum_eq_zero fun t _ => ?_).symm
      by_cases h : J.endoDown φ U t = a
      · rw [if_pos h, if_neg (h ▸ ha)]
      · rw [if_neg h]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem isAffineSol_endoWeights {k : ℕ} {S : J.Family} {w : J.Weights}
    (hS : J.IsConsistentFamily k S) (hw : J.IsAffineSol k S w) :
    (J.endoImage φ).IsAffineSol k (J.endoFamily φ S) (J.endoWeights φ w) where
  support U hU a ha := by
    classical
    unfold endoWeights
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · exact hw.support U hU t fun ht => ha ⟨t, ht, h⟩
    · rfl
  sum_one U hU := by
    classical
    have h := J.sum_endoWeights φ w U (fun _ => True)
    simp only [if_true] at h
    convert h.trans (hw.sum_one U hU)
  marginal U W h hU s _ := by
    classical
    have h1 := J.sum_endoWeights φ w U (fun a => (J.endoImage φ).restrict h a = s)
    suffices (∑ t : J.Local U, if (J.endoImage φ).restrict h (J.endoDown φ U t) = s
        then w U t else 0) = ∑ u : J.Local W, if J.endoDown φ W u = s then w W u else 0 by
      unfold endoWeights at h1 ⊢
      convert h1.trans this
    have e : ∀ u : J.Local W, (if J.endoDown φ W u = s then w W u else 0) =
        ∑ t : J.Local U, if J.restrict h t = u then
          (if J.endoDown φ W (J.restrict h t) = s then w U t else 0) else 0 := by
      intro u
      rw [← marginal_all hS hw h hU u]
      split_ifs with hu
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : J.restrict h t = u
        · rw [if_pos ht, if_pos ht, if_pos (ht ▸ hu)]
        · rw [if_neg ht, if_neg ht]
      · refine (Finset.sum_eq_zero fun t _ => ?_).symm
        by_cases ht : J.restrict h t = u
        · rw [if_pos ht, if_neg (ht ▸ hu)]
        · rw [if_neg ht]
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rfl

theorem isConsistentFamily_mono {k k' : ℕ} (h : k' ≤ k) {S : J.Family}
    (hS : J.IsConsistentFamily k S) : J.IsConsistentFamily k' S where
  subset_localSol U hU := hS.subset_localSol U (hU.trans h)
  restrict_mem U W hs hU := hS.restrict_mem U W hs (hU.trans h)
  exists_extension U W hs hU := hS.exists_extension U W hs (hU.trans h)

theorem isAffineSol_mono {k k' : ℕ} (h : k' ≤ k) {S : J.Family} {w : J.Weights}
    (hw : J.IsAffineSol k S w) : J.IsAffineSol k' S w where
  support U hU := hw.support U (hU.trans h)
  sum_one U hU := hw.sum_one U (hU.trans h)
  marginal U W hs hU := hw.marginal U W hs (hU.trans h)

end Instance

/-! ## Primary parts through power maps -/

/-- Exponents that pick the primary parts: `e q` is `1` modulo the `q`-part of `N` and `0` modulo
the rest of `N`, and the exponents of all primes add up to `1` modulo `N`. -/
theorem exists_primary_exponents (N : ℕ) (hN : N ≠ 0) :
    ∃ e : ℕ → ℕ, (∀ q ∈ N.primeFactors, e q ≡ 1 [MOD ordProj[q] N] ∧ ordCompl[q] N ∣ e q) ∧
      ∑ q ∈ N.primeFactors, e q ≡ 1 [MOD N] := by
  have h : ∀ q : ℕ, ∃ x : ℕ, q ∈ N.primeFactors →
      x ≡ 1 [MOD ordProj[q] N] ∧ ordCompl[q] N ∣ x := by
    intro q
    by_cases hq : q ∈ N.primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hco : Nat.Coprime (ordProj[q] N) (ordCompl[q] N) :=
        Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hqp hN)
      obtain ⟨x, h1, h2⟩ := Nat.chineseRemainder hco 1 0
      exact ⟨x, fun _ => ⟨h1, Nat.modEq_zero_iff_dvd.mp h2⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose e he using h
  refine ⟨e, he, ?_⟩
  have key : ∀ q0 ∈ N.primeFactors, ∑ q ∈ N.primeFactors, e q ≡ 1 [MOD ordProj[q0] N] := by
    intro q0 hq0
    have h0 : ∀ q ∈ N.primeFactors, q ≠ q0 → e q ≡ 0 [MOD ordProj[q0] N] := by
      intro q hq hne
      have hco : Nat.Coprime (ordProj[q0] N) (ordProj[q] N) :=
        Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hq0)
          (Nat.prime_of_mem_primeFactors hq) hne.symm
      have hdvd : ordProj[q0] N ∣ ordCompl[q] N := by
        refine hco.dvd_of_dvd_mul_left ?_
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact Nat.ordProj_dvd N q0
      exact Nat.modEq_zero_iff_dvd.mpr (hdvd.trans (he q hq).2)
    rw [← Finset.add_sum_erase _ _ hq0]
    have h1 : ∑ q ∈ N.primeFactors.erase q0, e q ≡ 0 [MOD ordProj[q0] N] := by
      refine Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq => ?_)
      exact Nat.modEq_zero_iff_dvd.mp
        (h0 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
    simpa using (he q0 hq0).1.add h1
  have hprod : ∏ q ∈ N.primeFactors, q ^ N.factorization q = N := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod, Nat.support_factorization]
  rw [Nat.modEq_iff_dvd]
  have hcast : (N : ℤ) = ∏ q ∈ N.primeFactors, ((q ^ N.factorization q : ℕ) : ℤ) := by
    rw [← Nat.cast_prod, hprod]
  rw [hcast]
  refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) fun q hq => ?_
  · exact (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb) hab).isCoprime
  · exact Nat.modEq_iff_dvd.mp (key q hq)

section Primary

variable {K : Type*} [Group K] [Finite K] {N q e : ℕ}

/-- In a finite nilpotent group the power map with exponent `e` as above is a homomorphism. -/
theorem mul_pow_of_primary [Group.IsNilpotent K] (hN : N ≠ 0) (hK : Nat.card K ∣ N)
    (hq : q.Prime) (h1 : e ≡ 1 [MOD ordProj[q] N]) (h2 : ordCompl[q] N ∣ e) (a b : K) :
    (a * b) ^ e = a ^ e * b ^ e := by
  obtain ⟨f⟩ := ((Group.isNilpotent_of_finite_tfae (G := K)).out 1 5).mp ‹_›
  obtain ⟨x, rfl⟩ := f.surjective a
  obtain ⟨y, rfl⟩ := f.surjective b
  simp only [← map_mul, ← map_pow]
  refine congrArg f (funext fun s => funext fun P => ?_)
  have : Fact (s : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors s.2⟩
  have hz : ∀ z : (P : Subgroup K), z ^ e = if (s : ℕ) = q then z else 1 := by
    intro z
    obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp P.isPGroup' z
    have hdvd : (s : ℕ) ^ j ∣ N := by
      rw [← hj, ← Subgroup.orderOf_coe z]
      exact (orderOf_dvd_natCard (z : K)).trans hK
    split_ifs with hs
    · have hle : (s : ℕ) ^ j ∣ ordProj[q] N := by
        rw [hs] at hdvd ⊢
        exact pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization hN).mp hdvd)
      conv_rhs => rw [← pow_one z]
      rw [pow_eq_pow_iff_modEq, hj]
      exact h1.of_dvd hle
    · have hco : Nat.Coprime ((s : ℕ) ^ j) (ordProj[q] N) :=
        Nat.coprime_pow_primes _ _ this.out hq hs
      have hdvd' : (s : ℕ) ^ j ∣ ordCompl[q] N := by
        refine hco.dvd_of_dvd_mul_left ?_
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact hdvd
      rw [← orderOf_dvd_iff_pow_eq_one, hj]
      exact hdvd'.trans h2
  simp only [Pi.mul_apply, Pi.pow_apply, hz]
  split_ifs
  · rfl
  · rw [one_mul]

/-- The `e`-th power of an element has order dividing the `q`-part of `N`. -/
theorem pow_pow_ordProj (hK : Nat.card K ∣ N) (h2 : ordCompl[q] N ∣ e) (a : K) :
    (a ^ e) ^ ordProj[q] N = 1 := by
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
  refine ((orderOf_dvd_natCard a).trans hK).trans ?_
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N q]
  rw [mul_comm e]
  exact mul_dvd_mul_left _ h2

/-- The power map is idempotent. -/
theorem pow_pow_self (hK : Nat.card K ∣ N) (h1 : e ≡ 1 [MOD ordProj[q] N])
    (h2 : ordCompl[q] N ∣ e) (a : K) : (a ^ e) ^ e = a ^ e := by
  conv_rhs => rw [← pow_one (a ^ e)]
  rw [pow_eq_pow_iff_modEq]
  exact h1.of_dvd (orderOf_dvd_of_pow_eq_one (pow_pow_ordProj hK h2 a))

/-- The power maps of different primes compose to the trivial map. -/
theorem pow_pow_other {q' e' : ℕ} (hK : Nat.card K ∣ N) (hq : q.Prime) (hq' : q'.Prime)
    (hne : q ≠ q') (h2 : ordCompl[q] N ∣ e) (h2' : ordCompl[q'] N ∣ e') (a : K) :
    (a ^ e') ^ e = 1 := by
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
  refine ((orderOf_dvd_natCard a).trans hK).trans ?_
  have hco : Nat.Coprime (ordProj[q] N) (ordProj[q'] N) :=
    Nat.coprime_pow_primes _ _ hq hq' hne
  have hdvd : ordProj[q] N ∣ ordCompl[q'] N := by
    refine hco.dvd_of_dvd_mul_left ?_
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact Nat.ordProj_dvd N q
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N q]
  exact mul_dvd_mul (hdvd.trans h2') h2

end Primary

/-! ## Theorem 2.4(2) -/

/-- Coset instances over nilpotent groups of order dividing `N`: an integer solution of some
constant width forces a solution. -/
theorem exists_width_nilpotent (N r : ℕ) (hN : N ≠ 0) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Arity r →
      (∀ x, Group.IsNilpotent (J.K x)) → (∀ x, Nat.card (J.K x) ∣ N) →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty := by
  have hwidth : ∀ q : N.primeFactors, ∃ k : ℕ, ∀ J : Instance, J.IsCoset → J.Arity r →
      (∀ x, ∃ m ≤ N, Nat.card (J.K x) = (q : ℕ) ^ m) →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty := by
    intro q
    have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    obtain ⟨k, _, h⟩ := exists_width_pGroup (q : ℕ) N r
    exact ⟨k, fun J hJ hr hc S w hS hw => (h J hJ hr hc S w hS hw).1⟩
  choose kq hkq using hwidth
  refine ⟨max r (N.primeFactors.attach.sup kq), le_max_left _ _,
    fun J hJ hr hnil hcard S w hS hw => ?_⟩
  obtain ⟨e, he, hsum⟩ := exists_primary_exponents N hN
  have hqp : ∀ q : N.primeFactors, (q : ℕ).Prime := fun q => Nat.prime_of_mem_primeFactors q.2
  let φ : ∀ q : N.primeFactors, ∀ x, J.K x →* J.K x := fun q x =>
    haveI := hnil x
    MonoidHom.mk' (fun a => a ^ e q)
      (mul_pow_of_primary hN (hcard x) (hqp q) (he q q.2).1 (he q q.2).2)
  have hy : ∀ q, (J.endoImage (φ q)).Sol.Nonempty := by
    intro q
    have hk : kq q ≤ max r (N.primeFactors.attach.sup kq) :=
      (Finset.le_sup (Finset.mem_attach _ q)).trans (le_max_right _ _)
    refine hkq q (J.endoImage (φ q)) (J.endoImage_isCoset _ hJ) (J.endoImage_arity _ hr)
      (fun x => ?_) (J.endoFamily (φ q) S) (J.endoWeights (φ q) w)
      (Instance.isConsistentFamily_mono hk (Instance.isConsistentFamily_endoFamily _ hS))
      (Instance.isAffineSol_mono hk (Instance.isAffineSol_endoWeights _ hS hw))
    have : Fact (q : ℕ).Prime := ⟨hqp q⟩
    have hp : IsPGroup (q : ℕ) (φ q x).range := by
      rintro ⟨_, a, rfl⟩
      refine ⟨N.factorization q, Subtype.ext ?_⟩
      exact pow_pow_ordProj (hcard x) (he q q.2).2 a
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hp
    refine ⟨m, ?_, hm⟩
    have h1 : (q : ℕ) ^ m ≤ N := by
      rw [← hm]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
        ((Subgroup.card_subgroup_dvd_card _).trans (hcard x))
    exact ((Nat.lt_pow_self (hqp q).one_lt).le).trans h1
  choose y hy using hy
  -- one assignment with the prescribed primary parts
  have hglue : ∀ x, ∃ a : J.K x, ∀ q : N.primeFactors, a ^ e q = (y q x).1 := by
    intro x
    have hz : ∀ q : N.primeFactors, ∃ b : J.K x, b ^ e q = (y q x).1 := fun q => (y q x).2
    have hind : ∀ s : Finset N.primeFactors, ∃ a : J.K x,
        (∀ q ∈ s, a ^ e q = (y q x).1) ∧ ∀ q ∉ s, a ^ e q = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by simp, fun q _ => one_pow _⟩
      | insert q0 s hq0 ih =>
        obtain ⟨a, ha1, ha2⟩ := ih
        obtain ⟨b, hb⟩ := hz q0
        have hmul : ∀ q : N.primeFactors,
            (a * (y q0 x).1) ^ e q = a ^ e q * ((y q0 x).1) ^ e q := fun q =>
          map_mul (φ q x) a (y q0 x).1
        have hsame : ((y q0 x).1) ^ e q0 = (y q0 x).1 := by
          rw [← hb]
          exact pow_pow_self (hcard x) (he q0 q0.2).1 (he q0 q0.2).2 b
        have hother : ∀ q : N.primeFactors, q ≠ q0 → ((y q0 x).1) ^ e q = 1 := by
          intro q hne
          rw [← hb]
          exact pow_pow_other (hcard x) (hqp q) (hqp q0) (fun h => hne (Subtype.ext h))
            (he q q.2).2 (he q0 q0.2).2 b
        refine ⟨a * (y q0 x).1, fun q hq => ?_, fun q hq => ?_⟩
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · rw [hmul, ha2 _ hq0, one_mul, hsame]
          · have hne : q ≠ q0 := fun h => hq0 (h ▸ hq)
            rw [hmul, ha1 q hq, hother q hne, mul_one]
        · rw [Finset.mem_insert, not_or] at hq
          rw [hmul, ha2 q hq.2, hother q hq.1, one_mul]
    obtain ⟨a, ha, _⟩ := hind Finset.univ
    exact ⟨a, fun q => ha q (Finset.mem_univ q)⟩
  choose a ha using hglue
  refine ⟨a, fun c => ?_⟩
  obtain ⟨H, g, hrel⟩ := hJ c
  rw [hrel, Set.mem_smul_set_iff_inv_smul_mem]
  change g⁻¹ * J.proj (J.scope c) a ∈ H
  set z := g⁻¹ * J.proj (J.scope c) a with hz
  have hpart : ∀ q : N.primeFactors, z ^ e q ∈ H := by
    intro q
    obtain ⟨u, hu, hue⟩ := hy q c
    have hmem : g⁻¹ * u ∈ H := by
      rw [hrel, Set.mem_smul_set_iff_inv_smul_mem] at hu
      exact hu
    have heq : z ^ e q = (g⁻¹ * u) ^ e q := by
      funext v
      have huv : (u v) ^ e q = (y q v.1).1 := congrArg Subtype.val (congrFun hue v)
      have h1 : ∀ b : J.K v.1, ((g v)⁻¹ * b) ^ e q = ((g v) ^ e q)⁻¹ * b ^ e q := by
        intro b
        have h := map_mul (φ q v.1) (g v)⁻¹ b
        rw [map_inv] at h
        exact h
      change ((g v)⁻¹ * a v.1) ^ e q = ((g v)⁻¹ * u v) ^ e q
      rw [h1, h1, ha, huv]
    rw [heq]
    exact pow_mem hmem _
  have hsumz : ∀ s : Finset N.primeFactors, z ^ (∑ q ∈ s, e q) ∈ H := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, pow_add]
      exact mul_mem (hpart q) ih
  have hz1 : z ^ (∑ q ∈ N.primeFactors.attach, e q) = z := by
    funext v
    rw [Pi.pow_apply, Finset.sum_attach N.primeFactors e]
    conv_rhs => rw [← pow_one (z v)]
    rw [pow_eq_pow_iff_modEq]
    exact hsum.of_dvd ((orderOf_dvd_natCard (z v)).trans (hcard v.1))
  rw [← hz1]
  exact hsumz _

theorem thm_2_4_2_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Group.IsNilpotent (G i)] (r : ℕ) (_hr : 1 ≤ r) :
    ∃ k : ℕ, AffineSolves (familyClass G) r k ∧ CohSolves (familyClass G) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  have hN : ∏ i, Nat.card (G i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.card_pos.ne'
  obtain ⟨k, hk, h⟩ := exists_width_nilpotent _ r hN
  have main : ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty := by
    intro J hJ hO hr S w hS hw
    refine h J hJ hr (fun x => ?_) (fun x => ?_) S w hS hw
    · obtain ⟨i, ⟨f⟩⟩ := hO x
      exact Group.nilpotent_of_mulEquiv f.symm
    · obtain ⟨i, ⟨f⟩⟩ := hO x
      rw [Nat.card_congr f.toEquiv]
      exact Finset.dvd_prod_of_mem (fun i => Nat.card (G i)) (Finset.mem_univ i)
  refine ⟨k, ⟨hk, fun J hJ hO hr ⟨w, hw⟩ => ?_⟩, ⟨hk, fun J hJ hO hr hacc => ?_⟩⟩
  · exact main J hJ hO hr _ w (def_2_2_consFixpoint_isConsistent_proved J k) hw
  · obtain ⟨t, _, S, hS, ht⟩ := hacc
    obtain ⟨w, hw, _⟩ := hS.exists_pinned ∅ (by simp) t ht
    exact main J hJ hO hr S w hS.toIsConsistentFamily hw

end CosetCSP
