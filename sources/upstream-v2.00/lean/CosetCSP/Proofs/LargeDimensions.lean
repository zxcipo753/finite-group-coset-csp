/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.NilpotentSections
import CosetCSP.Proofs.SolvableOver

/-!
# Semilinear groups of dimension sixteen and orthogonal groups of dimension seventeen

In dimension `16` factor-commutativity modulo `O_p` can fail in odd characteristic, but only in a
group whose factors commute modulo its `2`-core, and only with two factors (Theorem 5.2(2)). In an
orthogonal space of dimension `17` the same holds: a failure lives on an invariant non-degenerate
subspace of dimension `16`.

* `fc_of_five`: a perfect group with at least five factors and a faithful representation of
  dimension `16` satisfies factor-commutativity modulo `O_p`.
* `reduce_seventeen`: a perfect orthogonal group of dimension `17` either has only `p`-groups as
  commutators of pairs, or acts faithfully in dimension `16`.
* `solves_over_of_residual`: the induction over sections, for groups which are solvable over a
  quotient of such a group.
-/

open scoped commutatorElement

namespace CosetCSP

namespace LargeAux

open FactorAux PermBoundAux LinearFCAux OrthoAux

/-! ## Many factors give a large quotient -/

theorem six_le_card {G : Type} [Group G] [Finite G] (E : Subgroup G)
    (hE : ¬ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) : 6 ≤ Nat.card E := by
  by_contra hlt
  refine hE fun a ha b hb => ?_
  have comm : ∀ x y : E, x * y = y * x := by
    have cyc : IsCyclic E → ∀ x y : E, x * y = y * x := fun _ x y => by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := E)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      exact Commute.zpow_zpow_self g m n
    have h0 : 0 < Nat.card E := Nat.card_pos
    have h5 : Nat.card E ≤ 5 := by omega
    interval_cases hc : Nat.card E
    · have : Subsingleton E := (Nat.card_eq_one_iff_unique.mp hc).1
      exact fun x y => Subsingleton.elim _ _
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact cyc (isCyclic_of_prime_card hc)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact cyc (isCyclic_of_prime_card hc)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := E)
        (by rw [hc]; norm_num)
      exact fun x y => this.is_comm.comm x y
    · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact cyc (isCyclic_of_prime_card hc)
  exact congrArg Subtype.val (comm ⟨a, ha⟩ ⟨b, hb⟩)

theorem six_pow_le_card (X : Type) [Group X] [Finite X] :
    6 ^ Nat.card (Factors X) ≤ Nat.card (X ⧸ solvRadical X) := by
  obtain ⟨hna, ⟨e⟩⟩ := text_socle_decomposition_proved (X ⧸ solvRadical X)
    (PhaseAAux.solvRadical_quotient_eq_bot X)
  have : Fintype (socleFactors (X ⧸ solvRadical X)) := Fintype.ofFinite _
  calc 6 ^ Nat.card (Factors X)
      = ∏ _E : socleFactors (X ⧸ solvRadical X), 6 := by
        rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    _ ≤ ∏ E : socleFactors (X ⧸ solvRadical X), Nat.card (E : Subgroup (X ⧸ solvRadical X)) :=
        Finset.prod_le_prod fun E _ => six_le_card _ (hna E.1 E.2)
    _ = Nat.card (∀ E : socleFactors (X ⧸ solvRadical X), (E : Subgroup (X ⧸ solvRadical X))) :=
        Nat.card_pi.symm
    _ = Nat.card (socle (X ⧸ solvRadical X)) := Nat.card_congr e.symm.toEquiv
    _ ≤ Nat.card (X ⧸ solvRadical X) :=
        Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)

/-! ## Elements which are trivial on the factors of a filtration -/

/-- An endomorphism which is trivial on a subspace and on the quotient, and whose order is prime to
the characteristic, is trivial. -/
theorem end_eq_one (p : ℕ) [Fact p.Prime] {k M : Type} [Field k] [CharP k p] [AddCommGroup M]
    [Module k M] (T : Module.End k M) (S : Submodule k M) (a1 : ∀ v ∈ S, T v = v)
    (a2 : ∀ v, T v - v ∈ S) (n : ℕ) (hn : n.Coprime p) (hTn : T ^ n = 1) : T = 1 := by
  have hit : ∀ (m : ℕ) (v : M), (T ^ m) v = v + m • (T v - v) := by
    intro m v
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_nsmul, a1 _ (a2 v), succ_nsmul]
      abel
  have hp : T ^ p = 1 := by
    refine LinearMap.ext fun v => ?_
    rw [hit, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul, add_zero]
    rfl
  have h := pow_gcd_eq_one.mpr ⟨hTn, hp⟩
  rwa [hn.gcd_eq_one, pow_one] at h

/-- An element of order prime to `p` which is trivial on an invariant subspace and on the quotient
acts trivially. -/
theorem act_eq_one (p : ℕ) [Fact p.Prime] {k V G : Type} [Field k] [CharP k p] [AddCommGroup V]
    [Module k V] [Group G] (ρ : Representation k G V) (W : Submodule k V) (hW : Inv ρ W) (g : G)
    (hcop : (orderOf g).Coprime p) (t1 : subRep ρ W hW g = 1) (t2 : quotRep ρ W hW g = 1) :
    ρ g = 1 := by
  refine end_eq_one p (ρ g) W (fun v hv => ?_) (fun v => ?_) _ hcop
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  · exact congrArg Subtype.val (DFunLike.congr_fun t1 (⟨v, hv⟩ : W))
  · exact (Submodule.Quotient.eq W).mp (DFunLike.congr_fun t2 (Submodule.Quotient.mk v))

/-- The commutator of a pair is a `p`-group if its elements of order prime to `p` are trivial. -/
theorem isPGroup_of_coprime (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (R : Subgroup G) (h : ∀ g ∈ R, (orderOf g).Coprime p → g = 1) : IsPGroup p R := by
  have hp : p.Prime := Fact.out
  rintro ⟨g, hg⟩
  obtain ⟨a, q, hq, hoq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  refine ⟨a, Subtype.ext (h _ (pow_mem hg _) ?_)⟩
  change (orderOf (g ^ p ^ a)).Coprime p
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
  exact (hp.coprime_iff_not_dvd.mpr hq).symm

/-- If a representation has an invariant subspace such that it and the quotient have dimension at
most `15`, every commutator of a pair is a `p`-group. -/
theorem isPGroup_of_split (p : ℕ) [Fact p.Prime] {k V G : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group G] [Finite G]
    {J K : Subgroup G} (hP : Pair J K) (ρ : Representation k G V) (hρ : Function.Injective ρ)
    (W : Submodule k V) (hW : Inv ρ W) (h1 : Module.finrank k W ≤ 15)
    (h2 : Module.finrank k (V ⧸ W) ≤ 15) : IsPGroup p (⁅J, K⁆ : Subgroup G) := by
  have hp : p.Prime := Fact.out
  refine isPGroup_of_coprime p _ fun g hg hcop => hρ ?_
  rw [map_one]
  exact act_eq_one p ρ W hW g hcop
    (LinearFCAux.core_all _ p hp (Or.inl h1) k G J K hP W rfl (subRep ρ W hW) g hg hcop)
    (LinearFCAux.core_all _ p hp (Or.inl h2) k G J K hP (V ⧸ W) rfl (quotRep ρ W hW) g hg hcop)

theorem isPGroup_of_reducible (p : ℕ) [Fact p.Prime] {k V G : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group G] [Finite G]
    {J K : Subgroup G} (hP : Pair J K) (hd : Module.finrank k V ≤ 16)
    (ρ : Representation k G V) (hρ : Function.Injective ρ) (W : Submodule k V) (hW : Inv ρ W)
    (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : IsPGroup p (⁅J, K⁆ : Subgroup G) := by
  have hlt := Submodule.finrank_lt h1
  have h2 := Submodule.finrank_quotient_add_finrank W
  have : 0 < Module.finrank k W := Submodule.one_le_finrank_iff.mpr h0
  exact isPGroup_of_split p hP ρ hρ W hW (by omega) (by omega)

/-! ## At least five factors -/

/-- A pair of subgroups which a normal subgroup containing both normalizes. The perfect lifts of
distinct factors are such a pair. -/
def Normalized {X : Type} [Group X] (J K : Subgroup X) : Prop :=
  ∃ T : Subgroup X, T.Normal ∧ J ≤ T ∧ K ≤ T ∧ (∀ t ∈ T, ∀ j ∈ J, t * j * t⁻¹ ∈ J) ∧
    ∀ t ∈ T, ∀ c ∈ K, t * c * t⁻¹ ∈ K

/-- Factor-commutativity modulo `O_p` from the commutators of normalized pairs. -/
theorem fc_of_normalized (p : ℕ) [Fact p.Prime] (X : Type) [Group X] [Finite X]
    (h : ∀ J K : Subgroup X, Pair J K → Normalized J K → IsPGroup p (⁅J, K⁆ : Subgroup X)) :
    FactorCommutativity X (pCore p X) := by
  intro E hE E' hE' hne
  let i : Factors X := ⟨E, hE⟩
  let j : Factors X := ⟨E', hE'⟩
  change (⁅lift i, lift j⁆ : Subgroup X) ≤ pCore p X
  refine lifts_commutator_le_pCore p i j
    (h _ _ (pair_lifts X i j fun e => hne (congrArg Subtype.val e)) ?_)
  exact ⟨socleLift X, inferInstance, lift_le_socleLift i, lift_le_socleLift j,
    fun t ht x hx => conj_mem_lift (act_of_mem_socleLift ht i) hx,
    fun t ht x hx => conj_mem_lift (act_of_mem_socleLift ht j) hx⟩

/-- A perfect group with at least five factors and a faithful representation of dimension `16`
satisfies factor-commutativity modulo `O_p`. -/
theorem fc_of_five (p : ℕ) [Fact p.Prime] {k V X : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Group X] [Finite X] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k X V) (hρ : Function.Injective ρ) (hd : Module.finrank k V = 16)
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) (h5 : 5 ≤ Nat.card (Factors X)) :
    FactorCommutativity X (pCore p X) := by
  have hp : p.Prime := Fact.out
  by_cases hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
  · have hbot : FactorCommutativity X ⊥ := by
      by_contra hn
      obtain ⟨-, -, E, hEn, hc, -, -, -, -, -, ⟨q⟩⟩ :=
        UniqueAux.unique_general hp (d := 16) (by norm_num) hd ρ hρ hirr
          (by rw [commutator_def, hX]) hn
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hEs : Group.IsSolvable E := by
        have := (IsPGroup.of_card hc).isNilpotent
        infer_instance
      have hle : E ⊔ Subgroup.center X ≤ solvRadical X :=
        sup_le (le_solvRadical E hEn hEs) (le_solvRadical _ inferInstance inferInstance)
      let f : X ⧸ (E ⊔ Subgroup.center X) →* X ⧸ solvRadical X :=
        QuotientGroup.map _ _ (MonoidHom.id X) hle
      have hf : Function.Surjective f := QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp Function.surjective_id) _
      have h60 : Nat.card A5 = 60 := by
        rw [Nat.card_eq_fintype_card]
        rfl
      have hup : Nat.card (X ⧸ solvRadical X) ≤ 3600 := by
        refine (Nat.card_le_card_of_surjective f hf).trans ?_
        rw [Nat.card_congr q.toEquiv, Nat.card_prod, h60]
      have h7 := (Nat.pow_le_pow_right (by norm_num : 0 < 6) h5).trans
        ((six_pow_le_card X).trans hup)
      norm_num at h7
    exact fun E hE E' hE' hne => (hbot E hE E' hE' hne).trans bot_le
  · push Not at hirr
    obtain ⟨W, hW, h0, h1⟩ := hirr
    exact fc_of_normalized p X fun J K hP _ =>
      isPGroup_of_reducible p hP hd.le ρ hρ W hW h0 h1

/-! ## Factors of a group through its derived limit -/

theorem pair_subgroupOf {G : Type} [Group G] {J K M : Subgroup G} (hP : Pair J K) (hJ : J ≤ M)
    (hK : K ≤ M) : Pair (J.subgroupOf M) (K.subgroupOf M) := by
  have eJ : (J.subgroupOf M).map M.subtype = J := Subgroup.map_subgroupOf_eq_of_le hJ
  have eK : (K.subgroupOf M).map M.subtype = K := Subgroup.map_subgroupOf_eq_of_le hK
  have eC : (⁅J.subgroupOf M, K.subgroupOf M⁆ : Subgroup M).map M.subtype = ⁅J, K⁆ := by
    rw [Subgroup.map_commutator, eJ, eK]
  refine ⟨Subgroup.map_injective M.subtype_injective ?_,
    Subgroup.map_injective M.subtype_injective ?_,
    fun k hk j hj => hP.normJ _ hk _ hj, fun j hj k hk => hP.normK _ hj _ hk, ?_⟩
  · rw [Subgroup.map_commutator, eJ, hP.perfJ]
  · rw [Subgroup.map_commutator, eK, hP.perfK]
  · have := hP.solv
    refine Group.isSolvable_of_isSolvable_injective
      (f := (M.subtype.comp (Subgroup.subtype ⁅J.subgroupOf M, K.subgroupOf M⁆)).codRestrict
        ⁅J, K⁆ fun x => eC ▸ Subgroup.mem_map_of_mem M.subtype x.2) fun a b hab => ?_
    exact Subtype.ext (Subtype.ext
      (congrArg (fun z : (⁅J, K⁆ : Subgroup G) => (z : G)) hab))

theorem lift_le_derivedLimit {H : Type} [Group H] [Finite H] (i : Factors H) :
    lift i ≤ derivedLimit H :=
  LiftAux.perfect_le_derivedLimit (lift_perfect i)

/-- The commutator of two lifts lies in `O_q` if its trace in the derived limit is a
`q`-group. -/
theorem lifts_le_core_of_trace (q : ℕ) [Fact q.Prime] {H : Type} [Group H] [Finite H]
    (i j : Factors H) (h : IsPGroup q
      (⁅(lift i).subgroupOf (derivedLimit H), (lift j).subgroupOf (derivedLimit H)⁆ :
        Subgroup (derivedLimit H))) : ⁅lift i, lift j⁆ ≤ pCore q H := by
  refine lifts_commutator_le_pCore q i j ?_
  have e : (⁅(lift i).subgroupOf (derivedLimit H), (lift j).subgroupOf (derivedLimit H)⁆ :
      Subgroup (derivedLimit H)).map (derivedLimit H).subtype = ⁅lift i, lift j⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le (lift_le_derivedLimit i),
      Subgroup.map_subgroupOf_eq_of_le (lift_le_derivedLimit j)]
  rw [← e]
  exact h.map _

theorem derivedLimit_normal (H : Type) [Group H] [Finite H] : (derivedLimit H).Normal := by
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq H
  rw [hn]
  infer_instance

/-- The traces of the lifts of distinct factors form a normalized pair of the derived limit. -/
theorem trace_pair {H : Type} [Group H] [Finite H] (i j : Factors H) (hij : i ≠ j) :
    Pair ((lift i).subgroupOf (derivedLimit H)) ((lift j).subgroupOf (derivedLimit H)) ∧
      Normalized ((lift i).subgroupOf (derivedLimit H))
        ((lift j).subgroupOf (derivedLimit H)) := by
  have := derivedLimit_normal H
  refine ⟨pair_subgroupOf (pair_lifts H i j hij) (lift_le_derivedLimit i)
    (lift_le_derivedLimit j), (socleLift H).subgroupOf (derivedLimit H), inferInstance,
    fun x hx => lift_le_socleLift i hx, fun x hx => lift_le_socleLift j hx,
    fun t ht x hx => conj_mem_lift (act_of_mem_socleLift ht i) hx,
    fun t ht x hx => conj_mem_lift (act_of_mem_socleLift ht j) hx⟩

/-- Factor-commutativity modulo `O_p`, from the normalized pairs of the derived limit. -/
theorem fc_of_derived (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [Finite H]
    (h : ∀ J K : Subgroup (derivedLimit H), Pair J K → Normalized J K →
      IsPGroup p (⁅J, K⁆ : Subgroup (derivedLimit H))) : FactorCommutativity H (pCore p H) := by
  intro E hE E' hE' hne
  let i : Factors H := ⟨E, hE⟩
  let j : Factors H := ⟨E', hE'⟩
  have hij : i ≠ j := fun e => hne (congrArg Subtype.val e)
  change (⁅lift i, lift j⁆ : Subgroup H) ≤ pCore p H
  exact lifts_le_core_of_trace p i j (h _ _ (trace_pair i j hij).1 (trace_pair i j hij).2)

/-- If the derived limit acts faithfully in dimension `16`, either all commutators of lifts of
distinct factors lie in `O_p`, or all of them lie in `O_2`. -/
theorem cores_of_sixteen (p : ℕ) [Fact p.Prime] {k V H : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Group H] [Finite H] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (derivedLimit H) V) (hρ : Function.Injective ρ)
    (hd : Module.finrank k V = 16) :
    FactorCommutativity H (pCore p H) ∨ FactorCommutativity H (pCore 2 H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
  · right
    intro E hE E' hE' hne
    let i : Factors H := ⟨E, hE⟩
    let j : Factors H := ⟨E', hE'⟩
    have hij : i ≠ j := fun e => hne (congrArg Subtype.val e)
    change (⁅lift i, lift j⁆ : Subgroup H) ≤ pCore 2 H
    refine lifts_le_core_of_trace 2 i j ?_
    obtain ⟨hP, T, hTn, hJT, hKT, hTJ, hTK⟩ := trace_pair i j hij
    by_cases h0 : ⁅(lift i).subgroupOf (derivedLimit H),
        (lift j).subgroupOf (derivedLimit H)⁆ = ⊥
    · rw [h0]
      exact IsPGroup.of_bot
    exact (UniqueAux.to_sixteen (Fact.out : p.Prime) (d := 16) (by norm_num) hd ρ hρ hirr
      T hP hJT hKT hTJ hTK h0).2.2.two
  · left
    push Not at hirr
    obtain ⟨W, hW, hb, ht⟩ := hirr
    exact fc_of_derived p fun J K hP _ => isPGroup_of_reducible p hP hd.le ρ hρ W hW hb ht

/-! ## Orthogonal groups of dimension seventeen -/

/-- A perfect group acts trivially on a line. -/
theorem line_trivial {k M X : Type} [Field k] [AddCommGroup M] [Module k M] [Group X]
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) (σ : Representation k X M)
    (h1 : Module.finrank k M = 1) (g : X) : σ g = 1 := by
  obtain ⟨w, -, hw⟩ := finrank_eq_one_iff'.mp h1
  have hcomm : ∀ f h : Module.End k M, f * h = h * f := by
    intro f h
    refine LinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ := hw v
    obtain ⟨a, ha⟩ := hw (f w)
    obtain ⟨b, hb⟩ := hw (h w)
    simp only [Module.End.mul_apply, map_smul, ← ha, ← hb]
    rw [smul_comm a b]
  have hle : (⊤ : Subgroup X) ≤ σ.toHomUnits.ker := by
    rw [← hX]
    refine Subgroup.commutator_le.mpr fun a _ b _ => MonoidHom.mem_ker.mpr ?_
    have hab : Commute (σ.toHomUnits a) (σ.toHomUnits b) := Units.ext (hcomm _ _)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hab
  exact congrArg Units.val (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top g)))

/-- A perfect group of isometries of a non-degenerate space of dimension `17` either has only
`p`-groups as commutators of normalized pairs, or acts faithfully on a space of dimension `16`. -/
theorem reduce_seventeen (p : ℕ) [Fact p.Prime] {k V X : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Group X] [Finite X] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) (ρ : Representation k X V)
    (hρ : Function.Injective ρ) (hd : Module.finrank k V = 17) (Q : QuadraticForm k V)
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm k V).Nondegenerate)
    (hpres : Preserves ρ Q) :
    (∀ J K : Subgroup X, Pair J K → Normalized J K → IsPGroup p (⁅J, K⁆ : Subgroup X)) ∨
      ∃ W : Submodule k V, Module.finrank k W = 16 ∧
        ∃ σ : Representation k X W, Function.Injective σ := by
  have hp : p.Prime := Fact.out
  by_cases hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
  · left
    rintro J K hP ⟨T, hTn, hJT, hKT, hTJ, hTK⟩
    by_cases h0 : ⁅J, K⁆ = ⊥
    · rw [h0]
      exact IsPGroup.of_bot
    have h := UniqueAux.to_sixteen hp (d := 17) (by norm_num) hd ρ hρ hirr T hP hJT hKT hTJ
      hTK h0
    exact absurd h.2.1 (by norm_num)
  push Not at hirr
  obtain ⟨W, hW, hb, ht⟩ := hirr
  have hsum := Submodule.finrank_quotient_add_finrank W
  have hlt := Submodule.finrank_lt ht
  have hpos : 0 < Module.finrank k W := Submodule.one_le_finrank_iff.mpr hb
  by_cases hmid : 2 ≤ Module.finrank k W ∧ Module.finrank k W ≤ 15
  · exact Or.inl fun J K hP _ => isPGroup_of_split p hP ρ hρ W hW (by omega) (by omega)
  -- there is an invariant subspace of dimension `16`
  obtain ⟨U, hU, hU16⟩ : ∃ U : Submodule k V, Inv ρ U ∧ Module.finrank k U = 16 := by
    by_cases h : Module.finrank k W = 16
    · exact ⟨W, hW, h⟩
    refine ⟨perp Q W, inv_perp hpres hW, ?_⟩
    have h1 : Module.finrank k (perp Q W) = Module.finrank k V - Module.finrank k W :=
      LinearMap.BilinForm.finrank_orthogonal hQ W
    omega
  obtain ⟨L, hLdef⟩ : ∃ L : Submodule k V, L = perp Q U := ⟨_, rfl⟩
  have hL : Inv ρ L := hLdef ▸ inv_perp hpres hU
  have hL1 : Module.finrank k L = 1 := by
    have h1 : Module.finrank k (perp Q U) = Module.finrank k V - Module.finrank k U :=
      LinearMap.BilinForm.finrank_orthogonal hQ U
    rw [hLdef]
    omega
  by_cases hint : U ⊓ L = ⊥
  · right
    have htop : U ⊔ L = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U L
      rw [hint, finrank_bot] at h1
      omega
    have key : ∀ g, subRep ρ U hU g = 1 → g = 1 := by
      intro g hg
      refine hρ ?_
      rw [map_one]
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, hu, l, hl, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := v))
      have h1 : ρ g u = u := congrArg Subtype.val (DFunLike.congr_fun hg (⟨u, hu⟩ : U))
      have h2 : ρ g l = l := congrArg Subtype.val
        (DFunLike.congr_fun (line_trivial hX (subRep ρ L hL) hL1 g) (⟨l, hl⟩ : L))
      rw [map_add, h1, h2]
      rfl
    refine ⟨U, hU16, subRep ρ U hU, fun a b e => ?_⟩
    have h1 : subRep ρ U hU (a⁻¹ * b) = 1 := by
      rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
    exact inv_mul_eq_one.mp (key _ h1)
  · left
    intro J K hP _
    have hLU : L ≤ U := by
      have h1 : 0 < Module.finrank k (U ⊓ L : Submodule k V) :=
        Submodule.one_le_finrank_iff.mpr hint
      have h2 : U ⊓ L = L :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact h2 ▸ inf_le_left
    refine isPGroup_of_coprime p _ fun g hg hcop => hρ ?_
    rw [map_one]
    -- trivial on `U`, from `L` and `U / L`
    let σ := subRep ρ U hU
    let L' : Submodule k U := L.comap U.subtype
    have hL' : Inv σ L' := fun x v hv => hL x _ hv
    have hL'1 : Module.finrank k L' = 1 := by
      rw [← hL1]
      exact (Submodule.comapSubtypeEquivOfLe hLU).finrank_eq
    have hq : Module.finrank k (U ⧸ L') ≤ 15 := by
      have := Submodule.finrank_quotient_add_finrank L'
      omega
    have hU1 : σ g = 1 := act_eq_one p σ L' hL' g hcop
      (LinearFCAux.core_all _ p hp (Or.inl (by omega)) k X J K hP L' rfl (subRep σ L' hL') g hg
        hcop)
      (LinearFCAux.core_all _ p hp (Or.inl hq) k X J K hP (U ⧸ L') rfl (quotRep σ L' hL') g hg
        hcop)
    have hV : Module.finrank k (V ⧸ U) ≤ 15 := by
      have := Submodule.finrank_quotient_add_finrank U
      omega
    exact act_eq_one p ρ U hU g hcop hU1
      (LinearFCAux.core_all _ p hp (Or.inl hV) k X J K hP (V ⧸ U) rfl (quotRep ρ U hU) g hg
        hcop)

/-! ## The induction over sections -/

open RadicalAux ClassInductionAux OneSlotAux NilSectionAux SpreadAux SolvableOverAux

/-- What the induction over sections asks of a group. A family of groups with these properties is
solved together. -/
structure Layered (Γ : Type) [Group Γ] [Finite Γ] : Prop where
  factors : ∀ (H : Subgroup Γ) (K : Type) [Group K] [Finite K] (ψ : H →* K),
    Function.Surjective ψ →
      ∃ (F : Subgroup K) (_ : F.Normal), Group.IsNilpotent F ∧ FactorCommutativity K F
  spread : ∀ s : Sec Γ (⊤ : Subgroup Γ), IsPhaseB s.Grp → ¬ Spread s.Grp 25
  residual : ∀ (s : Sec Γ (⊤ : Subgroup Γ)) (A N : Subgroup s.Grp) [A.Normal] [N.Normal],
    TopChief A N → ∃ (F : Subgroup s.Grp) (_ : F.Normal), Group.IsNilpotent F ∧ ⁅A, N⁆ ≤ F

theorem solves_of_layered (hOut : SchreierConjecture) (Γ : Type) [Group Γ] [Finite Γ]
    (h : Layered Γ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k :=
  solves_of_nilpotent_residual hOut Γ h.factors h.spread h.residual r hr

/-- Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
`A` of semilinear permutations of dimension at most `19`. Suppose that in every subgroup of `A`
the lifts of distinct factors commute modulo `O_p` or modulo `O_2`, and that its perfect subgroups
with at least five factors satisfy factor-commutativity modulo `O_p`. Then the induction applies
to `Γ`. -/
theorem layered_over (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (Γ : Type) [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hcores : ∀ M : Subgroup A,
      FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M))
    (hfive : ∀ (M : Subgroup A) (L : Subgroup M), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (f : A →* N) (hf : Function.Surjective f) : Layered Γ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- no section of `Γ` has ten independent perfect subgroups
  have h10 : ∀ (H : Subgroup Γ) (K : Type) [Group K] [Finite K] (ψ : H →* K),
      Function.Surjective ψ → ¬ Spread K 10 := by
    intro H K _ _ ψ hψ h
    obtain ⟨M, g, hg, hk⟩ := exists_cover N hq f hf H ψ hψ
    have hD10 : ¬ Spread (derivedLimit K) 10 := fun h => by
      have := semilinear p d (Or.inl hd) (φ.comp M.subtype) (hφ.comp M.subtype_injective)
        (fun a => hsl _) (of_surjective g hg h)
      omega
    obtain ⟨J, h1, h2, h3, h4⟩ := h
    exact hD10 (of_family _ J (fun i => LiftAux.perfect_le_derivedLimit (h1 i)) h1 h2 h3 h4)
  refine ⟨fun H K _ _ ψ hψ => ?_, fun s _ h => ?_, fun s B C _ _ htop => ?_⟩
  · obtain ⟨M, g, hg, hk⟩ := exists_cover N hq f hf H ψ hψ
    have := hk
    have push : ∀ (q : ℕ) [Fact q.Prime], FactorCommutativity M (pCore q M) →
        ∃ (R : Subgroup K) (_ : R.Normal), Group.IsNilpotent R ∧ FactorCommutativity K R :=
      fun q _ h => ⟨pCore q K, BlockAux.pCore_normal' q, (BlockAux.pCore_isPGroup q).isNilpotent,
        fc_of_derivedLimit q K (fc_pCore_of_surjective q g hg h)⟩
    rcases hcores M with h | h
    · exact push p h
    · exact push 2 h
  · refine h10 s.H s.Grp (QuotientGroup.mk' s.N) (QuotientGroup.mk'_surjective s.N) ?_
    exact of_le h (by norm_num)
  · obtain ⟨M, g, hg, hk⟩ := exists_cover N hq f hf s.H (QuotientGroup.mk' s.N)
      (QuotientGroup.mk'_surjective s.N)
    have hD : ResidualCommutes p (derivedLimit s.Grp) :=
      residual_of_semilinear hOut p d hd (φ.comp M.subtype) (hφ.comp M.subtype_injective)
        (fun x => hsl _) (hfive M) g hg hk
    have hcom : ResidualCommutes p s.Grp := residual_of_derivedLimit hOut p _
      (h10 s.H s.Grp (QuotientGroup.mk' s.N) (QuotientGroup.mk'_surjective s.N)) hD
    exact ⟨pCore p s.Grp, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent,
      hcom B C htop.perfect htop.minimal htop.nonabelian htop.centralizer htop.phaseB
        htop.solvable⟩

/-- The same groups are solved. -/
theorem solves_over (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (Γ : Type) [Group Γ] [Finite Γ]
    (N : Subgroup Γ) [N.Normal] (hq : Group.IsSolvable (Γ ⧸ N)) (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hcores : ∀ M : Subgroup A,
      FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M))
    (hfive : ∀ (M : Subgroup A) (L : Subgroup M), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (f : A →* N) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k :=
  solves_of_layered hOut Γ
    (layered_over hOut p d hd Γ N hq A φ hφ hsl hcores hfive f hf) r hr

theorem finite_mulAut (S : Type) [Group S] [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun e : MulAut S => (e : S → S)) DFunLike.coe_injective

/-- The induction applies to `Aut(S)` for a finite simple quotient `S` of such a group `A`. -/
theorem layered_aut_over (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] [Finite (MulAut S)] (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hcores : ∀ M : Subgroup A,
      FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M))
    (hfive : ∀ (M : Subgroup A) (L : Subgroup M), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (f : A →* S) (hf : Function.Surjective f) : Layered (MulAut S) := by
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  let g : A →* I := (MulAut.conj : S →* MulAut S).rangeRestrict.comp f
  have hg : Function.Surjective g :=
    (MulAut.conj : S →* MulAut S).rangeRestrict_surjective.comp hf
  exact layered_over hOut p d hd (MulAut S) I (hOut S) A φ hφ hsl hcores hfive g hg

/-- `Aut(S)` is then solved. -/
theorem solves_aut_over (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F))
    (hcores : ∀ M : Subgroup A,
      FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M))
    (hfive : ∀ (M : Subgroup A) (L : Subgroup M), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have := finite_mulAut S
  exact solves_of_layered hOut (MulAut S)
    (layered_aut_over hOut p d hd S A φ hφ hsl hcores hfive f hf) r hr

/-! ## Semilinear groups of dimension sixteen -/

section Sixteen

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p] {A : Type} [Group A]
  [Finite A] (φ : A →* Equiv.Perm (Fin 16 → F)) (hφ : Function.Injective φ)
  (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin 16 → F))

include hφ hsl

theorem cores_semilinear16 (M : Subgroup A) :
    FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M) := by
  have := derivedLimit_normal M
  have hPt : ⁅(⊤ : Subgroup (derivedLimit M)), (⊤ : Subgroup (derivedLimit M))⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect M)
  obtain ⟨ρ, -, hρ, -⟩ := ResidualAux.semilinear_data 16 (φ.comp M.subtype)
    (hφ.comp M.subtype_injective) (fun x => hsl _) (derivedLimit M) hPt
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact cores_of_sixteen p ρ hρ (Module.finrank_fin_fun _)

theorem five_semilinear16 (M : Subgroup A) (L : Subgroup M)
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (h5 : 5 ≤ Nat.card (Factors L)) :
    FactorCommutativity L (pCore p L) := by
  have htop : ⁅(⊤ : Subgroup (⊤ : Subgroup L)), (⊤ : Subgroup (⊤ : Subgroup L))⁆ = ⊤ :=
    PermBoundAux.perfect_type hL
  obtain ⟨ρ, -, hρ, -⟩ := ResidualAux.semilinear_data 16
    (φ.comp (M.subtype.comp L.subtype))
    (hφ.comp (M.subtype_injective.comp L.subtype_injective)) (fun x => hsl _)
    (⊤ : Subgroup L) htop
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let ε : L →* (⊤ : Subgroup L) := Subgroup.topEquiv.symm.toMonoidHom
  have hε : Function.Injective ε := Subgroup.topEquiv.symm.injective
  exact fc_of_five p (ρ.comp ε) (fun a b e => hε (hρ e)) (Module.finrank_fin_fun _) hL h5

end Sixteen

/-- A group of semilinear permutations of dimension `16` is solved. -/
theorem solves_semilinear16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (A : Type) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin 16 → F)) (hφ : Function.Injective φ)
    (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin 16 → F)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* A)) r k := by
  have : Subsingleton (A ⧸ (⊤ : Subgroup A)) := QuotientGroup.subsingleton_quotient_top
  let e : A ≃* (⊤ : Subgroup A) := Subgroup.topEquiv.symm
  exact solves_over hOut p 16 (by norm_num) A ⊤ inferInstance A φ hφ hsl
    (cores_semilinear16 p φ hφ hsl) (five_semilinear16 p φ hφ hsl) e.toMonoidHom e.surjective
    r hr

/-- `Aut(S)` for a finite simple quotient of a group of semilinear permutations of dimension
`16`. -/
theorem solves_aut_semilinear16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Type) [Group A] [Finite A] (φ : A →* Equiv.Perm (Fin 16 → F))
    (hφ : Function.Injective φ) (hsl : ∀ a, φ a ∈ semilinearGroup F (Fin 16 → F))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  solves_aut_over hOut p 16 (by norm_num) S A φ hφ hsl (cores_semilinear16 p φ hφ hsl)
    (five_semilinear16 p φ hφ hsl) f hf r hr

/-- `Aut(PSL_16(F))` is solved whenever `PSL_16(F)` is simple. -/
theorem solves_aut_psl16 (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 16) F)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin 16) F))) r k := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Finite (Matrix.ProjectiveSpecialLinearGroup (Fin 16) F) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 16) F)))
  exact solves_aut_semilinear16 hOut (ringChar F) _ _ (slAction F 16) (slAction_injective F 16)
    (slAction_semilinear F 16)
    (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 16) F)))
    (QuotientGroup.mk'_surjective _) r hr

/-! ## Orthogonal groups of dimension seventeen over a finite field -/

section Seventeen

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p]
  (Q : QuadraticForm F (Fin 17 → F))
  (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F (Fin 17 → F)).Nondegenerate)

include hQ

/-- A perfect group of semisimilarities acts by isometries over the algebraic closure. -/
theorem data_seventeen {D : Type} [Group D] [Finite D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (φ : D →* semisimilarityGroup Q)
    (hφ : Function.Injective φ) :
    (∀ J K : Subgroup D, Pair J K → Normalized J K → IsPGroup p (⁅J, K⁆ : Subgroup D)) ∨
      ∃ W : Submodule (AlgebraicClosure F) (Fin 17 → AlgebraicClosure F),
        Module.finrank (AlgebraicClosure F) W = 16 ∧
          ∃ σ : Representation (AlgebraicClosure F) D W, Function.Injective σ := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let ψ : D →* Equiv.Perm (Fin 17 → F) := (semisimilarityGroup Q).subtype.comp φ
  obtain ⟨ρ, Q', hpres, hnd, hker⟩ := exists_base_change 17 Q hQ ψ
    (fun d => mem_isometry_of_perfect 17 Q hQ hD φ d)
  have hρ : Function.Injective ρ := by
    intro a b e
    have h1 : ρ (a⁻¹ * b) = 1 := by
      rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
    have h2 : φ (a⁻¹ * b) = 1 := Subtype.ext (hker _ h1)
    exact inv_mul_eq_one.mp (hφ (h2.trans (map_one φ).symm))
  exact reduce_seventeen p hD ρ hρ (Module.finrank_fin_fun _) Q' hnd hpres

theorem cores_seventeen {A : Type} [Group A] [Finite A] (φ : A →* semisimilarityGroup Q)
    (hφ : Function.Injective φ) (M : Subgroup A) :
    FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M) := by
  have hPt : ⁅(⊤ : Subgroup (derivedLimit M)), (⊤ : Subgroup (derivedLimit M))⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect M)
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  rcases data_seventeen p Q hQ hPt
    (φ.comp (M.subtype.comp (derivedLimit M).subtype))
    (hφ.comp (M.subtype_injective.comp (derivedLimit M).subtype_injective))
    with h | ⟨W, hW, σ, hσ⟩
  · exact Or.inl (fc_of_derived p h)
  · exact cores_of_sixteen p σ hσ hW

theorem five_seventeen {A : Type} [Group A] [Finite A] (φ : A →* semisimilarityGroup Q)
    (hφ : Function.Injective φ) (M : Subgroup A) (L : Subgroup M)
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (h5 : 5 ≤ Nat.card (Factors L)) :
    FactorCommutativity L (pCore p L) := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  rcases data_seventeen p Q hQ hL (φ.comp (M.subtype.comp L.subtype))
    (hφ.comp (M.subtype_injective.comp L.subtype_injective)) with h | ⟨W, hW, σ, hσ⟩
  · exact fc_of_normalized p L h
  · exact fc_of_five p σ hσ hW hL h5

end Seventeen

/-- `Aut(S)` for a finite simple quotient of a group of semisimilarities of a non-degenerate
quadratic form in dimension `17`. -/
theorem solves_aut_orthogonal17 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 17 → F))
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F (Fin 17 → F)).Nondegenerate)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (semisimilarityGroup Q)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  let φ : A →* Equiv.Perm (Fin 17 → F) := (semisimilarityGroup Q).subtype.comp A.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp A.subtype_injective
  exact solves_aut_over hOut p 17 (by norm_num) S A φ hφ
    (fun a => semisimilarity_le_semilinear Q a.1.2)
    (cores_seventeen p Q hQ A.subtype A.subtype_injective)
    (five_seventeen p Q hQ A.subtype A.subtype_injective) f hf r hr

end LargeAux

end CosetCSP
