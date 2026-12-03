/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LinearFCGroups
import CosetCSP.Proofs.LinearFCReps
import CosetCSP.Proofs.PermBounds
import CosetCSP.Proofs.FactorCommutativity

/-!
# Theorems 5.1(2) and 5.3(1): factor-commutativity for linear groups of small dimension

The core: if `J` and `K` are perfect subgroups of a finite group normalizing each other, with
solvable commutator, then in every representation of dimension `d` over an algebraically closed
field of characteristic `p`, with `d ≤ 15`, or `p = 2` and `d ≤ 24`, every element of `[J, K]` of
order prime to `p` acts trivially. The proof is by induction on `d`.
-/

open scoped commutatorElement
open scoped TensorProduct

namespace CosetCSP

namespace LinearFCAux

open Module PermBoundAux

/-- The statement of the core in dimension `d` and characteristic `p`. -/
def Core (d p : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G] [Finite G]
    (J K : Subgroup G), Pair J K → ∀ (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V], finrank k V = d → ∀ ρ : Representation k G V,
    ∀ g ∈ ⁅J, K⁆, (orderOf g).Coprime p → ρ g = 1

/-- The range of dimensions covered. -/
def Admissible (d p : ℕ) : Prop := d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)

/-! ## A perfect group in tiny dimension -/

section Tiny

variable {k V G : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Group G] [Finite G]

/-- A finite abelian group of exponent a prime `r` and order less than `r^2`, or less than `r^3`
when `r ≤ 3`, admits only the trivial action of a perfect group. -/
theorem perfect_small_action {J Y : Type} [Group J] [CommGroup Y] [Finite Y]
    (hJ : ⁅(⊤ : Subgroup J), (⊤ : Subgroup J)⁆ = ⊤) {r : ℕ} (hr : r.Prime)
    (hY : ∀ y : Y, y ^ r = 1) (h : Nat.card Y < r ^ 2 ∨ (r ≤ 3 ∧ Nat.card Y < r ^ 3))
    (ψ : J →* MulAut Y) (g : J) : ψ g = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hp : IsPGroup r Y := fun y => ⟨1, by rw [pow_one]; exact hY y⟩
  obtain ⟨m, hm⟩ := hp.exists_card_eq
  have h3 : m < 2 ∨ (r ≤ 3 ∧ m = 2) := by
    rcases h with h | ⟨hr3, h⟩
    · rw [hm] at h
      exact Or.inl ((Nat.pow_lt_pow_iff_right hr.one_lt).mp h)
    · rw [hm] at h
      have := (Nat.pow_lt_pow_iff_right hr.one_lt).mp h
      omega
  rcases h3 with h1 | ⟨hr3, h2⟩
  · rcases (show m = 0 ∨ m = 1 by omega) with e | e
    · have : Subsingleton Y := (Nat.card_eq_one_iff_unique.mp (by rw [hm, e, pow_zero])).1
      exact MulEquiv.ext fun y => Subsingleton.elim _ _
    · exact aut_trivial_of_prime hJ ψ hr (by rw [hm, e, pow_one]) g
  · have h23 : r = 2 ∨ r = 3 := by
      have := hr.two_le
      omega
    rcases h23 with e | e
    · exact aut_trivial_of_card_le hJ ψ (by rw [hm, h2, e]; norm_num) g
    · have hpair : ∀ g, pairAct ψ g = 1 := fun g => by
        refine perm_four ?_ hJ (pairAct ψ) g
        have h1 := two_mul_card_pairs_le (D := Y) fun d hd =>
          inv_ne_self hr (by omega) (hY d) hd
        have h2' := card_neOne_lt (D := Y)
        have : Nat.card Y = 9 := by rw [hm, h2, e]; norm_num
        omega
      have hsq : ∀ g, ψ g * ψ g = 1 := fun g => MulEquiv.ext fun d => by
        change ψ g (ψ g d) = d
        rcases pm_of_pairAct ψ g (hpair g) d with h | h
        · rw [h, h]
        · rw [h, map_inv, h, inv_inv]
      refine hom_trivial_of_commute hJ ψ (fun a b => ?_) g
      have inv : ∀ g, (ψ g)⁻¹ = ψ g := fun g => inv_eq_of_mul_eq_one_left (hsq g)
      have h1 := inv (a * b)
      rw [map_mul, mul_inv_rev, inv, inv] at h1
      exact h1.symm

/-- A normal subgroup whose commutators act trivially commutes with the whole of a perfect group in
dimension at most four. -/
theorem tiny_abelian (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) {p r : ℕ} [CharP k p]
    [Fact r.Prime] (hrp : r ≠ p) (hdim : finrank k V ≤ 4) (ρ : Representation k G V)
    (A : Subgroup G) [A.Normal] (hA : IsPGroup r A)
    (hab : ∀ a ∈ A, ∀ b ∈ A, ρ ⁅a, b⁆ = 1) : ∀ g : G, ∀ a ∈ A, ρ ⁅g, a⁆ = 1 := by
  intro g a ha
  have hr : r.Prime := Fact.out
  let π := QuotientGroup.mk' ρ.ker
  let σ : Representation k (G ⧸ ρ.ker) V := QuotientGroup.lift ρ.ker ρ le_rfl
  have hσ : ∀ x, σ (π x) = ρ x := fun _ => rfl
  let B := A.map π
  have : B.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  have hBab : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hab x hx y hy)
  have hBcard : (Nat.card B : k) ≠ 0 := by
    obtain ⟨n, hn⟩ := (hA.map π).exists_card_eq
    rw [hn, Nat.cast_pow]
    refine pow_ne_zero _ fun h => ?_
    rcases CharP.char_is_prime_or_zero k p with hp | hp
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp
        ((CharP.cast_eq_zero_iff k p r).mp h)).symm
    · have h1 := (CharP.cast_eq_zero_iff k p r).mp h
      rw [hp, zero_dvd_iff] at h1
      exact hr.ne_zero h1
  obtain ⟨X, hX, E, f, htop, hne, hsc, hmove, -, hsum, -⟩ := eig_system σ B hBab hBcard
  have := Fintype.ofFinite X
  have hX4 : Nat.card X ≤ 4 := by
    rw [finsum_eq_sum_of_fintype] at hsum
    have h1 : ∑ _x : X, 1 ≤ ∑ x, finrank k (E x) :=
      Finset.sum_le_sum fun x _ => Submodule.one_le_finrank_iff.mpr (hne x)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h1
    omega
  have hGQ : ⁅(⊤ : Subgroup (G ⧸ ρ.ker)), (⊤ : Subgroup (G ⧸ ρ.ker))⁆ = ⊤ := by
    have h := congrArg (Subgroup.map π) hG
    rwa [Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  have hfix : ∀ q x, f q x = x := fun q x => by
    rw [perm_four hX4 hGQ f q]
    rfl
  have hcomm : σ (π g) * σ (π a) = σ (π a) * σ (π g) := by
    have : ∀ x, E x ≤ LinearMap.ker (σ (π g) * σ (π a) - σ (π a) * σ (π g)) := by
      intro x v hv
      obtain ⟨c, hc⟩ := hsc x (π a) (Subgroup.mem_map_of_mem π ha)
      have h1 := hmove (π g) x v hv
      rw [hfix] at h1
      change σ (π g) (σ (π a) v) - σ (π a) (σ (π g) v) = 0
      rw [hc v hv, hc _ h1, map_smul, sub_self]
    have h2 : (⊤ : Submodule k V) ≤ LinearMap.ker (σ (π g) * σ (π a) - σ (π a) * σ (π g)) :=
      htop ▸ iSup_le this
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_le_iff.mp h2))
  have h3 : ρ (g * a) = ρ (a * g) := by
    rw [← hσ, ← hσ, map_mul, map_mul, map_mul, map_mul]
    exact hcomm
  rw [show ⁅g, a⁆ = (g * a) * (a * g)⁻¹ by rw [commutatorElement_def]; group, map_mul, h3,
    ← map_mul, mul_inv_cancel, map_one]

/-- A perfect group in dimension at most four commutes with every normal `r`-subgroup, `r` prime to
the characteristic, if only the primes `2` and `3` themselves have a power at most the dimension. -/
theorem tiny (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) {p r : ℕ} [CharP k p]
    [Fact r.Prime] (hrp : r ≠ p) (hdim : finrank k V ≤ 4)
    (hcond : ∀ m, 1 ≤ m → r ^ m ≤ finrank k V → m = 1 ∧ r ≤ 3)
    (ρ : Representation k G V) (hρ : Function.Injective ρ) (R : Subgroup G) [R.Normal]
    (hR : IsPGroup r R) : ⁅(⊤ : Subgroup G), R⁆ = ⊥ := by
  have hr : r.Prime := Fact.out
  by_contra hne
  obtain ⟨R0, ⟨hn0, hle0, hne0⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {B | B.Normal ∧ B ≤ R ∧ ⁅(⊤ : Subgroup G), B⁆ ≠ ⊥} ⟨R, inferInstance, le_rfl, hne⟩
  have hR0 : IsPGroup r R0 := hR.to_le hle0
  have cen : ∀ B : Subgroup G, B.Normal → B < R0 → B ≤ Subgroup.center G := by
    intro B hB hlt x hx
    have h0 : ⁅(⊤ : Subgroup G), B⁆ = ⊥ := by
      by_contra h
      exact hmin B ⟨hB, hlt.le.trans hle0, h⟩ hlt
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    have h1 : ⁅g, x⁆ ∈ (⊥ : Subgroup G) :=
      h0 ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
  have hfull : ⁅(⊤ : Subgroup G), R0⁆ = R0 := by
    refine eq_of_le_of_not_lt (Subgroup.commutator_le_right _ _) fun hlt => hne0 ?_
    have hc := cen _ inferInstance hlt
    refine comm_eq_bot_of_perfect hG (eq_bot_iff.mpr (Subgroup.commutator_le.mpr
      fun x hx g _ => ?_))
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hc hx) g).symm
  -- it suffices that `R0` commutes with `G` in the representation
  apply hne0
  suffices h : ∀ g, ∀ a ∈ R0, ρ ⁅g, a⁆ = 1 by
    refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun g _ a ha => ?_)
    exact Subgroup.mem_bot.mpr (hρ ((h g a ha).trans (map_one ρ).symm))
  by_cases hab : ∀ a ∈ R0, ∀ b ∈ R0, a * b = b * a
  · refine tiny_abelian hG hrp hdim ρ R0 hR0 fun a ha b hb => ?_
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (hab a ha b hb), map_one]
  -- the centre of `R0` is central in `G`
  let Z : Subgroup G := (Subgroup.center R0).map R0.subtype
  have hZn : Z.Normal := inferInstance
  have hZlt : Z < R0 := by
    refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun e => hab fun a ha b hb => ?_
    obtain ⟨z, hz, hza⟩ : a ∈ Z := e.symm ▸ ha
    have : z = ⟨a, ha⟩ := Subtype.ext hza
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp (this ▸ hz) ⟨b, hb⟩)).symm
  have hZc := cen Z hZn hZlt
  -- commutators and `r`-th powers of `R0` are central
  have hnil : Group.IsNilpotent R0 := hR0.isNilpotent
  have hnt : Nontrivial R0 := by
    refine (Subgroup.nontrivial_iff_ne_bot R0).mpr fun e => hne0 ?_
    rw [e, Subgroup.commutator_bot_right]
  have hD : ⁅R0, R0⁆ < R0 := by
    have : Group.IsSolvable R0 := inferInstance
    have h1 : ⁅(⊤ : Subgroup R0), ⊤⁆ < ⊤ := Group.IsSolvable.commutator_lt_of_ne_bot top_ne_bot
    have h2 := (Subgroup.map_lt_map_iff_of_injective (f := R0.subtype)
      R0.subtype_injective).mpr h1
    rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
  have hDc := cen _ inferInstance hD
  have hpow : ∀ a ∈ R0, a ^ r ∈ Subgroup.center G := by
    intro a ha
    let P : Subgroup G := Subgroup.closure ((fun x => x ^ r) '' (R0 : Set G)) ⊔ ⁅R0, R0⁆
    have hPn : P.Normal := by
      have : (Subgroup.closure ((fun x => x ^ r) '' (R0 : Set G))).Normal := by
        refine ⟨fun x hx g => ?_⟩
        have : Subgroup.closure ((fun x => x ^ r) '' (R0 : Set G)) ≤
            (Subgroup.closure ((fun x => x ^ r) '' (R0 : Set G))).comap
              (MulAut.conj g).toMonoidHom := by
          refine (Subgroup.closure_le _).mpr ?_
          rintro _ ⟨y, hy, rfl⟩
          refine Subgroup.subset_closure ⟨g * y * g⁻¹, hn0.conj_mem y hy g, ?_⟩
          change (g * y * g⁻¹) ^ r = g * y ^ r * g⁻¹
          exact conj_pow
        exact this hx
      exact Subgroup.sup_normal _ _
    have hPle : P ≤ R0 := sup_le ((Subgroup.closure_le _).mpr (by
      rintro _ ⟨y, hy, rfl⟩
      exact pow_mem hy r)) hD.le
    have hPlt : P < R0 := by
      refine lt_of_le_of_ne hPle fun e => ?_
      -- in the abelian quotient `R0 / [R0, R0]` the `r`-th power map is not surjective
      let D := (⁅R0, R0⁆ : Subgroup G).subgroupOf R0
      have hDn : D.Normal := inferInstance
      have hQc : ∀ x y : R0 ⧸ D, x * y = y * x := by
        intro x y
        induction x using QuotientGroup.induction_on with
        | _ x =>
          induction y using QuotientGroup.induction_on with
          | _ y =>
            refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
            have e : ((x : G) * y)⁻¹ * ((y : G) * x) = ⁅(y : G)⁻¹, (x : G)⁻¹⁆ := by
              rw [commutatorElement_def]
              group
            change ((x : G) * y)⁻¹ * ((y : G) * x) ∈ ⁅R0, R0⁆
            rw [e]
            exact Subgroup.commutator_mem_commutator (inv_mem y.2) (inv_mem x.2)
      let pw : R0 ⧸ D →* R0 ⧸ D :=
        { toFun := fun x => x ^ r
          map_one' := one_pow r
          map_mul' := fun x y => Commute.mul_pow (hQc x y) r }
      have hQnt : Nontrivial (R0 ⧸ D) := by
        refine QuotientGroup.nontrivial_iff.mpr fun e => hD.ne (le_antisymm hD.le ?_)
        exact Subgroup.subgroupOf_eq_top.mp e
      have hsurj : Function.Surjective pw := by
        have hle : R0.subtype.range ≤ (pw.range.comap (QuotientGroup.mk' D)).map R0.subtype := by
          rw [Subgroup.range_subtype]
          conv_lhs => rw [← e]
          refine sup_le ((Subgroup.closure_le _).mpr ?_) fun x hx => ?_
          · rintro _ ⟨y, hy, rfl⟩
            exact ⟨⟨y, hy⟩ ^ r, ⟨QuotientGroup.mk ⟨y, hy⟩, rfl⟩, rfl⟩
          · refine ⟨⟨x, hD.le hx⟩, ?_, rfl⟩
            change QuotientGroup.mk' D ⟨x, hD.le hx⟩ ∈ pw.range
            rw [show QuotientGroup.mk' D ⟨x, hD.le hx⟩ = 1 from
              (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hx)]
            exact one_mem _
        intro y
        induction y using QuotientGroup.induction_on with
        | _ y =>
          obtain ⟨z, hz, hzy⟩ := hle ⟨y, rfl⟩
          have : z = y := Subtype.ext hzy
          exact this ▸ hz
      have hinj := Finite.injective_iff_surjective.mpr hsurj
      have hQp : IsPGroup r (R0 ⧸ D) := hR0.to_quotient D
      obtain ⟨n, hn⟩ := hQp.exists_card_eq
      have hn0' : n ≠ 0 := fun e => by
        rw [e, pow_zero] at hn
        exact absurd (Finite.one_lt_card_iff_nontrivial.mpr hQnt) (by omega)
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r (hn ▸ dvd_pow_self r hn0')
      have hx1 : pw x = pw 1 := by
        change x ^ r = 1 ^ r
        rw [one_pow, ← hx, pow_orderOf_eq_one]
      rw [hinj hx1, orderOf_one] at hx
      exact hr.one_lt.ne hx
    exact cen P hPn hPlt (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨a, ha, rfl⟩))
  -- the eigenspaces of the centre
  have hZab : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := fun x _ y hy =>
    Subgroup.mem_center_iff.mp (hZc hy) x
  have hZcard : (Nat.card Z : k) ≠ 0 := by
    obtain ⟨n, hn⟩ := (hR0.to_le (Subgroup.map_subtype_le _ : Z ≤ R0)).exists_card_eq
    rw [hn, Nat.cast_pow]
    refine pow_ne_zero _ fun h => ?_
    rcases CharP.char_is_prime_or_zero k p with hp | hp
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp
        ((CharP.cast_eq_zero_iff k p r).mp h)).symm
    · have h1 := (CharP.cast_eq_zero_iff k p r).mp h
      rw [hp, zero_dvd_iff] at h1
      exact hr.ne_zero h1
  obtain ⟨X, hX, E, f, htop, hEne, hsc, hmove, -, hsum, -⟩ := eig_system ρ Z hZab hZcard
  have := Fintype.ofFinite X
  have hX4 : Nat.card X ≤ 4 := by
    rw [finsum_eq_sum_of_fintype] at hsum
    have h1 : ∑ _x : X, 1 ≤ ∑ x, finrank k (E x) :=
      Finset.sum_le_sum fun x _ => Submodule.one_le_finrank_iff.mpr (hEne x)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h1
    omega
  have hfix : ∀ g x, ∀ v ∈ E x, ρ g v ∈ E x := fun g x v hv => by
    have h1 := hmove g x v hv
    rwa [perm_four hX4 hG f g] at h1
  intro g a ha
  suffices h : ∀ x, ∀ v ∈ E x, ρ ⁅g, a⁆ v = v by
    have h2 : (⊤ : Submodule k V) ≤ LinearMap.ker (ρ ⁅g, a⁆ - LinearMap.id) :=
      htop ▸ iSup_le fun x v hv => by
        change ρ ⁅g, a⁆ v - v = 0
        rw [h x v hv, sub_self]
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_le_iff.mp h2))
  intro x
  let σ : Representation k G (E x) :=
    { toFun := fun g => (ρ g).restrict (hfix g x)
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        change ρ 1 (v : V) = v
        rw [map_one]
        rfl)
      map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by
        change ρ (a * b) (v : V) = ρ a (ρ b v)
        rw [map_mul]
        rfl) }
  have σval : ∀ g (v : E x), ((σ g v : E x) : V) = ρ g v := fun _ _ => rfl
  suffices h : σ ⁅g, a⁆ = 1 by
    intro v hv
    exact congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩)
  have hdimx : finrank k (E x) ≤ finrank k V := Submodule.finrank_le _
  by_cases habx : ∀ a ∈ R0, ∀ b ∈ R0, σ ⁅a, b⁆ = 1
  · exact tiny_abelian hG hrp (hdimx.trans hdim) σ R0 hR0 habx g a ha
  exfalso
  apply habx
  have : Nontrivial (E x) := Submodule.nontrivial_iff_ne_bot.mpr (hEne x)
  -- an irreducible subrepresentation of `R0` on this eigenspace
  obtain ⟨U, ⟨hUne, hUinv⟩, hUmin⟩ := (wellFounded_lt (α := Submodule k (E x))).has_min
    {U | U ≠ ⊥ ∧ ∀ h : R0, ∀ v ∈ U, σ (h : G) v ∈ U}
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
  let τ : Representation k R0 U :=
    { toFun := fun h => (σ (h : G)).restrict (hUinv h)
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        change σ ((1 : R0) : G) (v : E x) = v
        rw [OneMemClass.coe_one, map_one]
        rfl)
      map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by
        change σ ((a * b : R0) : G) (v : E x) = σ a (σ b v)
        rw [MulMemClass.coe_mul, map_mul]
        rfl) }
  have τirr : ∀ W : Submodule k U, (∀ g, ∀ v ∈ W, τ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases h : W = ⊥
    · exact Or.inl h
    refine Or.inr ?_
    have hW' : W.map U.subtype = U := by
      refine eq_of_le_of_not_lt (Submodule.map_subtype_le _ _) fun hlt => ?_
      refine hUmin _ ⟨fun e => h ?_, fun g v hv => ?_⟩ hlt
      · exact Submodule.map_injective_of_injective U.injective_subtype
          (e.trans (Submodule.map_bot _).symm)
      · obtain ⟨w, hw, rfl⟩ := hv
        exact ⟨τ g w, hW g w hw, rfl⟩
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨w, hw, hwv⟩ : (v : E x) ∈ W.map U.subtype := hW'.symm ▸ v.2
    exact (Subtype.ext hwv : w = v) ▸ hw
  -- commutators act by scalars
  have hsc' : ∀ y h : R0, ∃ c : k, σ ⁅(y : G), (h : G)⁆ = c • (1 : Module.End k (E x)) := by
    intro y h
    have hmem : ⁅(y : G), (h : G)⁆ ∈ Z := by
      have h1 : ⁅(y : G), (h : G)⁆ ∈ R0 :=
        hD.le (Subgroup.commutator_mem_commutator y.2 h.2)
      refine ⟨⟨_, h1⟩, Subgroup.mem_center_iff.mpr fun z => Subtype.ext ?_, rfl⟩
      exact Subgroup.mem_center_iff.mp
        (hDc (Subgroup.commutator_mem_commutator y.2 h.2)) z
    obtain ⟨c, hc⟩ := hsc x _ hmem
    exact ⟨c, LinearMap.ext fun v => Subtype.ext (hc v v.2)⟩
  choose c hc using hsc'
  have τcomm : ∀ y h : R0, τ ⁅y, h⁆ = c y h • (1 : Module.End k U) := fun y h =>
    LinearMap.ext fun v => Subtype.ext (by
      change σ ((⁅y, h⁆ : R0) : G) (v : E x) = c y h • (v : E x)
      rw [show ((⁅y, h⁆ : R0) : G) = ⁅(y : G), (h : G)⁆ from rfl, hc]
      rfl)
  let C : Subgroup R0 :=
    { carrier := {h | ∀ y : R0, σ ⁅(y : G), (h : G)⁆ = 1}
      one_mem' := fun y => by rw [OneMemClass.coe_one, commutatorElement_one_right, map_one]
      mul_mem' := fun {a b} ha hb y => by
        have e : ⁅(y : G), ((a * b : R0) : G)⁆ =
            ⁅(y : G), (a : G)⁆ * ((a : G) * ⁅(y : G), (b : G)⁆ * (a : G)⁻¹) := by
          simp only [MulMemClass.coe_mul, commutatorElement_def]
          group
        rw [e, map_mul, ha y, one_mul, map_mul, map_mul, hb y, mul_one, ← map_mul,
          mul_inv_cancel, map_one]
      inv_mem' := fun {a} ha y => by
        have e : ⁅(y : G), ((a⁻¹ : R0) : G)⁆ =
            (a : G)⁻¹ * ⁅(y : G), (a : G)⁆⁻¹ * (a : G) := by
          simp only [InvMemClass.coe_inv, commutatorElement_def]
          group
        have h1 : σ ⁅(y : G), (a : G)⁆⁻¹ = 1 := by
          have h2 : σ (⁅(y : G), (a : G)⁆⁻¹ * ⁅(y : G), (a : G)⁆) = 1 := by
            rw [inv_mul_cancel, map_one]
          rwa [map_mul, ha y, mul_one] at h2
        rw [e, map_mul, map_mul, h1, mul_one, ← map_mul, inv_mul_cancel, map_one] }
  have memC : ∀ h : R0, h ∈ C ↔ ∀ y : R0, σ ⁅(y : G), (h : G)⁆ = 1 := fun _ => Iff.rfl
  -- `C` is invariant under `G`
  have Cinv : ∀ (g : G) (h : R0), h ∈ C → MulAut.conjNormal (H := R0) g h ∈ C := by
    intro g h hh y
    have e : ⁅(y : G), ((MulAut.conjNormal (H := R0) g h : R0) : G)⁆ =
        g * ⁅((MulAut.conjNormal (H := R0) g⁻¹ y : R0) : G), (h : G)⁆ * g⁻¹ := by
      simp only [MulAut.conjNormal_apply, commutatorElement_def]
      group
    rw [e, map_mul, map_mul, hh, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hCn : C.Normal := ⟨fun h hh y => by
    have e : y * h * y⁻¹ = MulAut.conjNormal (H := R0) (y : G) h :=
      Subtype.ext (by rw [MulAut.conjNormal_apply]; rfl)
    exact e ▸ Cinv y h hh⟩
  have τC : ∀ h : R0, h ∈ C ↔ ∀ y : R0, τ ⁅y, h⁆ = 1 := by
    intro h
    constructor
    · intro hh y
      refine LinearMap.ext fun v => Subtype.ext ?_
      change σ ⁅(y : G), (h : G)⁆ (v : E x) = v
      rw [hh y]
      rfl
    · intro hh y
      have h1 : c y h = 1 := by
        have h3 : c y h • (1 : Module.End k U) = 1 := (τcomm y h).symm.trans (hh y)
        obtain ⟨u, hu⟩ := exists_ne (0 : U)
        have h4 : c y h • u = u := congrArg (fun T : Module.End k U => T u) h3
        exact smul_left_injective k hu (h4.trans (one_smul k u).symm)
      rw [hc, h1, one_smul]
  have hcard := card_quotient_eq_sq τ τirr (fun y h => c y h) τcomm C τC
  -- the quotient `R0 / C` is a small elementary abelian group
  have hDC : ∀ a b : R0, ⁅a, b⁆ ∈ C := by
    intro a b y
    have h1 : ⁅(y : G), ((⁅a, b⁆ : R0) : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
        (hDc (Subgroup.commutator_mem_commutator a.2 b.2)) y)
    rw [h1, map_one]
  have hQc : ∀ x y : R0 ⧸ C, x * y = y * x := by
    intro x y
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_
    induction x using QuotientGroup.induction_on with
    | _ x =>
      induction y using QuotientGroup.induction_on with
      | _ y =>
        change QuotientGroup.mk' C ⁅x, y⁆ = 1
        exact (QuotientGroup.eq_one_iff _).mpr (hDC x y)
  let _ : CommGroup (R0 ⧸ C) := { (inferInstance : Group (R0 ⧸ C)) with mul_comm := hQc }
  have hQr : ∀ z : R0 ⧸ C, z ^ r = 1 := by
    intro z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      change QuotientGroup.mk' C (z ^ r) = 1
      refine (QuotientGroup.eq_one_iff _).mpr fun y => ?_
      have h1 : ⁅(y : G), ((z ^ r : R0) : G)⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (hpow z z.2) y)
      rw [h1, map_one]
  obtain ⟨n, hn⟩ := (hR0.to_quotient C).exists_card_eq
  have hsq : finrank k U ^ 2 = r ^ n := hcard.symm.trans hn
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hr).mp
    (show finrank k U ∣ r ^ n from hsq ▸ dvd_pow_self _ two_ne_zero)
  have hnm : n = 2 * m := by
    rw [hm, ← pow_mul] at hsq
    have := Nat.pow_right_injective hr.two_le hsq
    omega
  have hsmall : Nat.card (R0 ⧸ C) < r ^ 2 ∨ (r ≤ 3 ∧ Nat.card (R0 ⧸ C) < r ^ 3) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · refine Or.inl ?_
      rw [hn, hnm, h0]
      exact Nat.pow_lt_pow_right hr.one_lt (by omega)
    · have hle : r ^ m ≤ finrank k V := by
        rw [← hm]
        exact (Submodule.finrank_le U).trans hdimx
      obtain ⟨h1, h3⟩ := hcond m h0 hle
      refine Or.inr ⟨h3, ?_⟩
      rw [hn, hnm, h1]
      exact Nat.pow_lt_pow_right hr.one_lt (by omega)
  -- the action of `G` on it is trivial
  let act : G →* MulAut (R0 ⧸ C) :=
    { toFun := fun g => QuotientGroup.congr C C (MulAut.conjNormal (H := R0) g) (by
        refine le_antisymm ?_ fun h hh => ?_
        · rintro _ ⟨h, hh, rfl⟩
          exact Cinv g h hh
        · refine ⟨MulAut.conjNormal (H := R0) g⁻¹ h, Cinv _ _ hh, ?_⟩
          change MulAut.conjNormal (H := R0) g (MulAut.conjNormal (H := R0) g⁻¹ h) = h
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_one' := MulEquiv.ext fun z => by
        induction z using QuotientGroup.induction_on with
        | _ z =>
          change QuotientGroup.mk (MulAut.conjNormal (H := R0) 1 z) = QuotientGroup.mk z
          rw [map_one, MulAut.one_apply]
      map_mul' := fun a b => MulEquiv.ext fun z => by
        induction z using QuotientGroup.induction_on with
        | _ z =>
          change QuotientGroup.mk (MulAut.conjNormal (H := R0) (a * b) z) =
            QuotientGroup.mk (MulAut.conjNormal (H := R0) a (MulAut.conjNormal (H := R0) b z))
          rw [map_mul, MulAut.mul_apply] }
  have htriv := perfect_small_action hG hr hQr hsmall act
  have hR0C : R0 ≤ C.map R0.subtype := by
    conv_lhs => rw [← hfull]
    refine Subgroup.commutator_le.mpr fun g _ a ha => ?_
    have h1 : QuotientGroup.mk' C (MulAut.conjNormal (H := R0) g ⟨a, ha⟩) =
        QuotientGroup.mk' C ⟨a, ha⟩ :=
      DFunLike.congr_fun (htriv g) (QuotientGroup.mk' C ⟨a, ha⟩)
    have h2 := (QuotientGroup.eq (s := C)).mp h1.symm
    have h3 := hCn.conj_mem _ h2 ⟨a, ha⟩
    refine ⟨_, h3, ?_⟩
    change a * (a⁻¹ * ((MulAut.conjNormal (H := R0) g ⟨a, ha⟩ : R0) : G)) * a⁻¹ = _
    rw [MulAut.conjNormal_apply, mul_inv_cancel_left, commutatorElement_def]
  intro a ha b hb
  obtain ⟨b', hb', e⟩ := hR0C hb
  have : b' = ⟨b, hb⟩ := Subtype.ext e
  exact (this ▸ hb') ⟨a, ha⟩

end Tiny

/-! ## Two commuting perfect groups on a small module -/

section Modules

variable {G Y : Type} [Group G] [Finite G] [CommGroup Y] [Finite Y] {J K : Subgroup G}

/-- `H` acts trivially. -/
def Triv (ψ : G →* MulAut Y) (H : Subgroup G) : Prop := ∀ h ∈ H, ψ h = 1

/-- An invariant subgroup. -/
def Inv (ψ : G →* MulAut Y) (S : Subgroup Y) : Prop := ∀ g, ∀ y ∈ S, ψ g y ∈ S

omit [Finite G] [Finite Y] in
theorem act_mul (ψ : G →* MulAut Y) (a b : G) (y : Y) : ψ (a * b) y = ψ a (ψ b y) := by
  rw [map_mul, MulAut.mul_apply]

omit [Finite G] [Finite Y] in
theorem act_inv (ψ : G →* MulAut Y) (a : G) (y : Y) : ψ a⁻¹ (ψ a y) = y := by
  rw [← act_mul, inv_mul_cancel, map_one, MulAut.one_apply]

/-- The action on an invariant subgroup. -/
def resAct (ψ : G →* MulAut Y) (S : Subgroup Y) (hS : Inv ψ S) : G →* MulAut S where
  toFun g :=
    { toFun := fun y => ⟨ψ g y, hS g y y.2⟩
      invFun := fun y => ⟨ψ g⁻¹ y, hS g⁻¹ y y.2⟩
      left_inv := fun y => Subtype.ext (act_inv ψ g y)
      right_inv := fun y => Subtype.ext (by
        have := act_inv ψ g⁻¹ (y : Y)
        rwa [inv_inv] at this)
      map_mul' := fun x y => Subtype.ext (map_mul (ψ g) (x : Y) y) }
  map_one' := MulEquiv.ext fun y => Subtype.ext (by
    change ψ 1 (y : Y) = y
    rw [map_one, MulAut.one_apply])
  map_mul' a b := MulEquiv.ext fun y => Subtype.ext (act_mul ψ a b y)

omit [Finite G] [Finite Y] in
theorem map_inv_eq (ψ : G →* MulAut Y) (S : Subgroup Y) (hS : Inv ψ S) (g : G) :
    S.map (ψ g).toMonoidHom = S := by
  refine le_antisymm ?_ fun y hy => ⟨ψ g⁻¹ y, hS _ y hy, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hS g y hy
  · have := act_inv ψ g⁻¹ y
    rwa [inv_inv] at this

/-- The action on the quotient by an invariant subgroup. -/
def quoAct (ψ : G →* MulAut Y) (S : Subgroup Y) (hS : Inv ψ S) : G →* MulAut (Y ⧸ S) where
  toFun g := QuotientGroup.congr S S (ψ g) (map_inv_eq ψ S hS g)
  map_one' := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z =>
      change QuotientGroup.mk (ψ 1 z) = QuotientGroup.mk z
      rw [map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z =>
      change QuotientGroup.mk (ψ (a * b) z) = QuotientGroup.mk (ψ a (ψ b z))
      rw [act_mul]

omit [Finite Y] in
/-- A perfect subgroup acting trivially on an invariant subgroup and on the quotient acts
trivially, in exponent `r`. -/
theorem glue {H : Subgroup G} (hH : ⁅H, H⁆ = H) {r : ℕ} (hr : r.Prime) (hY : ∀ y : Y, y ^ r = 1)
    (ψ : G →* MulAut Y) (S : Subgroup Y) (h1 : ∀ h ∈ H, ∀ s ∈ S, ψ h s = s)
    (h2 : ∀ h ∈ H, ∀ y, ψ h y * y⁻¹ ∈ S) : Triv ψ H := by
  have : Fact r.Prime := ⟨hr⟩
  let φ : H →* MulAut Y := ψ.comp H.subtype
  have hpow : ∀ h : H, φ h ^ r = 1 := by
    intro h
    refine MulEquiv.ext fun y => ?_
    obtain ⟨d, hd⟩ : ∃ d, d = ψ h y * y⁻¹ := ⟨_, rfl⟩
    have hdS : d ∈ S := hd ▸ h2 h h.2 y
    have hy : φ h y = d * y := by
      change ψ h y = d * y
      rw [hd, inv_mul_cancel_right]
    have hit : ∀ i : ℕ, (φ h ^ i) y = d ^ i * y := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hfix : φ h d = d := h1 h h.2 d hdS
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hfix, hy, pow_succ, mul_assoc]
    rw [hit, hY, one_mul, MulAut.one_apply]
  have hpg : IsPGroup r φ.range := by
    rintro ⟨_, h, rfl⟩
    exact ⟨1, Subtype.ext (by
      change φ h ^ r ^ 1 = 1
      rw [pow_one, hpow])⟩
  intro h hh
  have : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have := hpg.isNilpotent
  have := trivial_of_perfect_solvable (perfect_range (perfect_type hH) φ)
    ⟨φ ⟨h, hh⟩, ⟨h, hh⟩, rfl⟩
  exact congrArg Subtype.val this

/-- The least exponent of an order on which a perfect group can act non-trivially. -/
def low (r : ℕ) : ℕ := if r ≤ 3 then 3 else 2

omit [Finite G] in
theorem low_le {H : Subgroup G} (hH : ⁅H, H⁆ = H) {r : ℕ} (hr : r.Prime) (hY : ∀ y : Y, y ^ r = 1)
    (ψ : G →* MulAut Y) (hne : ¬ Triv ψ H) : r ^ low r ≤ Nat.card Y := by
  by_contra hc
  rw [not_le] at hc
  refine hne fun h hh => ?_
  have h' : Nat.card Y < r ^ 2 ∨ (r ≤ 3 ∧ Nat.card Y < r ^ 3) := by
    unfold low at hc
    split_ifs at hc with h3
    · exact Or.inr ⟨h3, hc⟩
    · exact Or.inl hc
  exact perfect_small_action (perfect_type hH) hr hY h' (ψ.comp H.subtype) ⟨h, hh⟩

omit [Finite Y] in
theorem inv_of_sup (hs : J ⊔ K = ⊤) (ψ : G →* MulAut Y) (S : Subgroup Y)
    (hJ : ∀ j ∈ J, ∀ y ∈ S, ψ j y ∈ S) (hK : ∀ k ∈ K, ∀ y ∈ S, ψ k y ∈ S) : Inv ψ S := by
  let T : Subgroup G :=
    { carrier := {g | ∀ y ∈ S, ψ g y ∈ S}
      one_mem' := fun y hy => by rwa [map_one, MulAut.one_apply]
      mul_mem' := fun {a b} ha hb y hy => by
        rw [act_mul]
        exact ha _ (hb y hy)
      inv_mem' := fun {a} ha y hy => by
        have hpow : ∀ n : ℕ, ∀ z ∈ S, ψ (a ^ n) z ∈ S := by
          intro n
          induction n with
          | zero => exact fun z hz => by rwa [pow_zero, map_one, MulAut.one_apply]
          | succ n ih =>
            intro z hz
            rw [pow_succ, act_mul]
            exact ih _ (ha z hz)
        have e : a⁻¹ = a ^ (orderOf a - 1) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [e]
        exact hpow _ y hy }
  have : (⊤ : Subgroup G) ≤ T := hs ▸ sup_le hJ hK
  exact fun g => this (Subgroup.mem_top g)

/-- In an irreducible module on which `[J, K]` is trivial and neither `J` nor `K` is, a minimal
`J`-invariant subgroup is moved off itself by an element of `K`. -/
theorem irreducible_split (hP : Pair J K) (hs : J ⊔ K = ⊤) (ψ : G →* MulAut Y)
    (hirr : ∀ S, Inv ψ S → S = ⊥ ∨ S = ⊤) (h0 : Triv ψ ⁅J, K⁆) (hJ : ¬ Triv ψ J)
    (hK : ¬ Triv ψ K) : ∃ M : Subgroup Y, (∀ j ∈ J, ∀ m ∈ M, ψ j m ∈ M) ∧
      (¬ ∀ j ∈ J, ∀ m ∈ M, ψ j m = m) ∧ ∃ k0 ∈ K, M.map (ψ k0).toMonoidHom ⊓ M = ⊥ := by
  have hcomm : ∀ j ∈ J, ∀ k ∈ K, ∀ y, ψ j (ψ k y) = ψ k (ψ j y) := by
    intro j hj k hk y
    have h1 := h0 _ (Subgroup.commutator_mem_commutator hj hk)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact DFunLike.congr_fun h1 y
  have hnt : Nontrivial Y := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hJ fun j _ => MulEquiv.ext fun y => Subsingleton.elim _ _
  obtain ⟨M, ⟨hMne, hMJ⟩, hmin⟩ := (wellFounded_lt (α := Subgroup Y)).has_min
    {M | M ≠ ⊥ ∧ ∀ j ∈ J, ∀ m ∈ M, ψ j m ∈ M} ⟨⊤, top_ne_bot, fun _ _ _ _ => Subgroup.mem_top _⟩
  have htrans : ∀ k ∈ K, ∀ j ∈ J, ∀ m ∈ M.map (ψ k).toMonoidHom,
      ψ j m ∈ M.map (ψ k).toMonoidHom := by
    rintro k hk j hj _ ⟨m, hm, rfl⟩
    exact ⟨ψ j m, hMJ j hj m hm, (hcomm j hj k hk m).symm⟩
  let S : Subgroup Y := ⨆ k : K, M.map (ψ (k : G)).toMonoidHom
  have hMS : M ≤ S := by
    refine le_trans (fun m hm => ?_) (le_iSup (fun k : K => M.map (ψ (k : G)).toMonoidHom) 1)
    refine ⟨m, hm, ?_⟩
    change ψ ((1 : K) : G) m = m
    rw [OneMemClass.coe_one, map_one, MulAut.one_apply]
  have hSle : ∀ (g : G), (∀ k : K, M.map (ψ (k : G)).toMonoidHom ≤ S.comap (ψ g).toMonoidHom) →
      ∀ y ∈ S, ψ g y ∈ S := fun g h y hy => (iSup_le h : S ≤ S.comap (ψ g).toMonoidHom) hy
  have hSinv : Inv ψ S := by
    refine inv_of_sup hs ψ S (fun j hj => hSle j fun k y hy => ?_)
      fun k' hk' => hSle k' fun k => ?_
    · exact le_iSup (fun k : K => M.map (ψ (k : G)).toMonoidHom) k (htrans k k.2 j hj y hy)
    · rintro _ ⟨m, hm, rfl⟩
      refine le_iSup (fun k : K => M.map (ψ (k : G)).toMonoidHom) (⟨k', hk'⟩ * k) ?_
      exact ⟨m, hm, act_mul ψ k' k m⟩
  have hStop : S = ⊤ := (hirr S hSinv).resolve_left fun h => hMne (le_bot_iff.mp (h ▸ hMS))
  -- `M` is a proper subgroup
  have hMtop : M ≠ ⊤ := by
    intro htop
    let E : Subring (AddMonoid.End (Additive Y)) :=
      { carrier := {f | ∀ j ∈ J, ∀ y : Y, f (Additive.ofMul (ψ j y)) =
          Additive.ofMul (ψ j (f (Additive.ofMul y)).toMul)}
        one_mem' := fun _ _ _ => rfl
        mul_mem' := fun {a b} ha hb j hj y => by
          change a (b (Additive.ofMul (ψ j y))) = _
          rw [hb j hj y]
          exact ha j hj _
        zero_mem' := fun j _ y => by
          change (0 : Additive Y) = Additive.ofMul (ψ j 1)
          rw [map_one]
          rfl
        add_mem' := fun {a b} ha hb j hj y => by
          change a (Additive.ofMul (ψ j y)) + b (Additive.ofMul (ψ j y)) =
            Additive.ofMul (ψ j ((a (Additive.ofMul y)).toMul * (b (Additive.ofMul y)).toMul))
          rw [ha j hj y, hb j hj y, map_mul]
          rfl
        neg_mem' := fun {a} ha j hj y => by
          change -a (Additive.ofMul (ψ j y)) =
            Additive.ofMul (ψ j ((a (Additive.ofMul y)).toMul)⁻¹)
          rw [ha j hj y, map_inv]
          rfl }
    have hinj : ∀ f : E, f ≠ 0 → Function.Injective (f.1 : Additive Y → Additive Y) := by
      intro f hf
      let N : Subgroup Y :=
        { carrier := {y | f.1 (Additive.ofMul y) = 0}
          one_mem' := map_zero f.1
          mul_mem' := fun {a b} ha hb => by
            change f.1 (Additive.ofMul a + Additive.ofMul b) = 0
            rw [map_add, show f.1 (Additive.ofMul a) = 0 from ha,
              show f.1 (Additive.ofMul b) = 0 from hb, add_zero]
          inv_mem' := fun {a} ha => by
            change f.1 (-Additive.ofMul a) = 0
            rw [map_neg, show f.1 (Additive.ofMul a) = 0 from ha, neg_zero] }
      have hNJ : ∀ j ∈ J, ∀ n ∈ N, ψ j n ∈ N := fun j hj n hn => by
        change f.1 (Additive.ofMul (ψ j n)) = 0
        rw [f.2 j hj n, show f.1 (Additive.ofMul n) = 0 from hn]
        exact congrArg Additive.ofMul (map_one (ψ j))
      have hNbot : N = ⊥ := by
        by_contra hN
        have hNM : N = M := eq_of_le_of_not_lt (htop ▸ le_top) fun hlt => hmin N ⟨hN, hNJ⟩ hlt
        apply hf
        refine Subtype.ext (AddMonoidHom.ext fun y => ?_)
        have : y.toMul ∈ N := by
          rw [hNM, htop]
          exact Subgroup.mem_top _
        exact this
      refine (injective_iff_map_eq_zero f.1).mpr fun y hy => ?_
      have : y.toMul ∈ N := hy
      rw [hNbot, Subgroup.mem_bot] at this
      exact this
    have : Finite E := Finite.of_injective (fun f : E => (f.1 : Additive Y → Additive Y))
      fun a b h => Subtype.ext (DFunLike.coe_injective h)
    have : Nontrivial (Additive Y) := hnt
    have : Nontrivial E := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      obtain ⟨y, hy⟩ := exists_ne (0 : Additive Y)
      exact hy (DFunLike.congr_fun (congrArg Subtype.val h) y).symm
    have : NoZeroDivisors E := ⟨fun {a b} h => by
      by_cases ha : a = 0
      · exact Or.inl ha
      refine Or.inr (Subtype.ext (AddMonoidHom.ext fun y => hinj a ha ?_))
      change a.1 (b.1 y) = a.1 0
      rw [map_zero]
      exact DFunLike.congr_fun (congrArg Subtype.val h) y⟩
    have : IsDomain E := NoZeroDivisors.to_isDomain E
    have hfield := Finite.isDomain_to_isField E
    have mem : ∀ k ∈ K, (MonoidHom.toAdditive (ψ k).toMonoidHom : AddMonoid.End (Additive Y)) ∈
        E := fun k hk j hj y => congrArg Additive.ofMul (hcomm j hj k hk y).symm
    refine hK fun k hk => ?_
    refine hom_trivial_of_commute (perfect_type hP.perfK) (ψ.comp K.subtype) (fun a b => ?_)
      ⟨k, hk⟩
    refine MulEquiv.ext fun y => ?_
    have h1 := hfield.mul_comm ⟨_, mem a a.2⟩ ⟨_, mem b b.2⟩
    exact congrArg Additive.toMul
      (DFunLike.congr_fun (congrArg Subtype.val h1) (Additive.ofMul y))
  refine ⟨M, hMJ, fun htriv => ?_, ?_⟩
  · refine hJ fun j hj => MulEquiv.ext fun y => ?_
    let F : Subgroup Y := (ψ j).toMonoidHom.eqLocus (MonoidHom.id Y)
    have : S ≤ F := iSup_le fun k => by
      rintro _ ⟨m, hm, rfl⟩
      change ψ j (ψ k m) = ψ k m
      rw [hcomm j hj k k.2, htriv j hj m hm]
    exact this (hStop ▸ Subgroup.mem_top y)
  · by_contra hno
    push Not at hno
    apply hMtop
    rw [← hStop]
    refine le_antisymm hMS (iSup_le fun k => ?_)
    have hk := hno k k.2
    have hinvk := htrans k k.2
    have hint : M.map (ψ (k : G)).toMonoidHom ⊓ M = M := by
      refine eq_of_le_of_not_lt inf_le_right fun hlt => hmin _ ⟨hk, fun j hj m hm => ?_⟩ hlt
      exact ⟨hinvk j hj m hm.1, hMJ j hj m hm.2⟩
    have hle : M ≤ M.map (ψ (k : G)).toMonoidHom := by
      conv_lhs => rw [← hint]
      exact inf_le_left
    exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq
      (Subgroup.card_map_of_injective (ψ (k : G)).injective))).symm.le

/-- Below the bound `r ^ (2 a)` one of `J` and `K` acts trivially. -/
theorem module_small (hP : Pair J K) (hs : J ⊔ K = ⊤) {r : ℕ} (hr : r.Prime) (n : ℕ) :
    ∀ (Y : Type) [CommGroup Y] [Finite Y], Nat.card Y = n → n < r ^ (2 * low r) →
    (∀ y : Y, y ^ r = 1) →
    (∀ (Z : Type) [CommGroup Z] [Finite Z], Nat.card Z ≤ n → (∀ z : Z, z ^ r = 1) →
      ∀ φ : G →* MulAut Z, (∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) → Triv φ ⁅J, K⁆) →
    ∀ ψ : G →* MulAut Y, Triv ψ J ∨ Triv ψ K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y _ _ hn hlt hY h0 ψ
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hJ, hK⟩ := hcon
    by_cases hirr : ∀ S, Inv ψ S → S = ⊥ ∨ S = ⊤
    · obtain ⟨M, hMJ, hMnt, k0, hk0, hdis⟩ :=
        irreducible_split hP hs ψ hirr (h0 Y hn.le hY ψ hirr) hJ hK
      have hM : r ^ low r ≤ Nat.card M := by
        have hMJ' : ∀ j : J, ∀ m ∈ M, ψ j m ∈ M := fun j => hMJ j j.2
        by_contra hc
        rw [not_le] at hc
        refine hMnt fun j hj m hm => ?_
        let φ : J →* MulAut M :=
          { toFun := fun j =>
              { toFun := fun m => ⟨ψ j m, hMJ' j m m.2⟩
                invFun := fun m => ⟨ψ (j⁻¹ : J) m, hMJ' _ m m.2⟩
                left_inv := fun m => Subtype.ext (act_inv ψ j m)
                right_inv := fun m => Subtype.ext (by
                  have := act_inv ψ ((j : G)⁻¹) (m : Y)
                  rwa [inv_inv] at this)
                map_mul' := fun a b => Subtype.ext (map_mul (ψ j) (a : Y) b) }
            map_one' := MulEquiv.ext fun m => Subtype.ext (by
              change ψ ((1 : J) : G) (m : Y) = m
              rw [OneMemClass.coe_one, map_one, MulAut.one_apply])
            map_mul' := fun a b => MulEquiv.ext fun m => Subtype.ext
              (act_mul ψ (a : G) b m) }
        have h' : Nat.card M < r ^ 2 ∨ (r ≤ 3 ∧ Nat.card M < r ^ 3) := by
          unfold low at hc
          split_ifs at hc with h3
          · exact Or.inr ⟨h3, hc⟩
          · exact Or.inl hc
        have := perfect_small_action (perfect_type hP.perfJ) hr
          (fun m : M => Subtype.ext (hY m)) h' φ ⟨j, hj⟩
        exact congrArg Subtype.val (DFunLike.congr_fun this ⟨m, hm⟩)
      -- two disjoint copies of `M` do not fit
      let e : M × M →* Y := M.subtype.coprod ((ψ k0).toMonoidHom.comp M.subtype)
      have he : Function.Injective e := by
        refine (injective_iff_map_eq_one e).mpr fun x hx => ?_
        change (x.1 : Y) * ψ k0 x.2 = 1 at hx
        have h1 : ψ k0 x.2 ∈ M.map (ψ k0).toMonoidHom ⊓ M :=
          ⟨⟨x.2, x.2.2, rfl⟩, by
            rw [eq_inv_of_mul_eq_one_right hx]
            exact M.inv_mem x.1.2⟩
        rw [hdis, Subgroup.mem_bot] at h1
        have h2 : (x.2 : Y) = 1 := (ψ k0).injective (h1.trans (map_one (ψ k0)).symm)
        rw [h1, mul_one] at hx
        exact Prod.ext (Subtype.ext hx) (Subtype.ext h2)
      have h1 := Nat.card_le_card_of_injective e he
      rw [Nat.card_prod, hn] at h1
      have h2 : r ^ (2 * low r) ≤ n := by
        rw [two_mul, pow_add]
        exact (Nat.mul_le_mul hM hM).trans h1
      omega
    · push Not at hirr
      obtain ⟨S, hS, hSbot, hStop⟩ := hirr
      have hSlt : Nat.card S < n := hn ▸ lt_of_le_of_ne (Subgroup.card_le_card_group S)
        fun h => hStop (Subgroup.eq_top_of_card_eq S h)
      have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup S
      have hQlt : Nat.card (Y ⧸ S) < n := by
        have h1 : 1 < Nat.card S := Finite.one_lt_card_iff_nontrivial.mpr
          ((Subgroup.nontrivial_iff_ne_bot S).mpr hSbot)
        have h2 : 0 < Nat.card (Y ⧸ S) := Nat.card_pos
        rw [← hn, hcard]
        exact lt_mul_of_one_lt_right h2 h1
      have hQexp : ∀ z : Y ⧸ S, z ^ r = 1 := fun z => by
        induction z using QuotientGroup.induction_on with
        | _ z => rw [← QuotientGroup.mk_pow, hY, QuotientGroup.mk_one]
      have hSexp : ∀ s : S, s ^ r = 1 := fun s => Subtype.ext (hY s)
      have onS := ih _ hSlt S rfl (hSlt.trans hlt) hSexp
        (fun Z _ _ hZ => h0 Z (hZ.trans hSlt.le)) (resAct ψ S hS)
      have onQ := ih _ hQlt (Y ⧸ S) rfl (hQlt.trans hlt) hQexp
        (fun Z _ _ hZ => h0 Z (hZ.trans hQlt.le)) (quoAct ψ S hS)
      -- a perfect group trivial on both pieces is trivial
      have both : ∀ H : Subgroup G, ⁅H, H⁆ = H → Triv (resAct ψ S hS) H →
          Triv (quoAct ψ S hS) H → Triv ψ H := by
        intro H hH h1 h2
        refine glue hH hr hY ψ S (fun h hh s hs' => ?_) fun h hh y => ?_
        · exact congrArg Subtype.val (DFunLike.congr_fun (h1 h hh) ⟨s, hs'⟩)
        · have h3 : (QuotientGroup.mk (ψ h y) : Y ⧸ S) = QuotientGroup.mk y :=
            DFunLike.congr_fun (h2 h hh) (QuotientGroup.mk y)
          have h4 := (QuotientGroup.eq (s := S)).mp h3.symm
          rwa [mul_comm] at h4
      have lows : ∀ H : Subgroup G, ⁅H, H⁆ = H → ¬ Triv (resAct ψ S hS) H →
          r ^ low r ≤ Nat.card S := fun H hH h => low_le hH hr hSexp _ h
      have lowq : ∀ H : Subgroup G, ⁅H, H⁆ = H → ¬ Triv (quoAct ψ S hS) H →
          r ^ low r ≤ Nat.card (Y ⧸ S) := fun H hH h => low_le hH hr hQexp _ h
      have fin : r ^ low r ≤ Nat.card S → r ^ low r ≤ Nat.card (Y ⧸ S) → False := by
        intro h1 h2
        have h3 : r ^ (2 * low r) ≤ n := by
          rw [two_mul, pow_add, ← hn, hcard]
          exact Nat.mul_le_mul h2 h1
        omega
      rcases onS with hSJ | hSK
      · have hQJ : ¬ Triv (quoAct ψ S hS) J := fun h => hJ (both J hP.perfJ hSJ h)
        have hQK := onQ.resolve_left hQJ
        have hSK : ¬ Triv (resAct ψ S hS) K := fun h => hK (both K hP.perfK h hQK)
        exact fin (lows K hP.perfK hSK) (lowq J hP.perfJ hQJ)
      · have hQK : ¬ Triv (quoAct ψ S hS) K := fun h => hK (both K hP.perfK hSK h)
        have hQJ := onQ.resolve_right hQK
        have hSJ : ¬ Triv (resAct ψ S hS) J := fun h => hJ (both J hP.perfJ h hQJ)
        exact fin (lows J hP.perfJ hSJ) (lowq K hP.perfK hQK)

/-- A group of order eight and exponent two carries no non-degenerate alternating pairing with
values in the units of a field. -/
theorem no_pairing_eight {S k : Type} [CommGroup S] [Finite S] [Field k] (h8 : Nat.card S = 8)
    (hS : ∀ s : S, s ^ 2 = 1) (c : S → S → kˣ) (hl : ∀ x x' y, c (x * x') y = c x y * c x' y)
    (hr : ∀ x y y', c x (y * y') = c x y * c x y') (halt : ∀ x, c x x = 1)
    (hnd : ∀ s, (∀ t, c s t = 1) → s = 1) : False := by
  classical
  have one_l : ∀ y, c 1 y = 1 := fun y => by
    have := hl 1 1 y
    rw [mul_one] at this
    exact mul_left_cancel (a := c 1 y) (by rw [mul_one, ← this])
  have pm : ∀ x y, c x y = 1 ∨ c x y = -1 := by
    intro x y
    have h1 : c x y ^ 2 = 1 := by
      rw [pow_two, ← hl, ← pow_two, hS, one_l]
    have h2 : (c x y : k) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    rcases sq_eq_one_iff.mp h2 with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext (by rw [h, Units.val_neg, Units.val_one]))
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨t, ht⟩ : ∃ t, c s t ≠ 1 := by
    by_contra h
    push Not at h
    exact hs (hnd s h)
  have hst : c s t = -1 := (pm s t).resolve_left ht
  have hts : c t s = -1 := by
    have h1 := halt (s * t)
    rw [hl, hr, hr, halt, halt, one_mul, mul_one, hst] at h1
    rw [eq_inv_of_mul_eq_one_right h1]
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_one])
  let H0 : Finset S := {1, s, t, s * t}
  obtain ⟨u, hu⟩ : ∃ u, u ∉ H0 := by
    by_contra h
    push Not at h
    have := Fintype.ofFinite S
    have h2 : Nat.card S ≤ 4 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine (Finset.card_le_card fun x _ => h x).trans ?_
      exact Finset.card_le_four
    omega
  let a : S := if c u s = 1 then 1 else t
  let b : S := if c u t = 1 then 1 else s
  have ha : a = 1 ∨ a = t := by
    by_cases h : c u s = 1
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have hb : b = 1 ∨ b = s := by
    by_cases h : c u t = 1
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  obtain ⟨v, hv⟩ : ∃ v, v = u * a * b := ⟨_, rfl⟩
  have hbs : c b s = 1 := by
    rcases hb with h | h
    · rw [h, one_l]
    · rw [h, halt]
  have hat : c a t = 1 := by
    rcases ha with h | h
    · rw [h, one_l]
    · rw [h, halt]
  have hvs : c v s = 1 := by
    rw [hv, hl, hl, hbs, mul_one]
    by_cases h : c u s = 1
    · rw [show a = 1 from ite_eq_left h, one_l, mul_one, h]
    · rw [show a = t from ite_eq_right h, hts, (pm u s).resolve_left h, neg_mul_neg, mul_one]
  have hvt : c v t = 1 := by
    rw [hv, hl, hl, hat, mul_one]
    by_cases h : c u t = 1
    · rw [show b = 1 from ite_eq_left h, one_l, mul_one, h]
    · rw [show b = s from ite_eq_right h, hst, (pm u t).resolve_left h, neg_mul_neg, mul_one]
  have inv2 : ∀ x : S, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (by rw [← pow_two, hS])
  have hvH : v ∉ H0 := by
    intro h
    apply hu
    have e : u = v * b * a := by
      have h1 : v * b * a = u * (a * a) * (b * b) := by
        rw [hv]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      rw [h1, ← pow_two, ← pow_two, hS, hS, mul_one, mul_one]
    have sq : ∀ x : S, x * x = 1 := fun x => by rw [← pow_two, hS]
    have sq' : ∀ x y : S, x * (x * y) = y := fun x y => by rw [← mul_assoc, sq, one_mul]
    rw [e]
    simp only [H0, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h <;> rcases ha with i | i <;> rcases hb with j | j <;>
      rw [h, i, j] <;> simp [mul_comm, mul_left_comm, sq, sq']
  have htop : Subgroup.closure ({s, t, v} : Set S) = ⊤ := by
    let T := Subgroup.closure ({s, t, v} : Set S)
    have hsT : s ∈ T := Subgroup.subset_closure (by simp)
    have htT : t ∈ T := Subgroup.subset_closure (by simp)
    have hvT : v ∈ T := Subgroup.subset_closure (by simp)
    have h5 : 4 < Nat.card T := by
      have hsub : (insert v H0 : Finset S).card ≤ Nat.card T := by
        have h1 : ∀ x ∈ (insert v H0 : Finset S), x ∈ T := by
          intro x hx
          simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hvT
          · exact one_mem _
          · exact hsT
          · exact htT
          · exact mul_mem hsT htT
        have h2 := Nat.card_le_card_of_injective
          (fun x : (insert v H0 : Finset S) => (⟨x.1, h1 x.1 x.2⟩ : T))
          fun x y h => Subtype.ext (congrArg (fun z : T => (z : S)) h)
        rwa [Nat.card_eq_finsetCard] at h2
      have h4 : H0.card = 4 := by
        have s1 : t ≠ 1 := fun h => ht (by
          rw [h]
          have := hr s 1 1
          rw [mul_one] at this
          exact mul_left_cancel (a := c s 1) (by rw [mul_one, ← this]))
        have s2 : s ≠ t := fun h => ht (h ▸ halt s)
        have s3 : s * t ≠ 1 := fun h => s2 (by
          rw [← inv2 t]
          exact eq_inv_of_mul_eq_one_left h)
        have s4 : s * t ≠ s := fun h => s1 (mul_left_cancel (h.trans (mul_one s).symm))
        have s5 : s * t ≠ t := fun h => hs (mul_right_cancel (h.trans (one_mul t).symm))
        simp only [H0]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact s5.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨s2, s4.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hs.symm, s1.symm, s3.symm⟩
      rw [Finset.card_insert_of_notMem hvH, h4] at hsub
      omega
    refine Subgroup.eq_top_of_card_eq T ?_
    have hd : Nat.card T ∣ 2 ^ 3 := by
      have := Subgroup.card_subgroup_dvd_card T
      rwa [h8] at this
    obtain ⟨m, hm, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rw [h8, e]
    rw [e] at h5
    have : m = 3 := by
      by_contra h
      have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    rw [this]
    norm_num
  have hv1 : v = 1 := by
    refine hnd v fun x => ?_
    have hx : x ∈ Subgroup.closure ({s, t, v} : Set S) := htop ▸ Subgroup.mem_top x
    let χ : S →* kˣ := MonoidHom.mk' (c v) (hr v)
    have : Subgroup.closure ({s, t, v} : Set S) ≤ χ.ker := by
      refine (Subgroup.closure_le _).mpr fun y hy => ?_
      rcases hy with rfl | rfl | rfl
      · exact hvs
      · exact hvt
      · exact halt _
    exact this hx
  exact hvH (by simp [H0, hv1])

/-- The case of order `64`: a non-degenerate alternating invariant pairing excludes two non-trivial
actions. -/
theorem module_eight {k : Type} [Field k] (hP : Pair J K) (hs : J ⊔ K = ⊤)
    (h64 : Nat.card Y = 64) (hY : ∀ y : Y, y ^ 2 = 1) (ψ : G →* MulAut Y) (c : Y → Y → kˣ)
    (hl : ∀ x x' y, c (x * x') y = c x y * c x' y) (hr : ∀ x y y', c x (y * y') = c x y * c x y')
    (halt : ∀ x, c x x = 1) (hnd : ∀ y, (∀ x, c x y = 1) → y = 1)
    (hinv : ∀ g x y, c (ψ g x) (ψ g y) = c x y)
    (h0 : ∀ (Z : Type) [CommGroup Z] [Finite Z], Nat.card Z ≤ 64 → (∀ z : Z, z ^ 2 = 1) →
      ∀ φ : G →* MulAut Z, (∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) → Triv φ ⁅J, K⁆) :
    Triv ψ J ∨ Triv ψ K := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hJ, hK⟩ := hcon
  have two : Nat.Prime 2 := Nat.prime_two
  have low2 : low 2 = 3 := rfl
  by_cases hirr : ∀ S, Inv ψ S → S = ⊥ ∨ S = ⊤
  swap
  · push Not at hirr
    obtain ⟨S, hS, hSbot, hStop⟩ := hirr
    have hSlt : Nat.card S < 64 := h64 ▸ lt_of_le_of_ne (Subgroup.card_le_card_group S)
      fun h => hStop (Subgroup.eq_top_of_card_eq S h)
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup S
    rw [h64] at hcard
    have hQlt : Nat.card (Y ⧸ S) < 64 := by
      have h1 : 1 < Nat.card S := Finite.one_lt_card_iff_nontrivial.mpr
        ((Subgroup.nontrivial_iff_ne_bot S).mpr hSbot)
      have h2 : 0 < Nat.card (Y ⧸ S) := Nat.card_pos
      rw [hcard]
      exact lt_mul_of_one_lt_right h2 h1
    have hQexp : ∀ z : Y ⧸ S, z ^ 2 = 1 := fun z => by
      induction z using QuotientGroup.induction_on with
      | _ z => rw [← QuotientGroup.mk_pow, hY, QuotientGroup.mk_one]
    have hSexp : ∀ s : S, s ^ 2 = 1 := fun s => Subtype.ext (hY s)
    have onS := module_small hP hs two _ S rfl (by rw [low2]; omega) hSexp
      (fun Z _ _ hZ => h0 Z (hZ.trans hSlt.le)) (resAct ψ S hS)
    have onQ := module_small hP hs two _ (Y ⧸ S) rfl (by rw [low2]; omega) hQexp
      (fun Z _ _ hZ => h0 Z (hZ.trans hQlt.le)) (quoAct ψ S hS)
    have both : ∀ H : Subgroup G, ⁅H, H⁆ = H → Triv (resAct ψ S hS) H →
        Triv (quoAct ψ S hS) H → Triv ψ H := by
      intro H hH h1 h2
      refine glue hH two hY ψ S (fun h hh s hs' => ?_) fun h hh y => ?_
      · exact congrArg Subtype.val (DFunLike.congr_fun (h1 h hh) ⟨s, hs'⟩)
      · have h3 : (QuotientGroup.mk (ψ h y) : Y ⧸ S) = QuotientGroup.mk y :=
          DFunLike.congr_fun (h2 h hh) (QuotientGroup.mk y)
        have h4 := (QuotientGroup.eq (s := S)).mp h3.symm
        rwa [mul_comm] at h4
    -- the form excludes a perfect group which acts on `S` only
    have excl : ∀ H : Subgroup G, ⁅H, H⁆ = H → Nat.card S = 8 → Triv (quoAct ψ S hS) H →
        ¬ Triv (resAct ψ S hS) H → False := by
      intro H hH h8 hQ hnt
      have hmove : ∀ h ∈ H, ∀ y, ψ h y * y⁻¹ ∈ S := by
        intro h hh y
        have h3 : (QuotientGroup.mk (ψ h y) : Y ⧸ S) = QuotientGroup.mk y :=
          DFunLike.congr_fun (hQ h hh) (QuotientGroup.mk y)
        have h4 := (QuotientGroup.eq (s := S)).mp h3.symm
        rwa [mul_comm] at h4
      have c1 : ∀ x, c x 1 = 1 := fun x => by
        have := hr x 1 1
        rw [mul_one] at this
        exact mul_left_cancel (a := c x 1) (by rw [mul_one, ← this])
      by_cases hiso : ∀ s ∈ S, ∀ t ∈ S, c s t = 1
      · refine hnt fun h hh => MulEquiv.ext fun s => Subtype.ext ?_
        change ψ h (s : Y) = s
        refine mul_inv_eq_one.mp (hnd _ fun x => ?_)
        have h1 := hinv h x (s : Y)
        have h2 : c (ψ h x) (ψ h s) = c x (ψ h s) := by
          conv_lhs => rw [show ψ h x = ψ h x * x⁻¹ * x by rw [inv_mul_cancel_right]]
          rw [hl, hiso _ (hmove h hh x) _ (hS h s s.2), one_mul]
        rw [hr, ← h2, h1, ← hr, mul_inv_cancel, c1]
      let Rad : Subgroup Y :=
        { carrier := {s | s ∈ S ∧ ∀ t ∈ S, c s t = 1}
          one_mem' := ⟨one_mem _, fun t _ => by
            have := hl 1 1 t
            rw [mul_one] at this
            exact mul_left_cancel (a := c 1 t) (by rw [mul_one, ← this])⟩
          mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun t ht => by
            rw [hl, ha.2 t ht, hb.2 t ht, one_mul]⟩
          inv_mem' := fun {a} ha => by
            have : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hY])
            rw [this]
            exact ha }
      have hRS : Rad ≤ S := fun x hx => hx.1
      have hRne : Rad ≠ S := fun e => hiso fun s hs' t ht => (e.symm ▸ hs' : s ∈ Rad).2 t ht
      by_cases hRbot : Rad = ⊥
      · refine no_pairing_eight h8 hSexp (fun a b => c a b) (fun _ _ _ => hl _ _ _)
          (fun _ _ _ => hr _ _ _) (fun _ => halt _) fun s h => Subtype.ext ?_
        have : (s : Y) ∈ Rad := ⟨s.2, fun t ht => h ⟨t, ht⟩⟩
        rw [hRbot, Subgroup.mem_bot] at this
        exact this
      · refine hnt fun h hh => ?_
        have hRinv : Inv (resAct ψ S hS) (Rad.subgroupOf S) := by
          intro g s hs'
          have hm : (s : Y) ∈ Rad := hs'
          refine ⟨hS g s s.2, fun t ht => ?_⟩
          have h1 := hinv g (s : Y) (ψ g⁻¹ t)
          have h2 : ψ g (ψ g⁻¹ t) = t := by
            have := act_inv ψ g⁻¹ t
            rwa [inv_inv] at this
          rw [h2] at h1
          change c (ψ g s) t = 1
          rw [h1]
          exact hm.2 _ (hS _ t ht)
        have hR1 : 1 < Nat.card (Rad.subgroupOf S) := by
          refine Finite.one_lt_card_iff_nontrivial.mpr
            ((Subgroup.nontrivial_iff_ne_bot _).mpr fun e => hRbot ?_)
          rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hRS] at e
          exact e
        have hR8 : Nat.card (Rad.subgroupOf S) < 8 := by
          refine h8 ▸ lt_of_le_of_ne (Subgroup.card_le_card_group _) fun e => hRne ?_
          have := Subgroup.eq_top_of_card_eq _ e
          exact le_antisymm hRS (Subgroup.subgroupOf_eq_top.mp this)
        have hc2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Rad.subgroupOf S)
        rw [h8] at hc2
        have hQ8 : Nat.card (S ⧸ Rad.subgroupOf S) < 8 := by
          have h2 : 0 < Nat.card (S ⧸ Rad.subgroupOf S) := Nat.card_pos
          rw [hc2]
          exact lt_mul_of_one_lt_right h2 hR1
        have t1 : Triv (resAct (resAct ψ S hS) _ hRinv) H := by
          by_contra hc3
          have := low_le hH two (fun x => Subtype.ext (hSexp x.1)) _ hc3
          rw [low2] at this
          omega
        have t2 : Triv (quoAct (resAct ψ S hS) _ hRinv) H := by
          by_contra hc3
          have := low_le hH two (fun z => by
            induction z using QuotientGroup.induction_on with
            | _ z => rw [← QuotientGroup.mk_pow, hSexp, QuotientGroup.mk_one]) _ hc3
          rw [low2] at this
          omega
        refine glue hH two hSexp (resAct ψ S hS) (Rad.subgroupOf S) (fun h hh s hs' => ?_)
          (fun h hh y => ?_) h hh
        · exact congrArg Subtype.val (DFunLike.congr_fun (t1 h hh) ⟨s, hs'⟩)
        · have h3 : (QuotientGroup.mk (resAct ψ S hS h y) : S ⧸ Rad.subgroupOf S) =
              QuotientGroup.mk y := DFunLike.congr_fun (t2 h hh) (QuotientGroup.mk y)
          have h4 := (QuotientGroup.eq (s := Rad.subgroupOf S)).mp h3.symm
          rwa [mul_comm] at h4
    have eight : 8 ≤ Nat.card S → 8 ≤ Nat.card (Y ⧸ S) → Nat.card S = 8 := fun h1 h2 => by
      have h3 : Nat.card (Y ⧸ S) * Nat.card S = 64 := hcard.symm
      have h4 : 8 * Nat.card S ≤ 64 := h3 ▸ Nat.mul_le_mul_right _ h2
      omega
    have lows : ∀ H : Subgroup G, ⁅H, H⁆ = H → ¬ Triv (resAct ψ S hS) H → 8 ≤ Nat.card S :=
      fun H hH h => by
        have := low_le hH two hSexp _ h
        rwa [low2] at this
    have lowq : ∀ H : Subgroup G, ⁅H, H⁆ = H → ¬ Triv (quoAct ψ S hS) H →
        8 ≤ Nat.card (Y ⧸ S) := fun H hH h => by
      have := low_le hH two hQexp _ h
      rwa [low2] at this
    rcases onS with hSJ | hSK
    · have hQJ : ¬ Triv (quoAct ψ S hS) J := fun h => hJ (both J hP.perfJ hSJ h)
      have hQK := onQ.resolve_left hQJ
      have hSK : ¬ Triv (resAct ψ S hS) K := fun h => hK (both K hP.perfK h hQK)
      exact excl K hP.perfK (eight (lows K hP.perfK hSK) (lowq J hP.perfJ hQJ)) hQK hSK
    · have hQK : ¬ Triv (quoAct ψ S hS) K := fun h => hK (both K hP.perfK hSK h)
      have hQJ := onQ.resolve_right hQK
      have hSJ : ¬ Triv (resAct ψ S hS) J := fun h => hJ (both J hP.perfJ h hQJ)
      exact excl J hP.perfJ (eight (lows J hP.perfJ hSJ) (lowq K hP.perfK hQK)) hQJ hSJ
  -- the irreducible case
  have hK0 := h0 Y h64.le hY ψ hirr
  have hcomm : ∀ j ∈ J, ∀ k ∈ K, ∀ y, ψ j (ψ k y) = ψ k (ψ j y) := by
    intro j hj k hk y
    have h1 := hK0 _ (Subgroup.commutator_mem_commutator hj hk)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact DFunLike.congr_fun h1 y
  obtain ⟨M, hMJ, hMnt, k0, hk0, hdis⟩ := irreducible_split hP hs ψ hirr hK0 hJ hK
  let e : M × M →* Y := M.subtype.coprod ((ψ k0).toMonoidHom.comp M.subtype)
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_one e).mpr fun x hx => ?_
    change (x.1 : Y) * ψ k0 x.2 = 1 at hx
    have h1 : ψ k0 x.2 ∈ M.map (ψ k0).toMonoidHom ⊓ M :=
      ⟨⟨x.2, x.2.2, rfl⟩, by
        rw [eq_inv_of_mul_eq_one_right hx]
        exact M.inv_mem x.1.2⟩
    rw [hdis, Subgroup.mem_bot] at h1
    have h2 : (x.2 : Y) = 1 := (ψ k0).injective (h1.trans (map_one (ψ k0)).symm)
    rw [h1, mul_one] at hx
    exact Prod.ext (Subtype.ext hx) (Subtype.ext h2)
  -- `M` has order eight
  let φ : J →* MulAut M :=
    { toFun := fun j =>
        { toFun := fun m => ⟨ψ j m, hMJ j j.2 m m.2⟩
          invFun := fun m => ⟨ψ (j⁻¹ : J) m, hMJ _ (j⁻¹ : J).2 m m.2⟩
          left_inv := fun m => Subtype.ext (act_inv ψ j m)
          right_inv := fun m => Subtype.ext (by
            have := act_inv ψ ((j : G)⁻¹) (m : Y)
            rwa [inv_inv] at this)
          map_mul' := fun a b => Subtype.ext (map_mul (ψ j) (a : Y) b) }
      map_one' := MulEquiv.ext fun m => Subtype.ext (by
        change ψ ((1 : J) : G) (m : Y) = m
        rw [OneMemClass.coe_one, map_one, MulAut.one_apply])
      map_mul' := fun a b => MulEquiv.ext fun m => Subtype.ext (act_mul ψ (a : G) b m) }
  have hφ : ¬ ∀ j, φ j = 1 := fun h => hMnt fun j hj m hm =>
    congrArg Subtype.val (DFunLike.congr_fun (h ⟨j, hj⟩) ⟨m, hm⟩)
  have hMexp : ∀ m : M, m ^ 2 = 1 := fun m => Subtype.ext (hY m)
  have hM8 : 8 ≤ Nat.card M := by
    by_contra hc
    exact hφ fun j => perfect_small_action (perfect_type hP.perfJ) two hMexp
      (Or.inr ⟨by omega, by omega⟩) φ j
  have hee := Nat.card_le_card_of_injective e he
  rw [Nat.card_prod, h64] at hee
  have hMeq : Nat.card M = 8 := by
    refine le_antisymm ?_ hM8
    by_contra hc
    have : 9 * 9 ≤ Nat.card M * Nat.card M := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hesurj : Function.Surjective e :=
    (Nat.bijective_iff_injective_and_card e).mpr
      ⟨he, by rw [Nat.card_prod, hMeq, h64]⟩ |>.surjective
  -- the equivariant endomorphisms of `M` are `0` and `1`
  let E : Subring (AddMonoid.End (Additive M)) :=
    { carrier := {f | ∀ j : J, ∀ m : M, f (Additive.ofMul (φ j m)) =
        Additive.ofMul (φ j (f (Additive.ofMul m)).toMul)}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb j m => by
        change a (b (Additive.ofMul (φ j m))) = _
        rw [hb j m]
        exact ha j _
      zero_mem' := fun j m => by
        change (0 : Additive M) = Additive.ofMul (φ j 1)
        rw [map_one]
        rfl
      add_mem' := fun {a b} ha hb j m => by
        change a (Additive.ofMul (φ j m)) + b (Additive.ofMul (φ j m)) =
          Additive.ofMul (φ j ((a (Additive.ofMul m)).toMul * (b (Additive.ofMul m)).toMul))
        rw [ha j m, hb j m, map_mul]
        rfl
      neg_mem' := fun {a} ha j m => by
        change -a (Additive.ofMul (φ j m)) =
          Additive.ofMul (φ j ((a (Additive.ofMul m)).toMul)⁻¹)
        rw [ha j m, map_inv]
        rfl }
  have hirrM : ∀ N : Subgroup M, N ≠ ⊥ → (∀ j, ∀ n ∈ N, φ j n ∈ N) → N = ⊤ := by
    intro N hN hNJ
    by_contra htop
    have hNlt : Nat.card N < 8 := hMeq ▸ lt_of_le_of_ne (Subgroup.card_le_card_group N)
      fun h => htop (Subgroup.eq_top_of_card_eq N h)
    have hc2 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hMeq] at hc2
    have hN1 : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr
      ((Subgroup.nontrivial_iff_ne_bot N).mpr hN)
    have hQlt : Nat.card (M ⧸ N) < 8 := by
      have h2 : 0 < Nat.card (M ⧸ N) := Nat.card_pos
      rw [hc2]
      exact lt_mul_of_one_lt_right h2 hN1
    have hNinv : Inv φ N := hNJ
    have hJtop : ⁅(⊤ : Subgroup J), (⊤ : Subgroup J)⁆ = ⊤ := perfect_type hP.perfJ
    have t1 : Triv (resAct φ N hNinv) ⊤ := by
      by_contra hc3
      have := low_le hJtop two (fun x => Subtype.ext (hMexp x.1)) _ hc3
      rw [low2] at this
      omega
    have t2 : Triv (quoAct φ N hNinv) ⊤ := by
      by_contra hc3
      have := low_le hJtop two (fun z => by
        induction z using QuotientGroup.induction_on with
        | _ z => rw [← QuotientGroup.mk_pow, hMexp, QuotientGroup.mk_one]) _ hc3
      rw [low2] at this
      omega
    have : Triv φ ⊤ := by
      refine glue hJtop two hMexp φ N (fun j hj n hn => ?_) fun j hj y => ?_
      · exact congrArg Subtype.val (DFunLike.congr_fun (t1 j hj) ⟨n, hn⟩)
      · have h3 : (QuotientGroup.mk (φ j y) : M ⧸ N) = QuotientGroup.mk y :=
          DFunLike.congr_fun (t2 j hj) (QuotientGroup.mk y)
        have h4 := (QuotientGroup.eq (s := N)).mp h3.symm
        rwa [mul_comm] at h4
    exact hφ fun j => this j (Subgroup.mem_top j)
  have hinj : ∀ f : E, f ≠ 0 → Function.Injective (f.1 : Additive M → Additive M) := by
    intro f hf
    let N : Subgroup M :=
      { carrier := {m | f.1 (Additive.ofMul m) = 0}
        one_mem' := map_zero f.1
        mul_mem' := fun {a b} ha hb => by
          change f.1 (Additive.ofMul a + Additive.ofMul b) = 0
          rw [map_add, show f.1 (Additive.ofMul a) = 0 from ha,
            show f.1 (Additive.ofMul b) = 0 from hb, add_zero]
        inv_mem' := fun {a} ha => by
          change f.1 (-Additive.ofMul a) = 0
          rw [map_neg, show f.1 (Additive.ofMul a) = 0 from ha, neg_zero] }
    have hNbot : N = ⊥ := by
      by_contra hN
      have hNtop := hirrM N hN fun j n hn => by
        change f.1 (Additive.ofMul (φ j n)) = 0
        rw [f.2 j n, show f.1 (Additive.ofMul n) = 0 from hn]
        exact congrArg Additive.ofMul (map_one (φ j))
      apply hf
      refine Subtype.ext (AddMonoidHom.ext fun y => ?_)
      have : y.toMul ∈ N := hNtop ▸ Subgroup.mem_top _
      exact this
    refine (injective_iff_map_eq_zero f.1).mpr fun y hy => ?_
    have : y.toMul ∈ N := hy
    rw [hNbot, Subgroup.mem_bot] at this
    exact this
  have hMnt' : Nontrivial (Additive M) := by
    have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact this
  have : Finite E := Finite.of_injective (fun f : E => (f.1 : Additive M → Additive M))
    fun a b h => Subtype.ext (DFunLike.coe_injective h)
  have : Nontrivial E := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : Additive M)
    exact hy (DFunLike.congr_fun (congrArg Subtype.val h) y).symm
  have : NoZeroDivisors E := ⟨fun {a b} h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr (Subtype.ext (AddMonoidHom.ext fun y => hinj a ha ?_))
    change a.1 (b.1 y) = a.1 0
    rw [map_zero]
    exact DFunLike.congr_fun (congrArg Subtype.val h) y⟩
  have : IsDomain E := NoZeroDivisors.to_isDomain E
  have hfield := Finite.isDomain_to_isField E
  have hE2 : Nat.card E ≤ 2 := by
    let : Field E := hfield.toField
    have hpow := Module.natCard_eq_pow_finrank (K := E) (V := Additive M)
    rw [show Nat.card (Additive M) = 8 from hMeq] at hpow
    have h2 : 2 ≤ Nat.card E := Finite.one_lt_card
    have hle : Nat.card E ≤ 8 := by
      obtain ⟨y, hy⟩ := exists_ne (0 : Additive M)
      refine hMeq ▸ Nat.card_le_card_of_injective (fun f : E => (f.1 y).toMul) fun a b h => ?_
      by_contra hab
      have h1 : (a - b).1 y = (a - b).1 0 := by
        rw [map_zero]
        change a.1 y - b.1 y = 0
        exact sub_eq_zero.mpr h
      exact hy (hinj _ (sub_ne_zero.mpr hab) h1)
    have hne8 : Nat.card E ≠ 8 := by
      intro h8
      obtain ⟨y, hy⟩ := exists_ne (0 : Additive M)
      have hbij : Function.Bijective (fun f : E => f.1 y) := by
        refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun a b h => ?_, ?_⟩
        · by_contra hab
          have h1 : (a - b).1 y = (a - b).1 0 := by
            rw [map_zero]
            change a.1 y - b.1 y = 0
            exact sub_eq_zero.mpr h
          exact hy (hinj _ (sub_ne_zero.mpr hab) h1)
        · rw [h8]
          exact hMeq.symm
      have act : ∀ j : J, ∃ d : E, ∀ z, d.1 z = Additive.ofMul (φ j z.toMul) := by
        intro j
        obtain ⟨d, hd⟩ := hbij.2 (Additive.ofMul (φ j y.toMul))
        refine ⟨d, fun z => ?_⟩
        obtain ⟨f, rfl⟩ := hbij.2 z
        have h1 : d.1 (f.1 y) = f.1 (d.1 y) :=
          DFunLike.congr_fun (congrArg Subtype.val (hfield.mul_comm d f)) y
        change d.1 (f.1 y) = _
        rw [h1, show d.1 y = Additive.ofMul (φ j y.toMul) from hd]
        exact f.2 j y.toMul
      refine hφ fun j => hom_trivial_of_commute (perfect_type hP.perfJ) φ (fun a b => ?_) j
      obtain ⟨da, ha⟩ := act a
      obtain ⟨db, hb⟩ := act b
      refine MulEquiv.ext fun m => ?_
      have h1 : da.1 (db.1 (Additive.ofMul m)) = db.1 (da.1 (Additive.ofMul m)) :=
        DFunLike.congr_fun (congrArg Subtype.val (hfield.mul_comm da db)) _
      rw [hb, ha, ha, hb] at h1
      exact congrArg Additive.toMul h1
    by_contra hc
    have hf : Module.finrank E (Additive M) ≤ 1 := by
      by_contra h
      have h1 : Nat.card E ^ 2 ≤ Nat.card E ^ Module.finrank E (Additive M) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 3 ^ 2 ≤ Nat.card E ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h1 : Nat.card E ^ Module.finrank E (Additive M) ≤ Nat.card E ^ 1 :=
      Nat.pow_le_pow_right (by omega) hf
    rw [pow_one] at h1
    omega
  -- hence at most four equivariant maps from `M` to `Y`, and `K` fixes each
  let Hm := {f : M →* Y // ∀ j : J, ∀ m, f (φ j m) = ψ j (f m)}
  have hek : ∀ (j : J) (a b : M), e (φ j a, φ j b) = ψ j (e (a, b)) := by
    intro j a b
    change (ψ j a : Y) * ψ k0 (ψ j b) = ψ j ((a : Y) * ψ k0 b)
    rw [map_mul, hcomm j j.2 k0 hk0]
  let eq : M × M ≃* Y := MulEquiv.ofBijective e ⟨he, hesurj⟩
  have hHm : Nat.card Hm ≤ 4 := by
    have comp : ∀ (pr : M × M →* M), (∀ (j : J) (x : M × M),
        pr (φ j x.1, φ j x.2) = φ j (pr x)) → ∀ f : Hm,
        MonoidHom.toAdditive (pr.comp (eq.symm.toMonoidHom.comp f.1)) ∈ E := by
      intro pr hpr f j m
      refine congrArg Additive.ofMul ?_
      change pr (eq.symm (f.1 (φ j m))) = φ j (pr (eq.symm (f.1 m)))
      have h1 : eq.symm (f.1 (φ j m)) =
          (φ j (eq.symm (f.1 m)).1, φ j (eq.symm (f.1 m)).2) := by
        refine eq.symm_apply_eq.mpr ?_
        change f.1 (φ j m) = e (φ j (eq.symm (f.1 m)).1, φ j (eq.symm (f.1 m)).2)
        rw [hek, f.2 j m]
        exact congrArg (ψ j) (eq.apply_symm_apply (f.1 m)).symm
      rw [h1, hpr]
    let code : Hm → E × E := fun f =>
      (⟨_, comp (MonoidHom.fst M M) (fun _ _ => rfl) f⟩,
        ⟨_, comp (MonoidHom.snd M M) (fun _ _ => rfl) f⟩)
    have hcode : Function.Injective code := by
      intro f f' h
      refine Subtype.ext (MonoidHom.ext fun m => eq.symm.injective (Prod.ext ?_ ?_))
      · exact congrArg (fun z : E × E => (z.1.1 (Additive.ofMul m)).toMul) h
      · exact congrArg (fun z : E × E => (z.2.1 (Additive.ofMul m)).toMul) h
    refine (Nat.card_le_card_of_injective code hcode).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul hE2 hE2
  have : Finite Hm := Finite.of_injective (fun f : Hm => (f.1 : M → Y))
    fun a b h => Subtype.ext (DFunLike.coe_injective h)
  have push : ∀ (k : K) (f : Hm), ∀ j : J, ∀ m,
      (ψ k).toMonoidHom.comp f.1 (φ j m) = ψ j ((ψ k).toMonoidHom.comp f.1 m) := by
    intro k f j m
    change ψ k (f.1 (φ j m)) = ψ j (ψ k (f.1 m))
    rw [f.2 j m, hcomm j j.2 k k.2]
  let act : K →* Equiv.Perm Hm :=
    { toFun := fun k =>
        { toFun := fun f => ⟨_, push k f⟩
          invFun := fun f => ⟨_, push k⁻¹ f⟩
          left_inv := fun f => Subtype.ext (MonoidHom.ext fun m => act_inv ψ (k : G) (f.1 m))
          right_inv := fun f => Subtype.ext (MonoidHom.ext fun m => by
            have := act_inv ψ ((k : G)⁻¹) (f.1 m)
            rwa [inv_inv] at this) }
      map_one' := Equiv.ext fun f => Subtype.ext (MonoidHom.ext fun m => by
        change ψ ((1 : K) : G) (f.1 m) = f.1 m
        rw [OneMemClass.coe_one, map_one, MulAut.one_apply])
      map_mul' := fun a b => Equiv.ext fun f => Subtype.ext (MonoidHom.ext fun m =>
        act_mul ψ (a : G) b (f.1 m)) }
  have htriv : ∀ k, act k = 1 := fun k => perm_four hHm (perfect_type hP.perfK) act k
  have i1 : ∀ j : J, ∀ m, M.subtype (φ j m) = ψ j (M.subtype m) := fun _ _ => rfl
  have i2 : ∀ j : J, ∀ m, (ψ k0).toMonoidHom.comp M.subtype (φ j m) =
      ψ j ((ψ k0).toMonoidHom.comp M.subtype m) := fun j m => by
    change ψ k0 (ψ j m) = ψ j (ψ k0 m)
    rw [hcomm j j.2 k0 hk0]
  refine hK fun k hk => MulEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hesurj y
  have fix : ∀ f : Hm, ∀ m, ψ k (f.1 m) = f.1 m := fun f m =>
    DFunLike.congr_fun (congrArg Subtype.val
      (DFunLike.congr_fun (htriv ⟨k, hk⟩) f)) m
  change ψ k ((x.1 : Y) * ψ k0 x.2) = (x.1 : Y) * ψ k0 x.2
  rw [map_mul]
  exact congrArg₂ (· * ·) (fix ⟨_, i1⟩ x.1) (fix ⟨_, i2⟩ x.2)

/-- On a module of order `256` with a non-degenerate pairing which is not of exponent `2`, one of
`J` and `K` acts trivially on the elements of order dividing `2`. -/
theorem big_module {k : Type} [Field k] (hP : Pair J K) (hs : J ⊔ K = ⊤)
    (h256 : Nat.card Y = 256) (ψ : G →* MulAut Y) (c : Y → Y → kˣ)
    (hl : ∀ x x' y, c (x * x') y = c x y * c x' y) (hr : ∀ x y y', c x (y * y') = c x y * c x y')
    (halt : ∀ x, c x x = 1) (hnd : ∀ y, (∀ x, c x y = 1) → y = 1)
    (h0 : ∀ (Z : Type) [CommGroup Z] [Finite Z], Nat.card Z ≤ 64 → (∀ z : Z, z ^ 2 = 1) →
      ∀ φ : G →* MulAut Z, (∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) → Triv φ ⁅J, K⁆)
    (S : Subgroup Y) (hS : ∀ y, y ∈ S ↔ y ^ 2 = 1) (hSinv : Inv ψ S) (hne : S ≠ ⊤) :
    Triv (resAct ψ S hSinv) J ∨ Triv (resAct ψ S hSinv) K := by
  have two : Nat.Prime 2 := Nat.prime_two
  have hSexp : ∀ s : S, s ^ 2 = 1 := fun s => Subtype.ext ((hS s).mp s.2)
  have small : ∀ (Z : Type) [CommGroup Z] [Finite Z], Nat.card Z < 64 → (∀ z : Z, z ^ 2 = 1) →
      ∀ φ : G →* MulAut Z, Triv φ J ∨ Triv φ K := fun Z _ _ hlt hexp φ =>
    module_small hP hs two _ Z rfl (show Nat.card Z < 2 ^ (2 * low 2) from hlt) hexp
      (fun Z' _ _ hZ' => h0 Z' (hZ'.trans hlt.le)) φ
  let sq : Y →* Y := powMonoidHom 2
  have hker : sq.ker = S := by
    ext y
    rw [hS]
    rfl
  have hmul : Nat.card S * Nat.card sq.range = 256 := by
    rw [← hker, ← Subgroup.index_ker, Subgroup.card_mul_index, h256]
  obtain ⟨a, ha, haS⟩ := (Nat.dvd_prime_pow (m := 8) two).mp
    (show Nat.card S ∣ 2 ^ 8 from ⟨Nat.card sq.range, by rw [hmul]; norm_num⟩)
  have ha8 : a ≠ 8 := fun h => hne (Subgroup.eq_top_of_card_eq S (by rw [haS, h, h256]; norm_num))
  by_cases ha5 : a ≤ 5
  · refine small S ?_ hSexp _
    rw [haS]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right two_pos ha5) (by norm_num)
  by_cases ha7 : a = 7
  · -- the pairing kills this case
    exfalso
    have hr2 : Nat.card sq.range = 2 := by
      rw [haS, ha7] at hmul
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun y _ => h y)
    have hv2 : v ^ 2 ≠ 1 := fun h => hv ((hS v).mpr h)
    have one_left : ∀ y, c 1 y = 1 := fun y => by
      have h := hl 1 1 y
      rw [mul_one] at h
      exact left_eq_mul.mp h
    have hS1 : ∀ s ∈ S, c s (v ^ 2) = 1 := fun s hs' => by
      rw [pow_two, hr, ← hl, ← pow_two, (hS s).mp hs', one_left]
    refine hv2 (hnd _ fun x => ?_)
    by_cases hx : x ∈ S
    · exact hS1 x hx
    have hx2 : x ^ 2 = v ^ 2 := by
      obtain ⟨u, w, -, huw⟩ := Nat.card_eq_two_iff.mp hr2
      have mem : ∀ z : sq.range, z = u ∨ z = w := fun z => by
        have : z ∈ ({u, w} : Set sq.range) := huw ▸ Set.mem_univ z
        simpa using this
      by_contra h
      have h1 : (⟨x ^ 2, x, rfl⟩ : sq.range) ≠ 1 := fun e =>
        hx ((hS x).mpr (congrArg Subtype.val e))
      have h2 : (⟨v ^ 2, v, rfl⟩ : sq.range) ≠ 1 := fun e => hv2 (congrArg Subtype.val e)
      have h3 : (⟨x ^ 2, x, rfl⟩ : sq.range) ≠ ⟨v ^ 2, v, rfl⟩ := fun e =>
        h (congrArg Subtype.val e)
      rcases mem 1 with e1 | e1 <;> rcases mem ⟨x ^ 2, x, rfl⟩ with e2 | e2 <;>
        rcases mem ⟨v ^ 2, v, rfl⟩ with e3 | e3
      all_goals first
        | exact h1 (e2.trans e1.symm)
        | exact h2 (e3.trans e1.symm)
        | exact h3 (e2.trans e3.symm)
    have hs' : v⁻¹ * x ∈ S := (hS _).mpr (by
      rw [mul_pow, inv_pow, hx2, inv_mul_cancel])
    rw [show x = v * (v⁻¹ * x) from (mul_inv_cancel_left _ _).symm, hl, hS1 _ hs', mul_one,
      pow_two, hr, halt, mul_one]
  · -- filter by the squares of order `2`
    have ha6 : a = 6 := by omega
    have hr4 : Nat.card sq.range = 4 := by
      rw [haS, ha6] at hmul
      omega
    let T : Subgroup S := sq.range.subgroupOf S
    let φ := resAct ψ S hSinv
    have hTinv : Inv φ T := fun g t ht => by
      obtain ⟨y, hy⟩ := Subgroup.mem_subgroupOf.mp ht
      refine Subgroup.mem_subgroupOf.mpr ⟨ψ g y, ?_⟩
      change (ψ g y) ^ 2 = ψ g (t : Y)
      rw [← map_pow]
      exact congrArg (ψ g) hy
    have hT4 : Nat.card T ≤ 4 := by
      rw [← hr4]
      refine Nat.card_le_card_of_injective (fun t : T =>
        (⟨((t : S) : Y), Subgroup.mem_subgroupOf.mp t.2⟩ : sq.range)) fun x y e => ?_
      exact Subtype.ext (Subtype.ext (congrArg (fun z : sq.range => (z : Y)) e))
    have hTne : T ≠ ⊥ := by
      obtain ⟨w, hw⟩ : ∃ w : sq.range, w ≠ 1 := by
        by_contra h
        push Not at h
        have : Subsingleton sq.range := ⟨fun x y => (h x).trans (h y).symm⟩
        have := Finite.card_le_one_iff_subsingleton.mpr this
        omega
      have hw4 : (w : Y) ^ 4 = 1 := by
        have := pow_card_eq_one' (G := sq.range) (x := w)
        rw [hr4] at this
        exact congrArg Subtype.val this
      obtain ⟨z, hzr, hz2, hz1⟩ : ∃ z ∈ sq.range, z ^ 2 = 1 ∧ z ≠ 1 := by
        by_cases h : (w : Y) ^ 2 = 1
        · exact ⟨w, w.2, h, fun e => hw (Subtype.ext e)⟩
        · exact ⟨(w : Y) ^ 2, pow_mem w.2 2, by rw [← pow_mul]; exact hw4, h⟩
      intro hbot
      have : (⟨z, (hS z).mpr hz2⟩ : S) ∈ T := Subgroup.mem_subgroupOf.mpr hzr
      rw [hbot, Subgroup.mem_bot] at this
      exact hz1 (congrArg Subtype.val this)
    have hQlt : Nat.card (S ⧸ T) < 64 := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup T
      have h2 : 1 < Nat.card T := (Subgroup.one_lt_card_iff_ne_bot T).mpr hTne
      rw [haS, ha6] at h1
      by_contra h
      have h3 : 64 * 2 ≤ Nat.card (S ⧸ T) * Nat.card T := Nat.mul_le_mul (by omega) h2
      omega
    have hQexp : ∀ z : S ⧸ T, z ^ 2 = 1 := fun z => by
      induction z using QuotientGroup.induction_on with
      | _ z => rw [← QuotientGroup.mk_pow, hSexp, QuotientGroup.mk_one]
    have lift : ∀ A : Subgroup G, ⁅A, A⁆ = A → Triv (quoAct φ T hTinv) A → Triv φ A := by
      intro A hA htr
      refine glue hA two hSexp φ T (fun g hg t ht => ?_) fun g hg y => ?_
      · have h := aut_trivial_of_card_le (perfect_type hA) ((resAct φ T hTinv).comp A.subtype)
          (hT4.trans (by omega)) ⟨g, hg⟩
        exact congrArg Subtype.val (DFunLike.congr_fun h (⟨t, ht⟩ : T))
      · have h : (QuotientGroup.mk (φ g y) : S ⧸ T) = QuotientGroup.mk y :=
          DFunLike.congr_fun (htr g hg) (QuotientGroup.mk y)
        rw [mul_comm, ← QuotientGroup.eq]
        exact h.symm
    rcases small (S ⧸ T) hQlt hQexp (quoAct φ T hTinv) with h | h
    · exact Or.inl (lift J hP.perfJ h)
    · exact Or.inr (lift K hP.perfK h)

end Modules

/-! ## The induction -/

section Induction

variable {G : Type} [Group G] [Finite G] {J K : Subgroup G}

/-- On at most `24` points, a factor acting non-trivially is transitive. -/
theorem trans_of (hP : Pair J K) (hs : J ⊔ K = ⊤) {X : Type} [Finite X] (f : G →* Equiv.Perm X)
    (ht : Trans f) (hX : Nat.card X ≤ 24) (hJ : J.map f ≠ ⊥) : ∀ x y, ∃ j ∈ J, f j x = y := by
  intro x y
  have hJn : J.Normal := hP.normalJ hs
  by_contra hno
  have hno' : ¬ orbSetoid f J x y := hno
  have hcount := fun z => card_eq_blocks f ht J z
  have hsmall : ¬ Nat.card {z // orbSetoid f J x z} ≤ 4 := by
    intro h4
    apply hJ
    refine (Subgroup.map_eq_bot_iff J).mpr fun j hj => ?_
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun z => ?_)
    have hz : Nat.card {w // orbSetoid f J z w} ≤ 4 := by
      have : Nonempty (Quotient (orbSetoid f J)) := ⟨Quotient.mk _ x⟩
      have h0 : 0 < Nat.card (Quotient (orbSetoid f J)) := Nat.card_pos
      have := Nat.eq_of_mul_eq_mul_left h0 ((hcount x).symm.trans (hcount z))
      omega
    let g := subAct (f.comp J.subtype) (fun w => orbSetoid f J z w) fun a w hw =>
      Setoid.trans' _ hw ⟨a, a.2, rfl⟩
    have h := perm_four hz (perfect_type hP.perfJ) g ⟨j, hj⟩
    exact congrArg Subtype.val (DFunLike.congr_fun h ⟨z, Setoid.refl' _ z⟩)
  have hblocks : Nat.card (Quotient (orbSetoid f J)) ≤ 4 := by
    by_contra h
    have h1 : 5 * 5 ≤ Nat.card (Quotient (orbSetoid f J)) *
        Nat.card {z // orbSetoid f J x z} := Nat.mul_le_mul (by omega) (by omega)
    rw [← hcount x] at h1
    omega
  let b := blockAct f J
  have hKb : K ≤ b.ker := fun k hk => MonoidHom.mem_ker.mpr
    (perm_four hblocks (perfect_type hP.perfK) (b.comp K.subtype) ⟨k, hk⟩)
  have hJb : J ≤ b.ker := fun j hj => MonoidHom.mem_ker.mpr (Equiv.ext fun q => by
    induction q using Quotient.inductionOn with
    | _ z =>
      change Quotient.mk (orbSetoid f J) (f j z) = Quotient.mk _ z
      exact Quotient.sound ⟨j⁻¹, J.inv_mem hj, apply_inv_apply f j z⟩)
  have htop : (⊤ : Subgroup G) ≤ b.ker := hs ▸ sup_le hJb hKb
  obtain ⟨g, hg⟩ := ht x y
  have h1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp (htop (Subgroup.mem_top g)))
    (Quotient.mk (orbSetoid f J) x)
  have h2 : Quotient.mk (orbSetoid f J) y = Quotient.mk _ x := hg ▸ h1
  exact hno' (Setoid.symm' _ (Quotient.exact h2))

/-- Two factors commuting on at most `24` points do not both act non-trivially, when their join is
transitive. -/
theorem one_side (hP : Pair J K) (hs : J ⊔ K = ⊤) {X : Type} [Finite X] (f : G →* Equiv.Perm X)
    (ht : Trans f) (hX : Nat.card X ≤ 24) (hc : (⁅J, K⁆ : Subgroup G).map f = ⊥) :
    J.map f = ⊥ ∨ K.map f = ⊥ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨hJ, hK⟩ := h
  have hJt := trans_of hP hs f ht hX hJ
  have hcomm : ∀ j ∈ J, ∀ k ∈ K, ∀ x, f j (f k x) = f k (f j x) := by
    intro j hj k hk x
    have h1 : f ⁅j, k⁆ = 1 := by
      have : f ⁅j, k⁆ ∈ (⁅J, K⁆ : Subgroup G).map f :=
        Subgroup.mem_map_of_mem f (Subgroup.commutator_mem_commutator hj hk)
      rwa [hc, Subgroup.mem_bot] at this
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact DFunLike.congr_fun h1 x
  have hKcard : Nat.card (K.map f) ≤ 32 := by
    by_cases hX0 : Nonempty X
    · obtain ⟨x0⟩ := hX0
      refine (Nat.card_le_card_of_injective (fun s : K.map f => s.1 x0) fun a b hab => ?_).trans
        (by omega)
      obtain ⟨a, k, hk, rfl⟩ := a
      obtain ⟨b, k', hk', rfl⟩ := b
      refine Subtype.ext (Equiv.ext fun y => ?_)
      obtain ⟨j, hj, rfl⟩ := hJt x0 y
      change f k (f j x0) = f k' (f j x0)
      rw [← hcomm j hj k hk, ← hcomm j hj k' hk']
      exact congrArg (f j) hab
    · refine absurd ((Subgroup.map_eq_bot_iff K).mpr fun k _ => ?_) hK
      exact MonoidHom.mem_ker.mpr (Equiv.ext fun x => absurd ⟨x⟩ hX0)
  apply hK
  refine eq_bot_iff.mpr fun s hs' => Subgroup.mem_bot.mpr ?_
  exact congrArg Subtype.val
    (trivial_of_card_le (perfect_type (hP.map f).perfK) hKcard ⟨s, hs'⟩)

/-- The representation of the quotient by the kernel. -/
def faithfulQuot {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]
    (ρ : Representation k H V) : Representation k (H ⧸ MonoidHom.ker ρ) V :=
  QuotientGroup.lift (MonoidHom.ker ρ) ρ le_rfl

theorem faithfulQuot_injective {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]
    (ρ : Representation k H V) : Function.Injective (faithfulQuot ρ) := by
  intro a b
  induction a using QuotientGroup.induction_on with
  | _ x =>
    induction b using QuotientGroup.induction_on with
    | _ y =>
      intro h
      change ρ x = ρ y at h
      refine QuotientGroup.eq.mpr (MonoidHom.mem_ker.mpr ?_)
      rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]

/-- The helper without faithfulness. -/
theorem tiny' {k V H : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Group H] [Finite H]
    (hH : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) {p r : ℕ} [CharP k p] [Fact r.Prime]
    (hrp : r ≠ p) (hdim : finrank k V ≤ 4)
    (hcond : ∀ m, 1 ≤ m → r ^ m ≤ finrank k V → m = 1 ∧ r ≤ 3)
    (ρ : Representation k H V) (R : Subgroup H) [R.Normal] (hR : IsPGroup r R) :
    ∀ g : H, ∀ a ∈ R, ρ ⁅g, a⁆ = 1 := by
  intro g a ha
  let π := QuotientGroup.mk' (MonoidHom.ker ρ)
  have : (R.map π).Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  have hQ : ⁅(⊤ : Subgroup (H ⧸ MonoidHom.ker ρ)), (⊤ : Subgroup (H ⧸ MonoidHom.ker ρ))⁆ =
      ⊤ := by
    have h := congrArg (Subgroup.map π) hH
    rwa [Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  have h := tiny hQ hrp hdim hcond (faithfulQuot ρ) (faithfulQuot_injective ρ) (R.map π)
    (hR.map π)
  have h1 : ⁅π g, π a⁆ ∈ (⊥ : Subgroup (H ⧸ MonoidHom.ker ρ)) :=
    h ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_map_of_mem π ha)
  rw [Subgroup.mem_bot, ← map_commutatorElement] at h1
  have h2 := congrArg (faithfulQuot ρ) h1
  rw [map_one] at h2
  exact h2

/-- A linear representation over the prime field of characteristic `r`, from the statement over an
algebraically closed field. -/
theorem core_prime_field {r n : ℕ} [Fact r.Prime] (hrec : ∀ n' ≤ n, Core n' r) {A : Type}
    [AddCommGroup A] [Module (ZMod r) A] [_root_.Finite A] (hcard : Nat.card A ≤ r ^ n)
    (hP : Pair J K) (f : G → (A →ₗ[ZMod r] A)) (f1 : f 1 = LinearMap.id)
    (fm : ∀ a b, f (a * b) = (f a).comp (f b)) :
    ∀ g ∈ ⁅J, K⁆, (orderOf g).Coprime r → f g = LinearMap.id := by
  intro g hg hcop
  have hr : r.Prime := Fact.out
  let lin : G →* Module.End (ZMod r) A :=
    { toFun := f
      map_one' := f1
      map_mul' := fm }
  change lin g = 1
  have : Module.Finite (ZMod r) A := Module.Finite.of_finite
  have := Fintype.ofFinite A
  have hpow : Nat.card A = r ^ Module.finrank (ZMod r) A := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r), ZMod.card]
  have hfin : Module.finrank (ZMod r) A ≤ n :=
    (Nat.pow_le_pow_iff_right hr.one_lt).mp (le_trans (le_of_eq hpow.symm) hcard)
  let b := Module.finBasis (ZMod r) A
  let F := AlgebraicClosure (ZMod r)
  let ext := (algebraMap (ZMod r) F).mapMatrix (m := Fin (Module.finrank (ZMod r) A))
  let ρ : Representation F G (Fin (Module.finrank (ZMod r) A) → F) :=
    (Matrix.toLinAlgEquiv' (R := F) (n := Fin (Module.finrank (ZMod r) A))).toAlgHom.toRingHom
      |>.toMonoidHom.comp (ext.toMonoidHom.comp
        ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp lin))
  have h := hrec _ hfin F G J K hP (Fin (Module.finrank (ZMod r) A) → F)
    (Module.finrank_fin_fun F) ρ g hg hcop
  have h1 : ext (LinearMap.toMatrixAlgEquiv b (lin g)) = 1 :=
    Matrix.toLinAlgEquiv'.injective (h.trans (map_one Matrix.toLinAlgEquiv').symm)
  have h2 : LinearMap.toMatrixAlgEquiv b (lin g) = 1 := by
    have inj : Function.Injective ext := fun x y e => Matrix.ext fun i j =>
      (algebraMap (ZMod r) F).injective (congrFun (congrFun e i) j)
    exact inj (h1.trans (map_one ext).symm)
  exact (LinearMap.toMatrixAlgEquiv b).injective (h2.trans (map_one _).symm)

/-- Elements of `[J, K]` of order prime to `r` act trivially on a small module of exponent `r`. -/
theorem odd_trivial (hP : Pair J K) {r n : ℕ} (hr : r.Prime) (hrec : ∀ n' ≤ n, Core n' r)
    {Z : Type} [CommGroup Z] [Finite Z] (hcard : Nat.card Z ≤ r ^ n) (hZ : ∀ z : Z, z ^ r = 1)
    (φ : G →* MulAut Z) : ∀ g ∈ ⁅J, K⁆, (orderOf g).Coprime r → φ g = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  letI : Module (ZMod r) (Additive Z) := AddCommGroup.zmodModule fun z => hZ z.toMul
  intro g hg hcop
  let lin : G → (Additive Z →ₗ[ZMod r] Additive Z) := fun g =>
    (MonoidHom.toAdditive (φ g).toMonoidHom).toZModLinearMap r
  have lin1 : lin 1 = LinearMap.id := LinearMap.ext fun z => by
    change Additive.ofMul (φ 1 z.toMul) = z
    rw [map_one]
    rfl
  have linm : ∀ a b, lin (a * b) = (lin a).comp (lin b) := fun a b => LinearMap.ext fun z => by
    change Additive.ofMul (φ (a * b) z.toMul) = Additive.ofMul (φ a (φ b z.toMul))
    rw [act_mul]
  have hA : _root_.Finite (Additive Z) := _root_.Finite.of_equiv Z Additive.ofMul
  have h := core_prime_field hrec (A := Additive Z) hcard hP lin lin1 linm g hg hcop
  refine MulEquiv.ext fun z => ?_
  exact congrArg Additive.toMul (LinearMap.congr_fun h (Additive.ofMul z))

/-- Irreducible modules in a small characteristic, from the statement in a smaller dimension. -/
theorem triv_of_core (hP : Pair J K) (hs : J ⊔ K = ⊤) {r n : ℕ} (hr : r.Prime)
    (hrec : ∀ n' ≤ n, Core n' r) {Z : Type} [CommGroup Z] [Finite Z]
    (hcard : Nat.card Z ≤ r ^ n) (hZ : ∀ z : Z, z ^ r = 1) (φ : G →* MulAut Z)
    (hirr : ∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) : Triv φ ⁅J, K⁆ := by
  have : Fact r.Prime := ⟨hr⟩
  have hJn : J.Normal := hP.normalJ hs
  have hKn : K.Normal := hP.symm.normalJ (by rwa [sup_comm])
  have hco : ∀ g ∈ ⁅J, K⁆, (orderOf g).Coprime r → φ g = 1 :=
    odd_trivial hP hr hrec hcard hZ φ
  by_cases hZ1 : ∀ z : Z, z = 1
  · exact fun g _ => MulEquiv.ext fun z => by rw [hZ1 z, map_one, map_one]
  push Not at hZ1
  obtain ⟨z0, hz0⟩ := hZ1
  let Q := (⁅J, K⁆ : Subgroup G).map φ
  have hQ : IsPGroup r Q := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨a, m, hm, hom⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' r hr.ne_one
    refine ⟨a, Subtype.ext ?_⟩
    change φ g ^ r ^ a = 1
    rw [← map_pow]
    refine hco _ (pow_mem hg _) ?_
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hr.ne_zero) (hom ▸ dvd_mul_right _ _), hom,
      Nat.mul_div_cancel_left _ (pow_pos hr.pos a)]
    exact (hr.coprime_iff_not_dvd.mpr hm).symm
  have : Finite Q := Subgroup.instFiniteSubtypeMem Q
  let act : Q →* Function.End (Additive Z) :=
    { toFun := fun q z => Additive.ofMul (q.1 z.toMul)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨w, hw0, hw⟩ := exists_fixed_ne_zero hQ act
    (fun q u v => congrArg Additive.ofMul (map_mul q.1 u.toMul v.toMul))
    (fun z => hZ z.toMul) (Additive.ofMul z0) hz0
  let Fx : Subgroup Z :=
    { carrier := {z | ∀ g ∈ ⁅J, K⁆, φ g z = z}
      one_mem' := fun g _ => map_one _
      mul_mem' := fun {a b} ha hb g hg => by rw [map_mul, ha g hg, hb g hg]
      inv_mem' := fun {a} ha g hg => by rw [map_inv, ha g hg] }
  have hFinv : Inv φ Fx := by
    intro g z hz h hh
    have h1 : g⁻¹ * h * g ∈ ⁅J, K⁆ := by
      have := (inferInstance : (⁅J, K⁆ : Subgroup G).Normal).conj_mem h hh g⁻¹
      rwa [inv_inv] at this
    have e : h * g = g * (g⁻¹ * h * g) := by group
    rw [← act_mul, e, act_mul, hz _ h1]
  have hFne : Fx ≠ ⊥ := by
    intro e
    have : w.toMul ∈ Fx := fun g hg =>
      congrArg Additive.toMul (hw ⟨φ g, Subgroup.mem_map_of_mem φ hg⟩)
    rw [e, Subgroup.mem_bot] at this
    exact hw0 this
  have htop := (hirr Fx hFinv).resolve_left hFne
  exact fun g hg => MulEquiv.ext fun z => (show z ∈ Fx from htop ▸ Subgroup.mem_top z) g hg

/-- A central element acts by a scalar in an irreducible representation. -/
theorem central_scalar {k V H : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] [Group H] (ρ : Representation k H V)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) (z : H)
    (hz : z ∈ Subgroup.center H) : ∃ c : k, ρ z = c • (1 : Module.End k V) := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ρ z)
  obtain ⟨u, hu, hu0⟩ := ha.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hu
  let W : Submodule k V := LinearMap.ker (ρ z - a • LinearMap.id)
  have hW : ∀ v, v ∈ W ↔ ρ z v = a • v := fun v => by simp [W, sub_eq_zero]
  have hinv : ∀ g, ∀ v ∈ W, ρ g v ∈ W := fun g v hv => by
    rw [hW] at hv ⊢
    have e : ρ z (ρ g v) = ρ g (ρ z v) := by
      change (ρ z * ρ g) v = (ρ g * ρ z) v
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hz g).symm]
    rw [e, hv, map_smul]
  have htop : W = ⊤ := (hirr W hinv).resolve_left fun h => hu0 (by
    have := (hW u).mpr hu
    rwa [h, Submodule.mem_bot] at this)
  exact ⟨a, LinearMap.ext fun v => (hW v).mp (htop ▸ Submodule.mem_top)⟩

/-- The dimensions in which abelian normal subgroups of `[J, K]` are central. -/
def Wide (d p : ℕ) : Prop := d ≤ 19 ∨ (p = 2 ∧ d ≤ 24)

/-- A normal `p`-subgroup is trivial in a faithful irreducible representation. -/
theorem normal_pgroup_eq_bot {k V H : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [AddCommGroup V] [Module k V] [Group H] [Finite H] (ρ : Representation k H V)
    (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (P : Subgroup H) [P.Normal] (hP : IsPGroup p P) : P = ⊥ :=
  eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr
    (hρ ((normal_pgroup_trivial ρ hirr P hP g hg).trans (map_one ρ).symm))

/-- In a faithful irreducible representation with `[J, K]` non-trivial, abelian normal subgroups
are central. -/
theorem central_abelian {d p : ℕ} (hp : p.Prime) (ha : Wide d p) {k V : Type} [Field k]
    [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hP : Pair J K) (hs : J ⊔ K = ⊤) (hd : finrank k V = d) (ρ : Representation k G V)
    (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hne : ⁅J, K⁆ ≠ ⊥) (B : Subgroup G) (hBn : B.Normal)
    (hBab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) : B ≤ Subgroup.center G := by
  have : Fact p.Prime := ⟨hp⟩
  have hJn : J.Normal := hP.normalJ hs
  have hKn : K.Normal := hP.symm.normalJ (by rwa [sup_comm])
  have hVnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hne (eq_bot_iff.mpr fun g _ => Subgroup.mem_bot.mpr (hρ ?_))
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  have hOp : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥ := fun P _ hPp =>
    normal_pgroup_eq_bot ρ hρ hirr P hPp
  by_contra hBc
  · have hBcard : (Nat.card B : k) ≠ 0 := by
      intro h
      have hdvd := (CharP.cast_eq_zero_iff k p _).mp h
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
      let P : Subgroup G :=
        { carrier := {b | b ∈ B ∧ b ^ p = 1}
          one_mem' := ⟨one_mem _, one_pow _⟩
          mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
            rw [Commute.mul_pow (hBab a ha.1 b hb.1), ha.2, hb.2, one_mul]⟩
          inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
      have hPn : P.Normal := ⟨fun b hb g => ⟨hBn.conj_mem b hb.1 g, by
        rw [conj_pow, hb.2, mul_one, mul_inv_cancel]⟩⟩
      have hPp : IsPGroup p P := fun b => ⟨1, Subtype.ext (by
        change (b : G) ^ p ^ 1 = 1
        rw [pow_one]
        exact b.2.2)⟩
      have hxP : (x : G) ∈ P := ⟨x.2, by
        have := congrArg Subtype.val (pow_orderOf_eq_one x)
        rwa [hx] at this⟩
      rw [hOp P hPn hPp, Subgroup.mem_bot] at hxP
      have : x = 1 := Subtype.ext hxP
      rw [this, orderOf_one] at hx
      exact hp.one_lt.ne hx
    obtain ⟨X, hX, E, f, htop, hEne, hsc, hmove, -, hsum, hind⟩ := eig_system ρ B hBab hBcard
    have := Fintype.ofFinite X
    have ht : Trans f := by
      intro x y
      by_contra hxy
      let s : Set X := {z | ∃ g, f g x = z}
      let W : Submodule k V := ⨆ z ∈ s, E z
      have hWinv : ∀ g, ∀ v ∈ W, ρ g v ∈ W := by
        intro g v hv
        have : W ≤ W.comap (ρ g) := by
          refine iSup₂_le fun z hz u hu => ?_
          have hz' : f g z ∈ s := by
            obtain ⟨h, rfl⟩ := hz
            exact ⟨g * h, by rw [map_mul]; rfl⟩
          exact (le_iSup₂ (f := fun z (_ : z ∈ s) => E z) (f g z) hz') (hmove g z u hu)
        exact this hv
      have hxs : x ∈ s := ⟨1, by rw [map_one]; rfl⟩
      have hWne : W ≠ ⊥ := fun h => hEne x (le_bot_iff.mp
        (h ▸ le_iSup₂ (f := fun z (_ : z ∈ s) => E z) x hxs))
      have hWtop := (hirr W hWinv).resolve_left hWne
      refine hind s y hxy ?_
      change E y ≤ W
      rw [hWtop]
      exact le_top
    have hdim : ∀ x y, finrank k (E x) ≤ finrank k (E y) := by
      intro x y
      obtain ⟨g, rfl⟩ := ht x y
      let φ : E x →ₗ[k] E (f g x) := (ρ g).restrict (hmove g x)
      refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun a b h => Subtype.ext ?_
      have h1 : ρ g (a : V) = ρ g (b : V) := congrArg Subtype.val h
      have h2 := congrArg (ρ g⁻¹) h1
      change (ρ g⁻¹ * ρ g) (a : V) = (ρ g⁻¹ * ρ g) (b : V) at h2
      rw [← map_mul, inv_mul_cancel, map_one] at h2
      exact h2
    have hXne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [iSup_of_empty] at htop
      exact bot_ne_top htop
    obtain ⟨x0⟩ := hXne
    have he : 1 ≤ finrank k (E x0) := Submodule.one_le_finrank_iff.mpr (hEne x0)
    have hte : Nat.card X * finrank k (E x0) ≤ d := by
      rw [finsum_eq_sum_of_fintype, hd] at hsum
      refine le_trans ?_ hsum
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hdim x0 x
    have hd24 : d ≤ 24 := by
      rcases ha with h | h
      · omega
      · exact h.2
    have hX24 : Nat.card X ≤ 24 :=
      (Nat.le_mul_of_pos_right _ he).trans (hte.trans hd24)
    have hX2 : 2 ≤ Nat.card X := by
      by_contra h
      apply hBc
      have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hE : E x0 = ⊤ := top_le_iff.mp (htop ▸ iSup_le fun x =>
        (Subsingleton.elim x x0 ▸ le_rfl))
      intro b hb
      obtain ⟨c, hc⟩ := hsc x0 b hb
      refine Subgroup.mem_center_iff.mpr fun g => hρ (LinearMap.ext fun v => ?_)
      rw [map_mul, map_mul]
      change ρ g (ρ b v) = ρ b (ρ g v)
      rw [hc v (hE ▸ Submodule.mem_top), hc (ρ g v) (hE ▸ Submodule.mem_top), map_smul]
    have hcX := bound39 _ (hX24.trans (by omega)) G J K hP X rfl f
    -- one factor is trivial on the eigenspaces
    have side : ∀ A B : Subgroup G, Pair A B → A ⊔ B = ⊤ → ⁅A, B⁆ = ⁅J, K⁆ → B.map f = ⊥ →
        False := by
      intro A B hAB hABs hABc hB
      have hAn : A.Normal := hAB.normalJ hABs
      have hBn' : B.Normal := hAB.symm.normalJ (by rwa [sup_comm])
      have hBf : ∀ b ∈ B, f b = 1 := fun b hb => by
        have : f b ∈ B.map f := Subgroup.mem_map_of_mem f hb
        rwa [hB, Subgroup.mem_bot] at this
      have hX5 : 5 ≤ Nat.card X := by
        by_contra h
        have hAf : ∀ a ∈ A, f a = 1 := fun a haA =>
          perm_four (by omega) (perfect_type hAB.perfJ) (f.comp A.subtype) ⟨a, haA⟩
        have hall : (⊤ : Subgroup G) ≤ f.ker := hABs ▸ sup_le
          (fun a haA => MonoidHom.mem_ker.mpr (hAf a haA))
          fun b hb => MonoidHom.mem_ker.mpr (hBf b hb)
        have : Subsingleton X := ⟨fun x y => by
          obtain ⟨g, hg⟩ := ht x y
          rw [MonoidHom.mem_ker.mp (hall (Subgroup.mem_top g))] at hg
          exact hg⟩
        have := Finite.card_le_one_iff_subsingleton.mpr this
        omega
      have h5e : 5 * finrank k (E x0) ≤ d :=
        (Nat.mul_le_mul_right _ hX5).trans hte
      have cent : ∀ (q : ℕ) (R : Subgroup G), q.Prime → R.Normal → IsPGroup q R → R ≤ ⁅J, K⁆ →
          ⁅B, R⁆ = ⊥ := by
        intro q R hq hRn hRq hRle
        by_cases hqp : q = p
        · rw [hOp R hRn (hqp ▸ hRq), Subgroup.commutator_bot_right]
        have : Fact q.Prime := ⟨hq⟩
        have hRB : R ≤ B := hRle.trans (hABc ▸ Subgroup.commutator_le_right A B)
        have key : ∀ b ∈ B, ∀ r ∈ R, ∀ x, ∀ v ∈ E x, ρ ⁅b, r⁆ v = v := by
          intro b hb r hr x v hv
          have hfix : ∀ b : B, ∀ u ∈ E x, ρ (b : G) u ∈ E x := fun b u hu => by
            have h := hmove b x u hu
            rwa [hBf b b.2] at h
          let σ : Representation k B (E x) :=
            { toFun := fun b => (ρ (b : G)).restrict (hfix b)
              map_one' := LinearMap.ext fun u => Subtype.ext (by
                change ρ ((1 : B) : G) (u : V) = u
                rw [OneMemClass.coe_one, map_one]
                rfl)
              map_mul' := fun a b => LinearMap.ext fun u => Subtype.ext (by
                change ρ ((a * b : B) : G) (u : V) = ρ a (ρ b u)
                rw [MulMemClass.coe_mul, map_mul]
                rfl) }
          have hle : finrank k (E x) ≤ finrank k (E x0) := hdim x x0
          have hdim4 : finrank k (E x) ≤ 4 := by omega
          have hcond : ∀ m, 1 ≤ m → q ^ m ≤ finrank k (E x) → m = 1 ∧ q ≤ 3 := by
            intro m hm hqm
            have h2q := hq.two_le
            have hqle : q ≤ q ^ m := Nat.le_self_pow (by omega) q
            have hm2 : 2 ≤ m → 4 ≤ q ^ m := fun h =>
              le_trans (Nat.pow_le_pow_left h2q 2) (Nat.pow_le_pow_right (by omega) h)
            rcases ha with h | ⟨hp2, h⟩
            · have : q ^ m ≤ 3 := by omega
              refine ⟨?_, by omega⟩
              by_contra hm1
              have := hm2 (by omega)
              omega
            · have h4 : q ^ m ≤ 4 := hqm.trans hdim4
              have hq3 : 3 ≤ q := by omega
              refine ⟨?_, ?_⟩
              · by_contra hm1
                have h9 : 3 ^ 2 ≤ q ^ m := le_trans (Nat.pow_le_pow_left hq3 2)
                  (Nat.pow_le_pow_right (by omega) (by omega))
                omega
              · have : q ≠ 4 := fun h => by
                  rw [h] at hq
                  exact absurd hq (by decide)
                omega
          have : (R.subgroupOf B).Normal := hRn.subgroupOf B
          have hRB' : IsPGroup q (R.subgroupOf B) :=
            hRq.comap_of_injective B.subtype B.subtype_injective
          have h := tiny' (perfect_type hAB.perfK) hqp hdim4 hcond σ (R.subgroupOf B) hRB'
            ⟨b, hb⟩ ⟨r, hRB hr⟩ (Subgroup.mem_subgroupOf.mpr hr)
          exact congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩)
        refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun b hb r hr => ?_)
        refine Subgroup.mem_bot.mpr (hρ ?_)
        have h2 : (⊤ : Submodule k V) ≤ LinearMap.ker (ρ ⁅b, r⁆ - LinearMap.id) :=
          htop ▸ iSup_le fun x v hv => by
            change ρ ⁅b, r⁆ v - v = 0
            rw [key b hb r hr x v hv, sub_self]
        rw [map_one]
        exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_le_iff.mp h2))
      have hK0B : (⁅J, K⁆ : Subgroup G) ≤ B := hABc ▸ Subgroup.commutator_le_right A B
      have hab := abelian_of_primePower_central (⁅J, K⁆ : Subgroup G) hP.solv
        fun q R hq hRn hRq hRle => eq_bot_iff.mpr
          ((Subgroup.commutator_mono hK0B le_rfl).trans (cent q R hq hRn hRq hRle).le)
      -- so `B` centralizes the Sylow subgroups of `[J, K]`, hence all of it
      let K0 : Subgroup G := ⁅J, K⁆
      let H := (Subgroup.centralizer (B : Set G)).subgroupOf K0
      have hH : H = ⊤ := by
        refine Subgroup.index_eq_one.mp (Nat.eq_one_iff_not_exists_prime_dvd.mpr fun q hq hdv => ?_)
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨S⟩ : Nonempty (Sylow q K0) := inferInstance
        have hSn : (S : Subgroup K0).Normal := ⟨fun x hx g => by
          have : g * x * g⁻¹ = x := by
            rw [show g * x = x * g from Subtype.ext (hab g g.2 x x.2), mul_inv_cancel_right]
          rwa [this]⟩
        have : (S : Subgroup K0).Characteristic := S.characteristic_of_normal hSn
        have hSG : ((S : Subgroup K0).map K0.subtype).Normal := inferInstance
        have h := cent q _ hq hSG (S.isPGroup'.map K0.subtype) (Subgroup.map_subtype_le _)
        have hle : (S : Subgroup K0) ≤ H := fun x hx => by
          refine Subgroup.mem_subgroupOf.mpr (Subgroup.mem_centralizer_iff.mpr fun b hb => ?_)
          have h1 : ⁅b, (x : G)⁆ ∈ (⊥ : Subgroup G) := h ▸ Subgroup.commutator_mem_commutator hb
            (Subgroup.mem_map_of_mem K0.subtype hx)
          exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
        exact S.not_dvd_index (hdv.trans (Subgroup.index_dvd_of_le hle))
      have h3 : ⁅⁅B, A⁆, B⁆ = ⊥ := by
        rw [Subgroup.commutator_comm B A, hABc]
        refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun x hx b hb => ?_)
        have : (⟨x, hx⟩ : K0) ∈ H := hH ▸ Subgroup.mem_top _
        have h1 := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp this) b hb
        exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr h1.symm)
      have h4 := comm_eq_bot_of_perfect hAB.perfK h3
      apply hne
      rw [← hABc, Subgroup.commutator_comm]
      exact h4
    rcases one_side hP hs f ht hX24 hcX with h | h
    · exact side K J hP.symm (by rwa [sup_comm]) (Subgroup.commutator_comm K J) h
    · exact side J K hP hs rfl h
/-- Conjugation on the central quotient of a normal subgroup. -/
def conjQ (R : Subgroup G) [R.Normal] : G →* MulAut (R ⧸ Subgroup.center R) where
  toFun g := QuotientGroup.congr _ _ (MulAut.conjNormal (H := R) g)
    (Subgroup.characteristic_iff_map_eq.mp inferInstance (MulAut.conjNormal (H := R) g))
  map_one' := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z =>
      change QuotientGroup.mk (MulAut.conjNormal (H := R) 1 z) = QuotientGroup.mk z
      rw [map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z =>
      change QuotientGroup.mk (MulAut.conjNormal (H := R) (a * b) z) = QuotientGroup.mk
        (MulAut.conjNormal (H := R) a (MulAut.conjNormal (H := R) b z))
      rw [map_mul, MulAut.mul_apply]

/-- The one case in which a `2`-subgroup of `[J, K]` need not be centralized by it. -/
def Exceptional (p : ℕ) {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (R : Subgroup G) : Prop :=
  IsPGroup 2 R ∧ p ≠ 2 ∧ ⁅R, R⁆ ≤ Subgroup.center G ∧
    (Subgroup.center R).map R.subtype ≤ Subgroup.center G ∧
    (∀ x : R, x ^ 2 ∈ Subgroup.center R) ∧ Nat.card (R ⧸ Subgroup.center R) = 256 ∧
    ∃ U : Submodule k V, finrank k U = 16 ∧ (∀ h : R, ∀ v ∈ U, ρ (h : G) v ∈ U) ∧
      ∀ U' ≤ U, U' ≠ ⊥ → (∀ h : R, ∀ v ∈ U', ρ (h : G) v ∈ U') → U' = U

/-- In dimensions up to `19`, or up to `24` in characteristic `2`, a normal subgroup of
prime-power order inside `[J, K]` is centralized by it, with one exception. -/
theorem prime_step {d p : ℕ} (hp : p.Prime) (ha : Wide d p)
    (hrec : ∀ n r, r.Prime → n ≤ 6 → (n < d ∨ (n = d ∧ r = 2 ∧ p ≠ 2)) → Core n r)
    {k V : Type} [Field k] [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hP : Pair J K) (hs : J ⊔ K = ⊤) (hd : finrank k V = d)
    (ρ : Representation k G V) (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hne : ⁅J, K⁆ ≠ ⊥) (q : ℕ) (R : Subgroup G) (hq : q.Prime) (hRn : R.Normal)
    (hRq : IsPGroup q R) (hRle : R ≤ ⁅J, K⁆) :
    ⁅(⁅J, K⁆ : Subgroup G), R⁆ = ⊥ ∨ Exceptional p ρ R := by
  have : Fact p.Prime := ⟨hp⟩
  have hJn : J.Normal := hP.normalJ hs
  have hKn : K.Normal := hP.symm.normalJ (by rwa [sup_comm])
  have hVnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hne (eq_bot_iff.mpr fun g _ => Subgroup.mem_bot.mpr (hρ ?_))
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  have stepA : ∀ B : Subgroup G, B.Normal → B ≤ ⁅J, K⁆ → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      B ≤ Subgroup.center G := fun B hBn _ hBab =>
    central_abelian hp ha hP hs hd ρ hρ hirr hne B hBn hBab
  by_cases hqp : q = p
  · refine Or.inl ?_
    rw [normal_pgroup_eq_bot ρ hρ hirr R (hqp ▸ hRq), Subgroup.commutator_bot_right]
  · have : Fact q.Prime := ⟨hq⟩
    have hcl := class_two R hRq fun A hA hAR hAab => stepA A hA (hAR.trans hRle) hAab
    have central_comm : ∀ A : Subgroup G, A ≤ Subgroup.center G →
        ⁅(⁅J, K⁆ : Subgroup G), A⁆ = ⊥ := fun A hA =>
      eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun x _ a haA => Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hA haA) x)))
    by_cases hRab : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a
    · exact Or.inl (central_comm R (stepA R hRn hRle hRab))
    have hR' : ⁅R, R⁆ ≤ Subgroup.center G := by
      refine stepA _ inferInstance ((Subgroup.commutator_le_self R).trans hRle) fun a haa b hb => ?_
      have h1 : ⁅a, b⁆ ∈ (⊥ : Subgroup G) := hcl ▸
        Subgroup.commutator_mem_commutator haa (Subgroup.commutator_le_self R hb)
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
    let Z : Subgroup G := (Subgroup.center R).map R.subtype
    have hZc : Z ≤ Subgroup.center G := by
      refine stepA Z inferInstance ((Subgroup.map_subtype_le _).trans hRle) ?_
      rintro _ ⟨a, haa, rfl⟩ _ ⟨b, _, rfl⟩
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp haa b)).symm
    -- an irreducible subrepresentation of `R`
    obtain ⟨U, ⟨hUne, hUinv⟩, hUmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
      {U | U ≠ ⊥ ∧ ∀ h : R, ∀ v ∈ U, ρ (h : G) v ∈ U}
      ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
    let τ : Representation k R U :=
      { toFun := fun h => (ρ (h : G)).restrict (hUinv h)
        map_one' := LinearMap.ext fun v => Subtype.ext (by
          change ρ ((1 : R) : G) (v : V) = v
          rw [OneMemClass.coe_one, map_one]
          rfl)
        map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by
          change ρ ((a * b : R) : G) (v : V) = ρ a (ρ b v)
          rw [MulMemClass.coe_mul, map_mul]
          rfl) }
    have τirr : ∀ W : Submodule k U, (∀ g, ∀ v ∈ W, τ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hW
      by_cases h : W = ⊥
      · exact Or.inl h
      refine Or.inr ?_
      have hW' : W.map U.subtype = U := by
        refine eq_of_le_of_not_lt (Submodule.map_subtype_le _ _) fun hlt => ?_
        refine hUmin _ ⟨fun e => h ?_, fun g v hv => ?_⟩ hlt
        · exact Submodule.map_injective_of_injective U.injective_subtype
            (e.trans (Submodule.map_bot _).symm)
        · obtain ⟨w, hw, rfl⟩ := hv
          exact ⟨τ g w, hW g w hw, rfl⟩
      refine eq_top_iff.mpr fun v _ => ?_
      obtain ⟨w, hw, hwv⟩ : (v : V) ∈ W.map U.subtype := hW'.symm ▸ v.2
      exact (Subtype.ext hwv : w = v) ▸ hw
    have hsc : ∀ y h : R, ∃ c : kˣ, ρ ⁅(y : G), (h : G)⁆ = (c : k) • (1 : Module.End k V) := by
      intro y h
      obtain ⟨c, hc⟩ := central_scalar ρ hirr _
        (hR' (Subgroup.commutator_mem_commutator y.2 h.2))
      have hc0 : c ≠ 0 := by
        intro e
        rw [e, zero_smul] at hc
        have h1 : ρ (⁅(y : G), (h : G)⁆⁻¹ * ⁅(y : G), (h : G)⁆) = 1 := by
          rw [inv_mul_cancel, map_one]
        rw [map_mul, hc, mul_zero] at h1
        exact zero_ne_one h1
      exact ⟨Units.mk0 c hc0, hc⟩
    choose c hc using hsc
    have τcomm : ∀ y h : R, τ ⁅y, h⁆ = (c y h : k) • (1 : Module.End k U) := fun y h =>
      LinearMap.ext fun v => Subtype.ext (by
        change ρ ⁅(y : G), (h : G)⁆ (v : V) = (c y h : k) • (v : V)
        rw [hc]
        rfl)
    have one_of : ∀ y h : R, c y h = 1 → ⁅y, h⁆ = 1 := by
      intro y h e
      refine Subtype.ext (hρ ?_)
      change ρ ⁅(y : G), (h : G)⁆ = ρ 1
      rw [hc, e, Units.val_one, one_smul, map_one]
    have τC : ∀ h : R, h ∈ Subgroup.center R ↔ ∀ y : R, τ ⁅y, h⁆ = 1 := by
      intro h
      constructor
      · intro hh y
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hh y), map_one]
      · intro hh
        refine Subgroup.mem_center_iff.mpr fun y => ?_
        refine commutatorElement_eq_one_iff_mul_comm.mp (one_of y h (Units.ext ?_))
        have h3 : (c y h : k) • (1 : Module.End k U) = 1 := (τcomm y h).symm.trans (hh y)
        obtain ⟨u, hu⟩ := exists_ne (0 : U)
        have h4 : (c y h : k) • u = u := congrArg (fun T : Module.End k U => T u) h3
        exact smul_left_injective k hu (h4.trans (one_smul k u).symm)
    have hcard := card_quotient_eq_sq τ τirr (fun y h => (c y h : k)) τcomm (Subgroup.center R) τC
    let W := R ⧸ Subgroup.center R
    have hRR : ∀ a b : R, ⁅a, b⁆ ∈ Subgroup.center R := fun a b =>
      Subgroup.mem_center_iff.mpr fun x => Subtype.ext
        (Subgroup.mem_center_iff.mp (hR' (Subgroup.commutator_mem_commutator a.2 b.2)) x)
    have hWc : ∀ x y : W, x * y = y * x := by
      intro x y
      refine commutatorElement_eq_one_iff_mul_comm.mp ?_
      induction x using QuotientGroup.induction_on with
      | _ x =>
        induction y using QuotientGroup.induction_on with
        | _ y =>
          change QuotientGroup.mk' (Subgroup.center R) ⁅x, y⁆ = 1
          exact (QuotientGroup.eq_one_iff _).mpr (hRR x y)
    let _ : CommGroup W := { (inferInstance : Group W) with mul_comm := hWc }
    have hWq : IsPGroup q W := hRq.to_quotient _
    obtain ⟨n, hn⟩ := hWq.exists_card_eq
    have hsq : finrank k U ^ 2 = q ^ n := hcard.symm.trans hn
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hq).mp
      (show finrank k U ∣ q ^ n from hsq ▸ dvd_pow_self _ two_ne_zero)
    have hnm : n = 2 * m := by
      rw [hm, ← pow_mul] at hsq
      have := Nat.pow_right_injective hq.two_le hsq
      omega
    have hm1 : 1 ≤ m := by
      by_contra h
      apply hRab
      have h1 : Nat.card W = 1 := by rw [hn, hnm, show m = 0 by omega, mul_zero, pow_zero]
      have : Subsingleton W := (Nat.card_eq_one_iff_unique.mp h1).1
      intro a haR b hbR
      have : (⟨b, hbR⟩ : R) ∈ Subgroup.center R :=
        (QuotientGroup.eq_one_iff _).mp (Subsingleton.elim (α := W) _ _)
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp this ⟨a, haR⟩)
    have hqm : q ^ m ≤ d := by
      rw [← hm, ← hd]
      exact Submodule.finrank_le U
    have h2q := hq.two_le
    -- the possible exponents
    have big : ∀ b e : ℕ, b ≤ q → e ≤ m → b ^ e ≤ d := fun b e hb he =>
      ((Nat.pow_le_pow_left hb e).trans (Nat.pow_le_pow_right (by omega) he)).trans hqm
    have e4 : 4 ≤ q → m = 1 := by
      intro h4
      by_contra h
      have h5 : 5 ≤ q := by
        have : q ≠ 4 := fun e => by
          rw [e] at hq
          exact absurd hq (by decide)
        omega
      have := big 5 2 h5 (by omega)
      rcases ha with ha | ha <;> omega
    have e3 : q = 3 → m ≤ 2 := by
      intro h3
      by_contra h
      have := big 3 3 (by omega) (by omega)
      rcases ha with ha | ha <;> omega
    have e2 : q = 2 → m ≤ 4 := by
      intro h2
      by_contra h
      have := big 2 5 (by omega) (by omega)
      rcases ha with ha | ha <;> omega
    -- the statement in characteristic `q` in the small dimensions
    have hrec' : ∀ n' ≤ min (2 * m) 6, Core n' q := by
      intro n' hn'
      refine hrec n' q hq (by omega) ?_
      have hqd : q ≤ d := (Nat.le_self_pow (by omega) q).trans hqm
      by_cases h4 : 4 ≤ q
      · have := e4 h4
        exact Or.inl (by omega)
      have h23 : q = 2 ∨ q = 3 := by omega
      rcases h23 with h | h
      · have hmm := e2 h
        have hd2 : 2 ^ m ≤ d := h ▸ hqm
        have hle : min (2 * m) 6 ≤ d := by
          interval_cases m <;> omega
        rcases lt_or_eq_of_le (hn'.trans hle) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', h, fun hp2 => hqp (h.trans hp2.symm)⟩
      · have hmm := e3 h
        have hd3 : 3 ^ m ≤ d := h ▸ hqm
        refine Or.inl ?_
        interval_cases m <;> omega
    -- conjugation on `W`
    let actW : G →* MulAut W := conjQ R
    let Ω : Subgroup W := (powMonoidHom q : W →* W).ker
    have hΩ : ∀ w, w ∈ Ω ↔ w ^ q = 1 := fun _ => Iff.rfl
    have hΩinv : Inv actW Ω := fun g w hw => by
      rw [hΩ] at hw ⊢
      rw [← map_pow, hw, map_one]
    have hΩexp : ∀ w : Ω, w ^ q = 1 := fun w => Subtype.ext w.2
    have hΩcard : Nat.card Ω ≤ q ^ (2 * m) :=
      hnm ▸ hn ▸ Subgroup.card_le_card_group Ω
    -- one of the two factors is trivial on the elements of order dividing `q`, or the one
    -- exception
    have side : (Triv (resAct actW Ω hΩinv) J ∨ Triv (resAct actW Ω hΩinv) K) ∨
        (q = 2 ∧ m = 4 ∧ Ω = ⊤) := by
      have h0 : ∀ (Y : Type) [CommGroup Y] [Finite Y], Nat.card Y ≤ q ^ min (2 * m) 6 →
          (∀ y : Y, y ^ q = 1) → ∀ φ : G →* MulAut Y,
          (∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) → Triv φ ⁅J, K⁆ :=
        fun Y _ _ hY hexp φ hirr' => triv_of_core hP hs hq hrec' hY hexp φ hirr'
      by_cases hml : m < low q
      · have hl3 : low q ≤ 3 := by
          unfold low
          split_ifs <;> omega
        refine Or.inl (module_small hP hs hq _ Ω rfl
          (lt_of_le_of_lt hΩcard (Nat.pow_lt_pow_right hq.one_lt (by omega))) hΩexp
          (fun Y _ _ hY => h0 Y (hY.trans (hΩcard.trans (Nat.pow_le_pow_right hq.pos
            (by omega))))) (resAct actW Ω hΩinv))
      -- the remaining cases: `q = 2`, with `m = 3` or `m = 4`
      have hq2 : q = 2 ∧ (m = 3 ∨ m = 4) := by
        unfold low at hml
        split_ifs at hml with h3
        · have : q = 2 ∨ q = 3 := by omega
          rcases this with h | h
          · have := e2 h
            exact ⟨h, by omega⟩
          · have := e3 h
            omega
        · have := e4 (by omega)
          omega
      obtain ⟨h2, hm34⟩ := hq2
      -- the commutator pairing on `W`
      let cm : W → W → kˣ := fun a b => c a.out b.out
      have cmk : ∀ x y : R, cm (QuotientGroup.mk x) (QuotientGroup.mk y) = c x y := by
        intro x y
        have key : ∀ x x' y y' : R, x⁻¹ * x' ∈ Subgroup.center R →
            y⁻¹ * y' ∈ Subgroup.center R → c x y = c x' y' := by
          intro x x' y y' hx hy
          have e : ⁅x', y'⁆ = ⁅x, y⁆ := by
            obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center R, x' = x * z :=
              ⟨_, hx, (mul_inv_cancel_left _ _).symm⟩
            obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Subgroup.center R, y' = y * w :=
              ⟨_, hy, (mul_inv_cancel_left _ _).symm⟩
            have h1 : ∀ a b z : R, z ∈ Subgroup.center R → ⁅a * z, b⁆ = ⁅a, b⁆ := by
              intro a b z hz
              have hzb : z * b = b * z := (Subgroup.mem_center_iff.mp hz b).symm
              simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
              rw [← mul_assoc z b, hzb, mul_assoc b z, mul_inv_cancel_left]
            have h2 : ∀ a b w : R, w ∈ Subgroup.center R → ⁅a, b * w⁆ = ⁅a, b⁆ := by
              intro a b w hw
              rw [← commutatorElement_inv, h1 b a w hw, commutatorElement_inv]
            rw [h1 x _ z hz, h2 x y w hw]
          refine Units.ext (smul_left_injective k (one_ne_zero (α := Module.End k V)) ?_)
          change (c x y : k) • (1 : Module.End k V) = (c x' y' : k) • 1
          rw [← hc, ← hc]
          exact congrArg (fun z : R => ρ (z : G)) e.symm
        exact (key x _ y _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm)
          (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm)).symm
      have scal : ∀ a b : kˣ, (a : k) • (1 : Module.End k V) = (b : k) • 1 → a = b :=
        fun a b h => Units.ext (smul_left_injective k (one_ne_zero (α := Module.End k V)) h)
      have cmul : ∀ x x' y : R, c (x * x') y = c x y * c x' y := by
        intro x x' y
        refine scal _ _ ?_
        have e : ⁅((x * x' : R) : G), (y : G)⁆ = ⁅(x : G), (y : G)⁆ * ⁅(x' : G), (y : G)⁆ := by
          have hcen := Subgroup.mem_center_iff.mp
            (hR' (Subgroup.commutator_mem_commutator x'.2 y.2)) (x : G)
          have e1 : ⁅((x * x' : R) : G), (y : G)⁆ =
              ((x : G) * ⁅(x' : G), (y : G)⁆ * (x : G)⁻¹) * ⁅(x : G), (y : G)⁆ := by
            simp only [MulMemClass.coe_mul, commutatorElement_def]
            group
          rw [e1, hcen, mul_inv_cancel_right]
          exact (Subgroup.mem_center_iff.mp
            (hR' (Subgroup.commutator_mem_commutator x'.2 y.2)) _).symm
        rw [← hc, e, map_mul, hc, hc, Units.val_mul, smul_mul_smul_comm, one_mul]
      have cinv : ∀ x y : R, c y x = (c x y)⁻¹ := by
        intro x y
        refine eq_inv_of_mul_eq_one_left (scal _ _ ?_)
        have : ρ ⁅(y : G), (x : G)⁆ * ρ ⁅(x : G), (y : G)⁆ = 1 := by
          rw [← map_mul, ← commutatorElement_inv (y : G), mul_inv_cancel, map_one]
        rw [hc, hc, smul_mul_smul_comm, one_mul] at this
        rw [Units.val_mul, this, Units.val_one, one_smul]
      have ind : ∀ (P : W → Prop) (w : W), (∀ x : R, P (QuotientGroup.mk x)) → P w :=
        fun P w h => QuotientGroup.induction_on w h
      have fl : ∀ x x' y : W, cm (x * x') y = cm x y * cm x' y := by
        intro x x' y
        refine ind (fun x => cm (x * x') y = cm x y * cm x' y) x fun a => ?_
        refine ind (fun x' => cm (_ * x') y = cm _ y * cm x' y) x' fun b => ?_
        refine ind (fun y => cm (_ * _) y = cm _ y * cm _ y) y fun d => ?_
        rw [← QuotientGroup.mk_mul, cmk, cmk, cmk, cmul]
      have fr : ∀ x y y' : W, cm x (y * y') = cm x y * cm x y' := by
        intro x y y'
        refine ind (fun x => cm x (y * y') = cm x y * cm x y') x fun a => ?_
        refine ind (fun y => cm _ (y * y') = cm _ y * cm _ y') y fun b => ?_
        refine ind (fun y' => cm _ (_ * y') = cm _ _ * cm _ y') y' fun d => ?_
        rw [← QuotientGroup.mk_mul, cmk, cmk, cmk, cinv (b * d), cinv b, cinv d, cmul, mul_inv]
      have falt : ∀ x : W, cm x x = 1 := by
        intro x
        refine ind (fun x => cm x x = 1) x fun a => ?_
        rw [cmk]
        refine scal _ _ ?_
        rw [← hc, commutatorElement_self, map_one, Units.val_one, one_smul]
      have fnd : ∀ y : W, (∀ x, cm x y = 1) → y = 1 := by
        intro y
        refine ind (fun y => (∀ x, cm x y = 1) → y = 1) y fun b hb => ?_
        refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun a => ?_)
        have h1 := hb (QuotientGroup.mk a)
        rw [cmk] at h1
        exact commutatorElement_eq_one_iff_mul_comm.mp (one_of a b h1)
      have finv : ∀ (g : G) (x y : W), cm (actW g x) (actW g y) = cm x y := by
        intro g x y
        refine ind (fun x => cm (actW g x) (actW g y) = cm x y) x fun a => ?_
        refine ind (fun y => cm (actW g _) (actW g y) = cm _ y) y fun b => ?_
        change cm (QuotientGroup.mk (MulAut.conjNormal (H := R) g a))
          (QuotientGroup.mk (MulAut.conjNormal (H := R) g b)) = _
        rw [cmk, cmk]
        refine scal _ _ ?_
        have hcen := Subgroup.mem_center_iff.mp
          (hR' (Subgroup.commutator_mem_commutator a.2 b.2)) g
        have e : ⁅((MulAut.conjNormal (H := R) g a : R) : G),
            ((MulAut.conjNormal (H := R) g b : R) : G)⁆ = ⁅(a : G), (b : G)⁆ := by
          have e1 : ⁅((MulAut.conjNormal (H := R) g a : R) : G),
              ((MulAut.conjNormal (H := R) g b : R) : G)⁆ =
              g * ⁅(a : G), (b : G)⁆ * g⁻¹ := by
            simp only [MulAut.conjNormal_apply, commutatorElement_def]
            group
          rw [e1, hcen, mul_inv_cancel_right]
        rw [← hc, ← hc, e]
      have h06 : ∀ (Y : Type) [CommGroup Y] [Finite Y], 6 ≤ min (2 * m) 6 → Nat.card Y ≤ 64 →
          (∀ y : Y, y ^ 2 = 1) → ∀ φ : G →* MulAut Y,
          (∀ S, Inv φ S → S = ⊥ ∨ S = ⊤) → Triv φ ⁅J, K⁆ := fun Y _ _ h6 hY hexp φ hirr' =>
        h0 Y (by
          rw [h2]
          exact hY.trans (Nat.pow_le_pow_right two_pos h6 : 2 ^ 6 ≤ _))
          (by rw [h2]; exact hexp) φ hirr'
      rcases hm34 with hm3 | hm4
      swap
      · by_cases hΩtop : Ω = ⊤
        · exact Or.inr ⟨h2, hm4, hΩtop⟩
        have h256 : Nat.card W = 256 := by
          rw [hn, hnm, h2, hm4]
          norm_num
        exact Or.inl (big_module hP hs h256 actW cm fl fr falt fnd
          (fun Y _ _ => h06 Y (by omega)) Ω (fun w => by rw [← h2]; exact hΩ w) hΩinv hΩtop)
      by_cases hlt : Nat.card Ω < q ^ (2 * m)
      · have h64 : q ^ (2 * m) ≤ q ^ (2 * low q) := by
          refine Nat.pow_le_pow_right hq.pos ?_
          rw [h2, hm3]
          decide
        exact Or.inl (module_small hP hs hq _ Ω rfl (lt_of_lt_of_le hlt h64) hΩexp
          (fun Y _ _ hY => h0 Y (hY.trans (hΩcard.trans (Nat.pow_le_pow_right hq.pos
            (by omega))))) (resAct actW Ω hΩinv))
      have hΩtop : Ω = ⊤ := by
        refine Subgroup.eq_top_of_card_eq Ω (le_antisymm (Subgroup.card_le_card_group Ω) ?_)
        rw [hn, hnm]
        omega
      have hWexp : ∀ w : W, w ^ 2 = 1 := fun w => by
        have : w ∈ Ω := hΩtop ▸ Subgroup.mem_top w
        rw [← h2]
        exact this
      have h64 : Nat.card W = 64 := by
        rw [hn, hnm, h2, hm3]
        norm_num
      have h8 := module_eight hP hs h64 hWexp actW cm fl fr falt fnd finv
        (fun Y _ _ => h06 Y (by omega))
      refine Or.inl ?_
      rcases h8 with h | h
      · exact Or.inl fun g hg => MulEquiv.ext fun w => Subtype.ext
          (DFunLike.congr_fun (h g hg) (w : W))
      · exact Or.inr fun g hg => MulEquiv.ext fun w => Subtype.ext
          (DFunLike.congr_fun (h g hg) (w : W))
    -- that factor centralizes `R`
    have finish : ∀ A : Subgroup G, ⁅A, A⁆ = A → (⁅J, K⁆ : Subgroup G) ≤ A →
        Triv (resAct actW Ω hΩinv) A → ⁅(⁅J, K⁆ : Subgroup G), R⁆ = ⊥ := by
      intro A hA hle htr
      have hAW := trivial_of_trivial_on_omega hWq (perfect_type hA) (actW.comp A.subtype)
        (fun a w hw => congrArg Subtype.val
          (DFunLike.congr_fun (htr a a.2) (⟨w, hw⟩ : Ω)))
      have hAR : ⁅A, R⁆ ≤ Z := by
        refine Subgroup.commutator_le.mpr fun a haA x hx => ?_
        have h1 : QuotientGroup.mk' (Subgroup.center R)
              (MulAut.conjNormal (H := R) a ⟨x, hx⟩) =
            QuotientGroup.mk' (Subgroup.center R) ⟨x, hx⟩ :=
          DFunLike.congr_fun (hAW ⟨a, haA⟩) (QuotientGroup.mk' (Subgroup.center R) ⟨x, hx⟩)
        have h2 := (QuotientGroup.eq (s := Subgroup.center R)).mp h1.symm
        have h3 := (inferInstance : (Subgroup.center R).Normal).conj_mem _ h2 ⟨x, hx⟩
        refine ⟨_, h3, ?_⟩
        change x * (x⁻¹ * ((MulAut.conjNormal (H := R) a ⟨x, hx⟩ : R) : G)) * x⁻¹ = _
        rw [MulAut.conjNormal_apply, mul_inv_cancel_left, commutatorElement_def]
      have h4 : ⁅⁅A, R⁆, A⁆ = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun z hz a _ =>
        Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (hZc (hAR hz)) a).symm))
      have h5 := comm_eq_bot_of_perfect hA h4
      exact eq_bot_iff.mpr ((Subgroup.commutator_mono hle le_rfl).trans h5.le)
    rcases side with (h | h) | ⟨h2, hm4, hΩtop⟩
    · exact Or.inl (finish J hP.perfJ (Subgroup.commutator_le_left J K) h)
    · exact Or.inl (finish K hP.perfK (Subgroup.commutator_le_right J K) h)
    · refine Or.inr ⟨h2 ▸ hRq, fun hp2 => hqp (h2.trans hp2.symm), hR', hZc, fun x => ?_, ?_,
        U, ?_, hUinv, fun U' hle hne' hinv => ?_⟩
      · have h1 : (QuotientGroup.mk x : W) ∈ Ω := hΩtop ▸ Subgroup.mem_top _
        have h3 : (QuotientGroup.mk x : W) ^ q = 1 := h1
        rw [h2] at h3
        exact (QuotientGroup.eq_one_iff _).mp h3
      · change Nat.card W = 256
        rw [hn, hnm, h2, hm4]
        norm_num
      · rw [hm, h2, hm4]
        norm_num
      · exact eq_of_le_of_not_lt hle fun hlt => hUmin U' ⟨hne', hinv⟩ hlt

/-- The irreducible faithful case: `[J, K]` is trivial. -/
theorem irreducible_case {d p : ℕ} (hp : p.Prime) (ha : Admissible d p)
    (hrec : ∀ n r, r.Prime → n ≤ 6 → (n < d ∨ (n = d ∧ r = 2 ∧ p ≠ 2)) → Core n r)
    {k V : Type} [Field k] [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hP : Pair J K) (hs : J ⊔ K = ⊤) (hd : finrank k V = d)
    (ρ : Representation k G V) (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ⁅J, K⁆ = ⊥ := by
  by_contra hne
  have hJn : J.Normal := hP.normalJ hs
  have hKn : K.Normal := hP.symm.normalJ (by rwa [sup_comm])
  have haw : Wide d p := by
    rcases ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  have stepC : ∀ (q : ℕ) (R : Subgroup G), q.Prime → R.Normal → IsPGroup q R → R ≤ ⁅J, K⁆ →
      ⁅(⁅J, K⁆ : Subgroup G), R⁆ = ⊥ := by
    intro q R hq hRn hRq hRle
    refine (prime_step hp haw hrec hP hs hd ρ hρ hirr hne q R hq hRn hRq hRle).resolve_right ?_
    rintro ⟨-, hp2, -, -, -, -, U, hU, -⟩
    have := Submodule.finrank_le U
    rcases ha with h | h
    · omega
    · exact hp2 h.1
  have hab := abelian_of_primePower_central (⁅J, K⁆ : Subgroup G) hP.solv stepC
  have hcen := central_abelian hp haw hP hs hd ρ hρ hirr hne _ inferInstance hab
  have h3 : ⁅⁅J, K⁆, J⁆ = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun z hz a _ =>
    Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hcen hz) a).symm))
  exact hne (comm_eq_bot_of_perfect hP.perfJ h3)

end Induction

/-- The core: in the admissible dimensions, elements of `[J, K]` of order prime to the
characteristic act trivially. -/
theorem core_all (d p : ℕ) (hp : p.Prime) (ha : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) : Core d p := by
  induction d using Nat.strong_induction_on generalizing p with
  | _ d IH =>
    have step : ∀ p : ℕ, p.Prime → Admissible d p → (p ≠ 2 → Core d 2) → Core d p := by
      intro p hp ha h2 k _ _ _ G _ _ J K hP V _ _ _ hd ρ g hg hcop
      -- pass to the group generated by `J` and `K`, acting faithfully
      let M : Subgroup G := J ⊔ K
      let J0 := J.subgroupOf M
      let K0 := K.subgroupOf M
      have eJ : J0.map M.subtype = J := Subgroup.map_subgroupOf_eq_of_le le_sup_left
      have eK : K0.map M.subtype = K := Subgroup.map_subgroupOf_eq_of_le le_sup_right
      have eC : (⁅J0, K0⁆ : Subgroup M).map M.subtype = ⁅J, K⁆ := by
        rw [Subgroup.map_commutator, eJ, eK]
      have h0 : Pair J0 K0 := by
        refine ⟨Subgroup.map_injective M.subtype_injective ?_,
          Subgroup.map_injective M.subtype_injective ?_,
          fun k hk j hj => hP.normJ _ hk _ hj, fun j hj k hk => hP.normK _ hj _ hk, ?_⟩
        · rw [Subgroup.map_commutator, eJ, hP.perfJ]
        · rw [Subgroup.map_commutator, eK, hP.perfK]
        · have := hP.solv
          refine Group.isSolvable_of_isSolvable_injective
            (f := (M.subtype.comp (Subgroup.subtype ⁅J0, K0⁆)).codRestrict ⁅J, K⁆
              fun x => eC ▸ Subgroup.mem_map_of_mem M.subtype x.2) fun a b hab => ?_
          exact Subtype.ext (Subtype.ext
            (congrArg (fun z : (⁅J, K⁆ : Subgroup G) => (z : G)) hab))
      have s0 : J0 ⊔ K0 = ⊤ := by
        refine Subgroup.map_injective M.subtype_injective ?_
        rw [Subgroup.map_sup, eJ, eK, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      let ρM : Representation k M V := ρ.comp M.subtype
      let Q := M ⧸ MonoidHom.ker ρM
      let π := QuotientGroup.mk' (MonoidHom.ker ρM)
      let σ : Representation k Q V := faithfulQuot ρM
      have hσ : Function.Injective σ := faithfulQuot_injective ρM
      let J1 := J0.map π
      let K1 := K0.map π
      have h1 : Pair J1 K1 := h0.map π
      have s1 : J1 ⊔ K1 = ⊤ := by
        rw [← Subgroup.map_sup, s0,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      have hgM : g ∈ M := (Subgroup.commutator_le.mpr fun a haJ b hb => by
        have h1 : a ∈ M := Subgroup.mem_sup_left haJ
        have h2 : b ∈ M := Subgroup.mem_sup_right hb
        exact M.mul_mem (M.mul_mem (M.mul_mem h1 h2) (M.inv_mem h1)) (M.inv_mem h2) :
        (⁅J, K⁆ : Subgroup G) ≤ M) hg
      have hg0 : (⟨g, hgM⟩ : M) ∈ ⁅J0, K0⁆ := by
        obtain ⟨y, hy, e⟩ : g ∈ (⁅J0, K0⁆ : Subgroup M).map M.subtype := eC.symm ▸ hg
        exact (Subtype.ext e : y = ⟨g, hgM⟩) ▸ hy
      let g1 : Q := π ⟨g, hgM⟩
      have hg1 : g1 ∈ ⁅J1, K1⁆ := by
        rw [← Subgroup.map_commutator]
        exact Subgroup.mem_map_of_mem π hg0
      have hcop1 : (orderOf g1).Coprime p := by
        refine Nat.Coprime.coprime_dvd_left ?_ hcop
        rw [← Subgroup.orderOf_mk g hgM]
        exact orderOf_map_dvd π _
      change σ g1 = 1
      by_cases hirr : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, σ x v ∈ W) → W = ⊥ ∨ W = ⊤
      · have hrec : ∀ n r : ℕ, r.Prime → n ≤ 6 → (n < d ∨ (n = d ∧ r = 2 ∧ p ≠ 2)) →
            Core n r := by
          intro n r hr hn h
          rcases h with h | ⟨h, hr2, hp2⟩
          · exact IH n h r hr (Or.inl (by omega))
          · rw [h, hr2]
            exact h2 hp2
        have hbot := irreducible_case hp ha hrec h1 s1 hd σ hσ hirr
        rw [hbot, Subgroup.mem_bot] at hg1
        rw [hg1, map_one]
      · push Not at hirr
        obtain ⟨W, hW, hWbot, hWtop⟩ := hirr
        have hlt : finrank k W < d := hd ▸ Submodule.finrank_lt hWtop
        have hltq : finrank k (V ⧸ W) < d := by
          have h1 := Submodule.finrank_quotient_add_finrank W
          have h2 : 0 < finrank k W := Submodule.one_le_finrank_iff.mpr hWbot
          omega
        have adm : ∀ n < d, n ≤ 15 ∨ (p = 2 ∧ n ≤ 24) := fun n hn => by
          rcases ha with h | h
          · exact Or.inl (by omega)
          · exact Or.inr ⟨h.1, by omega⟩
        let σ1 : Representation k Q W :=
          { toFun := fun x => (σ x).restrict (hW x)
            map_one' := LinearMap.ext fun v => Subtype.ext (by
              change σ 1 (v : V) = v
              rw [map_one]
              rfl)
            map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by
              change σ (a * b) (v : V) = σ a (σ b v)
              rw [map_mul]
              rfl) }
        let σ2 : Representation k Q (V ⧸ W) :=
          { toFun := fun x => W.mapQ W (σ x) (hW x)
            map_one' := LinearMap.ext fun v => by
              induction v using Submodule.Quotient.induction_on with
              | _ v =>
                change Submodule.Quotient.mk (σ 1 v) = Submodule.Quotient.mk v
                rw [map_one]
                rfl
            map_mul' := fun a b => LinearMap.ext fun v => by
              induction v using Submodule.Quotient.induction_on with
              | _ v =>
                change Submodule.Quotient.mk (σ (a * b) v) =
                  Submodule.Quotient.mk (σ a (σ b v))
                rw [map_mul]
                rfl }
        have t1 := IH _ hlt p hp (adm _ hlt) k Q J1 K1 h1 W rfl σ1 g1 hg1 hcop1
        have t2 := IH _ hltq p hp (adm _ hltq) k Q J1 K1 h1 (V ⧸ W) rfl σ2 g1 hg1 hcop1
        have a1 : ∀ v ∈ W, σ g1 v = v := fun v hv => by
          have h : σ1 g1 (⟨v, hv⟩ : W) = (⟨v, hv⟩ : W) :=
            DFunLike.congr_fun t1 (⟨v, hv⟩ : W)
          exact congrArg Subtype.val h
        have a2 : ∀ v, σ g1 v - v ∈ W := fun v =>
          (Submodule.Quotient.eq W).mp (DFunLike.congr_fun t2 (Submodule.Quotient.mk v))
        -- `σ g1` is unipotent, so its order divides `p`
        have hit : ∀ (n : ℕ) (v : V), (σ g1 ^ n) v = v + n • (σ g1 v - v) := by
          intro n v
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_add, map_nsmul, a1 _ (a2 v), succ_nsmul]
            abel
        have hpow : σ (g1 ^ p) = 1 := by
          rw [map_pow]
          refine LinearMap.ext fun v => ?_
          rw [hit, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul, add_zero]
          rfl
        have hord : σ (g1 ^ orderOf g1) = 1 := by rw [pow_orderOf_eq_one, map_one]
        have h3 : g1 ^ p = 1 := hσ (hpow.trans (map_one σ).symm)
        have h4 := pow_gcd_eq_one.mpr ⟨pow_orderOf_eq_one g1, h3⟩
        rw [hcop1.gcd_eq_one, pow_one] at h4
        rw [h4, map_one]
    exact step p hp ha fun hp2 => step 2 Nat.prime_two (Or.inl (by
      rcases ha with h | h
      · exact h
      · exact absurd h.1 hp2)) fun h => absurd rfl h

end LinearFCAux

open LinearFCAux PermBoundAux FactorAux in
/-- A finite perfect group inside a product of linear groups modulo a central subgroup of order
prime to `p` is the image of a finite perfect subgroup of the product, in which
factor-commutativity modulo `O_p` holds if and only if it holds below. -/
theorem exists_perfect_lift (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) :
    ∃ Lh : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))),
      Finite Lh ∧ commutator Lh = ⊤ ∧ Lh.map (QuotientGroup.mk' Z₀) = L ∧
        (FactorCommutativity L (pCore p L) ↔ FactorCommutativity Lh (pCore p Lh)) := by
  have hp : p.Prime := Fact.out
  let k := AlgebraicClosure (ZMod p)
  let π := QuotientGroup.mk' Z₀
  let H := L.comap π
  let Lh : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k) := ⁅H, H⁆
  have hLhH : Lh ≤ H := Subgroup.commutator_le_self H
  let f : Lh →* L := (π.comp Lh.subtype).codRestrict L fun x => hLhH x.2
  have hLL : ⁅L, L⁆ = L := by
    rw [← Subgroup.map_subtype_commutator, hL, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hmap : Lh.map π = L := by
    rw [Subgroup.map_commutator,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _), hLL]
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, e⟩ : y ∈ Lh.map π := hmap.symm ▸ hy
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hker : ∀ x : Lh, x ∈ f.ker → (x : ∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k) ∈ Z₀ :=
    fun x hx => (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx)
  have hcentral : f.ker ≤ Subgroup.center Lh := fun x hx =>
    Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_center_iff.mp (hZc (hker x hx)) y)
  -- the kernel is finite, as its elements are scalar of determinant one
  have hdet : ∀ x ∈ Lh, ∀ j, Matrix.GeneralLinearGroup.det (x j) = 1 := by
    intro x hx j
    let δ := Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom
      (fun j => Matrix.GeneralLinearGroup (Fin (n j)) k) j)
    have : Lh ≤ δ.ker := Subgroup.commutator_le.mpr fun a _ b _ => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        mul_comm]
    exact this hx
  have hfin : ∀ j, Finite {g : Matrix.GeneralLinearGroup (Fin (n j)) k //
      g ∈ Subgroup.center _ ∧ Matrix.GeneralLinearGroup.det g = 1} := by
    intro j
    rcases Nat.eq_zero_or_pos (n j) with h0 | h0
    · have : IsEmpty (Fin (n j)) := by
        rw [h0]
        infer_instance
      have : Subsingleton (Matrix.GeneralLinearGroup (Fin (n j)) k) :=
        ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
      infer_instance
    have : NeZero (n j) := ⟨h0.ne'⟩
    classical
    let S : Set (Matrix (Fin (n j)) (Fin (n j)) k) :=
      (fun c : k => Matrix.scalar (Fin (n j)) c) '' {c | c ^ n j = 1}
    have hS : S.Finite := by
      refine Set.Finite.image _ ?_
      refine Set.Finite.subset (Polynomial.nthRoots (n j) (1 : k)).toFinset.finite_toSet
        fun c hc => ?_
      simpa [Polynomial.mem_nthRoots h0] using hc
    have : Finite S := hS.to_subtype
    refine Finite.of_injective (β := S) (fun g => ⟨g.1.1, ?_⟩) fun a b h => Subtype.ext
      (Units.ext (congrArg (fun s : S => s.1) h))
    have hg : (g.1 : Matrix.GeneralLinearGroup (Fin (n j)) k) ∈
        (Matrix.GeneralLinearGroup.scalar (Fin (n j))).range := by
      rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact g.2.1
    obtain ⟨u, hu⟩ := hg
    have hval : (g.1.1 : Matrix (Fin (n j)) (Fin (n j)) k) = Matrix.scalar (Fin (n j)) (u : k) := by
      rw [← hu]
      rfl
    refine ⟨u, ?_, hval.symm⟩
    have h1 := congrArg Units.val g.2.2
    rw [Matrix.GeneralLinearGroup.val_det_apply, hval, Units.val_one] at h1
    simpa [Matrix.det_diagonal] using h1
  have hcomp : ∀ z ∈ Subgroup.center (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k), ∀ j,
      z j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (n j)) k) := by
    intro z hz j
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    have h := congrFun (Subgroup.mem_center_iff.mp hz (Pi.mulSingle j g)) j
    simpa using h
  have hkerfin : Finite f.ker := by
    refine Finite.of_injective (β := ∀ j, {g : Matrix.GeneralLinearGroup (Fin (n j)) k //
        g ∈ Subgroup.center _ ∧ Matrix.GeneralLinearGroup.det g = 1})
      (fun x j => ⟨(x.1 : ∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k) j,
        hcomp _ (hZc (hker x.1 x.2)) j, hdet _ x.1.2 j⟩) fun a b h => ?_
    exact Subtype.ext (Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j)))
  have : Finite (Lh ⧸ f.ker) :=
    Finite.of_equiv L (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toEquiv
  have : Finite Lh := Finite.of_subgroup_quotient f.ker
  have hperfect : ⁅Lh, Lh⁆ = Lh := by
    refine le_antisymm (Subgroup.commutator_le_self _) (Subgroup.commutator_le.mpr ?_)
    have dec : ∀ a ∈ H, ∃ x ∈ Lh, ∃ z ∈ Z₀, a = x * z := by
      intro a haH
      obtain ⟨x, hx⟩ := hf ⟨π a, haH⟩
      have h1 : π x.1 = π a := congrArg Subtype.val hx
      exact ⟨x.1, x.2, _, QuotientGroup.eq.mp h1, (mul_inv_cancel_left _ _).symm⟩
    intro a haH b hbH
    obtain ⟨x, hx, z, hz, rfl⟩ := dec a haH
    obtain ⟨y, hy, w, hw, rfl⟩ := dec b hbH
    have h1 : ∀ a b z : (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k), z ∈ Z₀ →
        ⁅a * z, b⁆ = ⁅a, b⁆ := by
      intro a b z hz
      have hzb : z * b = b * z := (Subgroup.mem_center_iff.mp (hZc hz) b).symm
      simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
      rw [← mul_assoc z b, hzb, mul_assoc b z, mul_inv_cancel_left]
    have e : ⁅x * z, y * w⁆ = ⁅x, y⁆ := by
      rw [h1 x _ z hz, ← commutatorElement_inv, h1 y x w hw, commutatorElement_inv]
    rw [e]
    exact Subgroup.commutator_mem_commutator hx hy
  have hLh : commutator Lh = ⊤ := by
    refine Subgroup.map_injective Lh.subtype_injective ?_
    rw [Subgroup.map_subtype_commutator, hperfect, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have hcop : (Nat.card f.ker).Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr fun h => ?_).symm
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    have h1 := hZp _ (hker x.1 x.2)
    rw [show orderOf ((x.1 : Lh) : ∀ j, Matrix.GeneralLinearGroup (Fin (n j)) k) = p by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hx]] at h1
    exact hp.one_lt.ne' ((Nat.coprime_self p).mp h1)
  exact ⟨Lh, inferInstance, hLh, hmap, thm_5_1_1_proved p L Lh hL hLh f hf hcentral hcop⟩

open LinearFCAux PermBoundAux FactorAux in
/-- If the commutator of the perfect lifts of two distinct simple factors is a `p`-group, then it
lies in `O_p`. -/
theorem lifts_commutator_le_pCore (p : ℕ) [Fact p.Prime] {L : Type} [Group L] [Finite L]
    (i j : Factors L) (h2 : IsPGroup p (⁅lift i, lift j⁆ : Subgroup L)) :
    ⁅lift i, lift j⁆ ≤ pCore p L := by
  let T := socleLift L
  have hT : (⁅lift i, lift j⁆ : Subgroup L) ≤ T := Subgroup.commutator_le.mpr fun a haL b hb => by
    have h1 : a ∈ T := lift_le_socleLift i haL
    have h2 : b ∈ T := lift_le_socleLift j hb
    exact T.mul_mem (T.mul_mem (T.mul_mem h1 h2) (T.inv_mem h1)) (T.inv_mem h2)
  have hn' : ((⁅lift i, lift j⁆ : Subgroup L).subgroupOf T).Normal := by
    refine ⟨fun x hx t => ?_⟩
    have hmap : (⁅lift i, lift j⁆ : Subgroup L).map (MulAut.conj (t : L)).toMonoidHom =
        ⁅lift i, lift j⁆ := by
      rw [Subgroup.map_commutator, conj_lift, conj_lift, act_of_mem_socleLift t.2,
        act_of_mem_socleLift t.2]
    change (t : L) * (x : L) * (t : L)⁻¹ ∈ (⁅lift i, lift j⁆ : Subgroup L)
    have h3 : (t : L) * (x : L) * (t : L)⁻¹ ∈
        (⁅lift i, lift j⁆ : Subgroup L).map (MulAut.conj (t : L)).toMonoidHom := ⟨x, hx, rfl⟩
    rwa [hmap] at h3
  have hcore : (⁅lift i, lift j⁆ : Subgroup L).subgroupOf T ≤ pCore p T :=
    le_core p _ hn' (h2.comap_of_injective T.subtype T.subtype_injective)
  have hnormal : ((pCore p T).map T.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h3 : MulAut.conjNormal g y ∈ pCore p T :=
      BlockAux.map_pCore_le p (MulAut.conjNormal g : MulAut T) ⟨y, hy, rfl⟩
    exact ⟨_, h3, MulAut.conjNormal_apply g y⟩
  have hpg : IsPGroup p ((pCore p T).map T.subtype) :=
    (BlockAux.pCore_isPGroup p).map T.subtype
  refine le_trans (fun x hx => ?_) (le_core p _ hnormal hpg)
  exact ⟨⟨x, hT hx⟩, hcore (Subgroup.mem_subgroupOf.mpr hx), rfl⟩

open LinearFCAux PermBoundAux FactorAux in
/-- Factor-commutativity for perfect groups inside a product of linear groups of admissible degrees
modulo a central subgroup of order prime to the characteristic. -/
theorem linear_factorCommutativity (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ)
    (hn : ∀ j, n j ≤ 15 ∨ (p = 2 ∧ n j ≤ 24))
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) : FactorCommutativity L (pCore p L) := by
  have hp : p.Prime := Fact.out
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨Lh, _, -, -, hiff⟩ := exists_perfect_lift p m n Z₀ hZc hZp L hL
  rw [hiff]
  intro E hE E' hE' hne
  let i : Factors Lh := ⟨E, hE⟩
  let j : Factors Lh := ⟨E', hE'⟩
  have hP := pair_lifts Lh i j fun e => hne (congrArg Subtype.val e)
  change (⁅lift i, lift j⁆ : Subgroup Lh) ≤ pCore p Lh
  refine lifts_commutator_le_pCore p i j ?_
  rintro ⟨g, hg⟩
  obtain ⟨a, q, hq, hoq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  refine ⟨a, Subtype.ext ?_⟩
  change g ^ p ^ a = 1
  have hord : (orderOf (g ^ p ^ a)).Coprime p := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
    exact (hp.coprime_iff_not_dvd.mpr hq).symm
  refine Subtype.ext (funext fun c => Units.ext ?_)
  let ρ : Representation k Lh (Fin (n c) → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin (n c)) (Fin (n c)) k ≃ₐ[k] _).toAlgHom.toRingHom
      |>.toMonoidHom.comp ((Units.coeHom _).comp ((Pi.evalMonoidHom
        (fun c => Matrix.GeneralLinearGroup (Fin (n c)) k) c).comp Lh.subtype))
  have h := core_all (n c) p hp (hn c) k Lh (lift i) (lift j) hP (Fin (n c) → k)
    (Module.finrank_fin_fun k) ρ (g ^ p ^ a) (pow_mem hg _) hord
  exact Matrix.toLinAlgEquiv'.injective (h.trans (map_one Matrix.toLinAlgEquiv').symm)

/-- Theorem 5.1(2). -/
theorem thm_5_1_2_proved (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ) (hn : ∀ j, n j ≤ 15)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) : FactorCommutativity L (pCore p L) :=
  linear_factorCommutativity p m n (fun j => Or.inl (hn j)) Z₀ hZc hZp L hL

/-- Theorem 5.3(1). -/
theorem thm_5_3_1_proved (m : ℕ) (n : Fin m → ℕ) (hn : ∀ j, n j ≤ 24)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod 2))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime 2)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod 2))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) : FactorCommutativity L (pCore 2 L) :=
  linear_factorCommutativity 2 m n (fun j => Or.inr ⟨rfl, hn j⟩) Z₀ hZc hZp L hL

end CosetCSP
