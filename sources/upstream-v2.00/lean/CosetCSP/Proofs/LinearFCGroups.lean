/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Group facts for the linear factor-commutativity bounds

Facts used in the proof of Theorems 5.1(2) and 5.3(1): perfect subgroups and the three subgroups
lemma, solvable normal subgroups whose prime-power normal subgroups are central, normal `r`-groups
whose abelian normal subgroups are central, perfect groups acting on abelian `r`-groups, and normal
`p`-subgroups in irreducible representations in characteristic `p`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace LinearFCAux

variable {G : Type} [Group G]

/-- A perfect subgroup `J` with `[[J, R], J] = 1` centralizes `R`. -/
theorem comm_eq_bot_of_perfect {J R : Subgroup G} (hJ : ⁅J, J⁆ = J) (h : ⁅⁅J, R⁆, J⁆ = ⊥) :
    ⁅J, R⁆ = ⊥ := by
  have h2 : ⁅⁅R, J⁆, J⁆ = ⊥ := by rwa [Subgroup.commutator_comm R J]
  have := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := J) (H₂ := J) (H₃ := R) h h2
  rwa [hJ] at this

/-- Let `K₀` be a solvable normal subgroup of a finite group such that `K₀` centralizes every normal
subgroup of prime-power order inside it. Then `K₀` is abelian. -/
theorem abelian_of_primePower_central [Finite G] (K0 : Subgroup G) [K0.Normal]
    (hs : Group.IsSolvable K0)
    (h : ∀ (q : ℕ) (R : Subgroup G), q.Prime → R.Normal → IsPGroup q R → R ≤ K0 → ⁅K0, R⁆ = ⊥) :
    ∀ a ∈ K0, ∀ b ∈ K0, a * b = b * a := by
  let Z : Subgroup G := K0 ⊓ Subgroup.centralizer (K0 : Set G)
  have hZn : Z.Normal := inferInstance
  suffices hle : K0 ≤ Z by
    intro a ha b hb
    exact Subgroup.mem_centralizer_iff.mp (hle hb).2 a ha
  by_contra hne
  let π := QuotientGroup.mk' Z
  let Kb := K0.map π
  have : Kb.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Z)
  have hKb : Kb ≠ ⊥ := fun e => hne <| by
    have h1 := (Subgroup.map_eq_bot_iff K0).mp e
    rwa [QuotientGroup.ker_mk'] at h1
  have hKbs : Group.IsSolvable Kb :=
    Group.isSolvable_of_surjective (f := π.subgroupMap K0) (π.subgroupMap_surjective K0)
  -- a minimal normal subgroup of the quotient inside the image
  obtain ⟨Nb, ⟨hNn, hNne, hNle⟩, hmin⟩ := (wellFounded_lt (α := Subgroup (G ⧸ Z))).has_min
    {N | N.Normal ∧ N ≠ ⊥ ∧ N ≤ Kb} ⟨Kb, inferInstance, hKb, le_rfl⟩
  have hNs : Group.IsSolvable Nb := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hNle) (Subgroup.inclusion_injective hNle)
  have hNab : ⁅Nb, Nb⁆ = ⊥ := by
    by_contra hc
    have hlt : ⁅Nb, Nb⁆ < Nb := by
      have : Nontrivial Nb := (Subgroup.nontrivial_iff_ne_bot Nb).mpr hNne
      have h1 : ⁅(⊤ : Subgroup Nb), ⊤⁆ < ⊤ :=
        Group.IsSolvable.commutator_lt_of_ne_bot top_ne_bot
      have h2 := Subgroup.map_lt_map_iff_of_injective (f := Nb.subtype) Nb.subtype_injective
        |>.mpr h1
      rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
    exact hmin ⁅Nb, Nb⁆ ⟨inferInstance, hc, (Subgroup.commutator_le_self Nb).trans hNle⟩ hlt
  let M := Nb.comap π
  have : M.Normal := hNn.comap π
  have hZM : Z ≤ M := fun z hz => by
    change π z ∈ Nb
    rw [show π z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
    exact one_mem _
  have hMK : M ≤ K0 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hNle hx
    have h1 : y⁻¹ * x ∈ Z := QuotientGroup.eq.mp hyx
    have := mul_mem hy h1.1
    rwa [mul_inv_cancel_left] at this
  have hMcomm : ⁅M, M⁆ ≤ Z := by
    refine Subgroup.commutator_le.mpr fun a ha b hb => (QuotientGroup.eq_one_iff _).mp ?_
    change π ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact Subgroup.mem_bot.mp (hNab ▸ Subgroup.commutator_mem_commutator ha hb)
  -- `M` is nilpotent, being central-by-abelian
  have hMnil : Group.IsNilpotent M := by
    let Z1 := Z.subgroupOf M
    have hcen : Z1 ≤ Subgroup.center M := fun z hz =>
      Subgroup.mem_center_iff.mpr fun m => Subtype.ext
        (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp hz).2 m (hMK m.2))
    have : Z1.Normal := hZn.subgroupOf M
    have hq : IsMulCommutative (M ⧸ Z1) := by
      refine ⟨⟨fun x y => ?_⟩⟩
      induction x using QuotientGroup.induction_on with
      | _ a =>
        induction y using QuotientGroup.induction_on with
        | _ b =>
          refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
          have h1 := hMcomm (Subgroup.commutator_mem_commutator (inv_mem b.2) (inv_mem a.2))
          have e : ((a : G) * b)⁻¹ * ((b : G) * a) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
            rw [commutatorElement_def]
            group
          change ((a : G) * b)⁻¹ * ((b : G) * a) ∈ Z
          rw [e]
          exact h1
    have : Group.IsNilpotent (M ⧸ Z1) := inferInstance
    exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' Z1)
      (by rwa [QuotientGroup.ker_mk'])
  -- its Sylow subgroups are normal in `G`, hence central in `K₀`
  have hsyl : ∀ (q : ℕ) [Fact q.Prime] (P : Sylow q M), (P : Subgroup M).map M.subtype ≤ Z := by
    intro q _ P
    have hPn : (P : Subgroup M).Normal := inferInstance
    have : (P : Subgroup M).Characteristic := P.characteristic_of_normal hPn
    have hn : ((P : Subgroup M).map M.subtype).Normal := inferInstance
    have hp : IsPGroup q ((P : Subgroup M).map M.subtype) := P.isPGroup'.map M.subtype
    have hle : (P : Subgroup M).map M.subtype ≤ K0 :=
      (Subgroup.map_subtype_le _).trans hMK
    have hc := h q _ Fact.out hn hp hle
    refine le_inf hle fun x hx => Subgroup.mem_centralizer_iff.mpr fun a ha => ?_
    have h1 : ⁅a, x⁆ ∈ (⊥ : Subgroup G) := hc ▸ Subgroup.commutator_mem_commutator ha hx
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h1)
  have htop : (Z.subgroupOf M) = ⊤ := by
    refine Subgroup.index_eq_one.mp (Nat.eq_one_iff_not_exists_prime_dvd.mpr fun q hq hd => ?_)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨P⟩ : Nonempty (Sylow q M) := inferInstance
    have hle : (P : Subgroup M) ≤ Z.subgroupOf M := fun x hx =>
      Subgroup.mem_subgroupOf.mpr (hsyl q P (Subgroup.mem_map_of_mem M.subtype hx))
    exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hle))
  have hMZ : M ≤ Z := Subgroup.subgroupOf_eq_top.mp htop
  apply hNne
  have h1 : M.map π = Nb :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z) Nb
  rw [← h1, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact hMZ

/-- The series `R, [R, R], [[R, R], R], …`. -/
def series (R : Subgroup G) : ℕ → Subgroup G
  | 0 => R
  | n + 1 => ⁅series R n, R⁆

theorem series_normal (R : Subgroup G) [R.Normal] : ∀ n, (series R n).Normal
  | 0 => inferInstanceAs R.Normal
  | n + 1 => by
    have := series_normal R n
    exact inferInstanceAs (⁅series R n, R⁆).Normal

theorem series_le (R : Subgroup G) [R.Normal] : ∀ n, series R n ≤ R
  | 0 => le_rfl
  | n + 1 => Subgroup.commutator_le_right _ _

theorem series_antitone (R : Subgroup G) [R.Normal] : Antitone (series R) :=
  antitone_nat_of_succ_le fun n => by
    have := series_normal R n
    exact Subgroup.commutator_le_left _ _

theorem series_comm (R : Subgroup G) [R.Normal] (j : ℕ) :
    ∀ i, ⁅series R i, series R j⁆ ≤ series R (i + j + 1) := by
  induction j with
  | zero => exact fun i => le_rfl
  | succ j ih =>
    intro i
    have := series_normal R (i + j + 2)
    have h1 : ⁅⁅R, series R i⁆, series R j⁆ ≤ series R (i + j + 2) := by
      rw [Subgroup.commutator_comm R]
      exact (ih (i + 1)).trans (by rw [show i + 1 + j + 1 = i + j + 2 by omega])
    have h2 : ⁅⁅series R i, series R j⁆, R⁆ ≤ series R (i + j + 2) :=
      Subgroup.commutator_mono (ih i) le_rfl
    -- three subgroups, modulo the term `i + j + 2`
    let π := QuotientGroup.mk' (series R (i + j + 2))
    have bot : ∀ X : Subgroup G, X ≤ series R (i + j + 2) → X.map π = ⊥ := fun X hX => by
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have e1 := bot _ h1
    have e2 := bot _ h2
    rw [Subgroup.map_commutator, Subgroup.map_commutator] at e1 e2
    have e3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := (series R j).map π)
      (H₂ := R.map π) (H₃ := (series R i).map π) e1 e2
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at e3
    rw [show i + (j + 1) + 1 = i + j + 2 by omega, Subgroup.commutator_comm]
    exact e3

/-- Let `R` be a normal subgroup of prime-power order all of whose abelian subgroups that are normal
in `G` are central in `G`. Then `[[R, R], R] = 1`. -/
theorem class_two [Finite G] (R : Subgroup G) [R.Normal] {r : ℕ} [Fact r.Prime]
    (hR : IsPGroup r R)
    (h : ∀ A : Subgroup G, A.Normal → A ≤ R → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      A ≤ Subgroup.center G) : ⁅⁅R, R⁆, R⁆ = ⊥ := by
  classical
  have hex : ∃ n, series R n = ⊥ := by
    have := hR.isNilpotent
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp this
    have key : ∀ m, series R m ≤ (Subgroup.lowerCentralSeries (⊤ : Subgroup R) m).map
        R.subtype := by
      intro m
      induction m with
      | zero =>
        change R ≤ (⊤ : Subgroup R).map R.subtype
        rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      | succ m ih =>
        change ⁅series R m, R⁆ ≤ _
        refine (Subgroup.commutator_mono ih (show R ≤ (⊤ : Subgroup R).map R.subtype by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype])).trans ?_
        rw [← Subgroup.map_commutator]
        exact le_rfl
    refine ⟨n, eq_bot_iff.mpr ((key n).trans ?_)⟩
    rw [hn, Subgroup.map_bot]
  let m := Nat.find hex
  have hm : series R m = ⊥ := Nat.find_spec hex
  suffices h2 : m ≤ 2 by
    exact eq_bot_iff.mpr ((series_antitone R h2).trans hm.le)
  by_contra hc
  have hA : series R (m - 2) = series R (m - 2) := rfl
  have := series_normal R (m - 2)
  have hab : ⁅series R (m - 2), series R (m - 2)⁆ = ⊥ :=
    eq_bot_iff.mpr (((series_comm R (m - 2) (m - 2)).trans
      (series_antitone R (show m ≤ m - 2 + (m - 2) + 1 by omega))).trans hm.le)
  have hcen := h _ (series_normal R (m - 2)) (series_le R (m - 2)) fun a ha b hb =>
    commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hab ▸ Subgroup.commutator_mem_commutator ha hb))
  have h1 : series R (m - 1) = ⊥ := by
    rw [show m - 1 = m - 2 + 1 by omega]
    change ⁅series R (m - 2), R⁆ = ⊥
    refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b _ => ?_)
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hcen ha) b).symm
  exact Nat.find_min hex (show m - 1 < m by omega) h1

/-- A perfect group which acts on a finite abelian `r`-group by automorphisms, and trivially on the
elements of order dividing `r`, acts trivially. -/
theorem trivial_of_trivial_on_omega {J W : Type} [Group J] [Finite J] [CommGroup W] [Finite W]
    {r : ℕ} [Fact r.Prime] (hW : IsPGroup r W)
    (hJ : ⁅(⊤ : Subgroup J), (⊤ : Subgroup J)⁆ = ⊤) (ψ : J →* MulAut W)
    (hΩ : ∀ j, ∀ w : W, w ^ r = 1 → ψ j w = w) : ∀ j, ψ j = 1 := by
  have hr : r.Prime := Fact.out
  -- an element of order prime to `r` acts trivially
  have key : ∀ (g : J) (m : ℕ), m.Coprime r → ψ g ^ m = 1 → ψ g = 1 := by
    intro g m hm hgm
    have step : ∀ (k : ℕ) (w : W), w ^ r ^ k = 1 → ψ g w = w := by
      intro k
      induction k with
      | zero =>
        intro w hw
        rw [pow_zero, pow_one] at hw
        rw [hw, map_one]
      | succ k ih =>
        intro w hw
        have h1 : ψ g (w ^ r) = w ^ r := ih _ (by rwa [← pow_mul, ← pow_succ'])
        obtain ⟨y, hy⟩ : ∃ y, y = ψ g w * w⁻¹ := ⟨_, rfl⟩
        have hw' : ψ g w = y * w := by rw [hy, inv_mul_cancel_right]
        have hyr : y ^ r = 1 := by
          rw [hy, mul_pow, inv_pow, ← map_pow, h1, mul_inv_cancel]
        have hyfix : ψ g y = y := hΩ g y hyr
        have hit : ∀ i : ℕ, (ψ g ^ i) w = y ^ i * w := by
          intro i
          induction i with
          | zero => simp
          | succ i hi =>
            rw [pow_succ', MulAut.mul_apply, hi, map_mul, map_pow, hyfix, hw', pow_succ,
              mul_assoc]
        have hym : y ^ m = 1 := by
          have h2 := hit m
          rw [hgm, MulAut.one_apply] at h2
          exact mul_right_cancel (h2.symm.trans (one_mul w).symm)
        have h3 := pow_gcd_eq_one.mpr ⟨hym, hyr⟩
        rw [hm.gcd_eq_one, pow_one] at h3
        rw [hw', h3, one_mul]
    refine MulEquiv.ext fun w => ?_
    obtain ⟨k, hk⟩ := hW w
    exact step k w hk
  -- hence the image is an `r`-group, so it is solvable and perfect
  have hpg : IsPGroup r ψ.range := by
    rintro ⟨_, j, rfl⟩
    have hfin : IsOfFinOrder (ψ j) := by
      have : Finite ψ.range := inferInstance
      have h1 := isOfFinOrder_of_finite (⟨ψ j, j, rfl⟩ : ψ.range)
      exact Submonoid.isOfFinOrder_coe.mpr h1
    obtain ⟨a, m, hm, hom⟩ := Nat.exists_eq_pow_mul_and_not_dvd hfin.orderOf_pos.ne' r hr.ne_one
    refine ⟨a, Subtype.ext ?_⟩
    change ψ j ^ r ^ a = 1
    rw [← map_pow]
    refine key _ m ((hr.coprime_iff_not_dvd.mpr hm).symm) ?_
    rw [map_pow, ← pow_mul, ← hom, pow_orderOf_eq_one]
  intro j
  have hsol : Group.IsSolvable ψ.range := by
    have := hpg.isNilpotent
    infer_instance
  have hperf : ⁅(⊤ : Subgroup ψ.range), (⊤ : Subgroup ψ.range)⁆ = ⊤ := by
    have h1 := congrArg (Subgroup.map ψ.rangeRestrict) hJ
    rwa [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ ψ.rangeRestrict_surjective]
      at h1
  have htop : (⊤ : Subgroup ψ.range) = ⊥ := by
    by_contra hne
    exact (Group.IsSolvable.commutator_lt_of_ne_bot (H := (⊤ : Subgroup ψ.range)) hne).ne hperf
  have h2 : (⟨ψ j, j, rfl⟩ : ψ.range) ∈ (⊥ : Subgroup ψ.range) := htop ▸ Subgroup.mem_top _
  exact congrArg Subtype.val (Subgroup.mem_bot.mp h2)

/-- A finite `p`-group acting additively on an abelian group of exponent `p` fixes a non-zero
element, if the group is not zero. -/
theorem exists_fixed_ne_zero {Q V : Type} [Group Q] [Finite Q] [AddCommGroup V] {p : ℕ}
    [Fact p.Prime] (hQ : IsPGroup p Q) (φ : Q →* Function.End V)
    (hadd : ∀ a (u v : V), φ a (u + v) = φ a u + φ a v) (hpV : ∀ v : V, p • v = 0) (v : V)
    (hv : v ≠ 0) : ∃ w : V, w ≠ 0 ∧ ∀ a, φ a w = w := by
  have hp : p.Prime := Fact.out
  have h1 : ∀ x : V, φ 1 x = x := fun x => by
    rw [map_one]
    rfl
  have hm : ∀ a b (x : V), φ (a * b) x = φ a (φ b x) := fun a b x => by
    rw [map_mul]
    rfl
  -- the combinations of the orbit of `v` form a finite invariant group
  have := Fintype.ofFinite Q
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let ψ : Q → V →+ V := fun a => AddMonoidHom.mk' (φ a) (hadd a)
  let f : (Q → ZMod p) →+ V := AddMonoidHom.mk' (fun c => ∑ a, (c a).val • φ a v) fun c d => by
    change ∑ a, (c a + d a).val • φ a v = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ZMod.val_add, ← add_nsmul]
    conv_rhs => rw [← Nat.mod_add_div ((c a).val + (d a).val) p]
    rw [add_nsmul, mul_comm, mul_nsmul', hpV, nsmul_zero, add_zero]
  let S : AddSubgroup V := f.range
  have hSfin : Finite S := (Set.finite_range f).to_subtype
  have hstab : ∀ (a : Q) (x : V), x ∈ S → φ a x ∈ S := by
    rintro a x ⟨c, rfl⟩
    refine ⟨fun b => c (a⁻¹ * b), ?_⟩
    change ∑ b, (c (a⁻¹ * b)).val • φ b v = ψ a (∑ b, (c b).val • φ b v)
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, Equiv.coe_mulLeft, inv_mul_cancel_left, hm]
    rfl
  let act : MulAction Q S :=
    { smul := fun a x => ⟨φ a x.1, hstab a x.1 x.2⟩
      one_smul := fun x => Subtype.ext (h1 x.1)
      mul_smul := fun a b x => Subtype.ext (hm a b x.1) }
  have hvS : v ∈ S := by
    classical
    refine ⟨Pi.single 1 1, ?_⟩
    change ∑ a, ((Pi.single (M := fun _ : Q => ZMod p) 1 1 a).val) • φ a v = v
    rw [Finset.sum_eq_single 1]
    · rw [Pi.single_eq_same, ZMod.val_one, one_nsmul, h1]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, ZMod.val_zero, zero_nsmul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hdvd : p ∣ Nat.card S := by
    have hv' : (⟨v, hvS⟩ : S) ≠ 0 := fun e => hv (congrArg Subtype.val e)
    have h2 : addOrderOf (⟨v, hvS⟩ : S) = p :=
      addOrderOf_eq_prime (Subtype.ext (hpV v)) hv'
    exact h2 ▸ addOrderOf_dvd_natCard _
  have h0 : (0 : S) ∈ MulAction.fixedPoints Q S := fun a =>
    Subtype.ext (map_zero (ψ a))
  obtain ⟨w, hw, hw0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hdvd h0
  exact ⟨w.1, fun e => hw0 (Subtype.ext e.symm), fun a => congrArg Subtype.val (hw a)⟩

/-- In an irreducible representation in characteristic `p` a normal `p`-subgroup acts trivially. -/
theorem normal_pgroup_trivial {k V : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [AddCommGroup V] [Module k V] [Finite G] (ρ : Representation k G V)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (P : Subgroup G) [hPn : P.Normal] (hP : IsPGroup p P) : ∀ g ∈ P, ρ g = 1 := by
  intro g hg
  by_cases hV : ∀ v : V, v = 0
  · exact LinearMap.ext fun v => by rw [hV v, map_zero, map_zero]
  push Not at hV
  obtain ⟨v, hv⟩ := hV
  have hpS : ∀ x : V, (p : ℕ) • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
  let φ : P →* Function.End V :=
    { toFun := fun h => ⇑(ρ (h : G))
      map_one' := by
        funext x
        change ρ ((1 : P) : G) x = x
        rw [OneMemClass.coe_one, map_one]
        rfl
      map_mul' := fun a b => by
        funext x
        change ρ ((a * b : P) : G) x = ρ a (ρ b x)
        rw [MulMemClass.coe_mul, map_mul]
        rfl }
  obtain ⟨w, hw0, hw⟩ := exists_fixed_ne_zero hP φ (fun a x y => map_add (ρ (a : G)) x y) hpS v hv
  -- the fixed space is a nonzero invariant subspace
  let F : Submodule k V :=
    { carrier := {x | ∀ h ∈ P, ρ h x = x}
      zero_mem' := fun h _ => map_zero _
      add_mem' := fun {a b} ha hb h hh => by rw [map_add, ha h hh, hb h hh]
      smul_mem' := fun c a ha h hh => by rw [map_smul, ha h hh] }
  have hFinv : ∀ g, ∀ x ∈ F, ρ g x ∈ F := by
    intro g' x hx h hh
    have h1 : g'⁻¹ * h * g' ∈ P := by
      simpa using hPn.conj_mem h hh g'⁻¹
    have h2 := hx _ h1
    have e : h * g' = g' * (g'⁻¹ * h * g') := by group
    change (ρ h * ρ g') x = ρ g' x
    rw [← map_mul, e, map_mul]
    exact congrArg (ρ g') h2
  have hFne : F ≠ ⊥ := by
    intro e
    have : w ∈ F := fun h hh => hw ⟨h, hh⟩
    rw [e, Submodule.mem_bot] at this
    exact hw0 this
  have hFtop := (hirr F hFinv).resolve_left hFne
  exact LinearMap.ext fun x => (show x ∈ F from hFtop ▸ Submodule.mem_top) g hg

end LinearFCAux

end CosetCSP
