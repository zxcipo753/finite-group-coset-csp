/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.UniqueCore

/-!
# Theorem 5.2(2): the only obstruction up to dimension `19`

Let `L` be a finite perfect irreducible linear group of dimension `d ≤ 19` over the algebraic
closure of the field with `p` elements, in which factor-commutativity fails. Then `p` is odd,
`d = 16`, and the commutator `R` of two perfect lifts is an extraspecial group of order `2^9` of
plus type, normal in `L`, with `L / (R Z(L))` isomorphic to `A₅ × A₅`.

The steps: by `UniqueCore`, `[J, K]` is a `2`-group of class two whose central quotient has order
`256` and which acts irreducibly; the module analysis of `UniqueModules` then gives two groups
`A₅`, from which the centre and an elementary abelian subgroup of order `32` follow; a third socle
factor would give a second group `A₅` commuting with the first and equal to it.
-/

open scoped commutatorElement

namespace CosetCSP

namespace UniqueAux

open PermBoundAux LinearFCAux FactorAux

/-! ## Conjugation on a normalized subgroup and on its central quotient -/

section Action

variable {G H : Type} [Group G] [Group H] {R : Subgroup G}

/-- The action by conjugation of a group mapping into the normalizer of `R`. -/
def conjOn (ι : H →* G) (hn : ∀ x, ∀ r ∈ R, ι x * r * (ι x)⁻¹ ∈ R) : H →* MulAut R where
  toFun x :=
    { toFun := fun r => ⟨ι x * r * (ι x)⁻¹, hn x r r.2⟩
      invFun := fun r => ⟨(ι x)⁻¹ * r * ι x, by
        have h := hn x⁻¹ r r.2
        rwa [map_inv, inv_inv] at h⟩
      left_inv := fun r => Subtype.ext (by
        change (ι x)⁻¹ * (ι x * r * (ι x)⁻¹) * ι x = r
        group)
      right_inv := fun r => Subtype.ext (by
        change ι x * ((ι x)⁻¹ * r * ι x) * (ι x)⁻¹ = r
        group)
      map_mul' := fun a b => Subtype.ext (by
        change ι x * (a * b) * (ι x)⁻¹ = ι x * a * (ι x)⁻¹ * (ι x * b * (ι x)⁻¹)
        group) }
  map_one' := MulEquiv.ext fun r => Subtype.ext (by
    change ι 1 * r * (ι 1)⁻¹ = r
    rw [map_one, one_mul, inv_one, mul_one])
  map_mul' a b := MulEquiv.ext fun r => Subtype.ext (by
    change ι (a * b) * r * (ι (a * b))⁻¹ = ι a * (ι b * r * (ι b)⁻¹) * (ι a)⁻¹
    rw [map_mul]
    group)

/-- Automorphisms act on the central quotient. -/
def autQ (A : Type) [Group A] : MulAut A →* MulAut (A ⧸ Subgroup.center A) where
  toFun f := QuotientGroup.congr _ _ f (Subgroup.characteristic_iff_map_eq.mp inferInstance f)
  map_one' := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z => rfl
  map_mul' a b := MulEquiv.ext fun z => by
    induction z using QuotientGroup.induction_on with
    | _ z => rfl

/-- The action on the central quotient of `R`. -/
def actR (ι : H →* G) (hn : ∀ x, ∀ r ∈ R, ι x * r * (ι x)⁻¹ ∈ R) :
    H →* MulAut (R ⧸ Subgroup.center R) :=
  (autQ R).comp (conjOn ι hn)

theorem actR_mk (ι : H →* G) (hn : ∀ x, ∀ r ∈ R, ι x * r * (ι x)⁻¹ ∈ R) (x : H) (r : R) :
    actR ι hn x (QuotientGroup.mk r) = QuotientGroup.mk (conjOn ι hn x r) := rfl

end Action

/-! ## The structure of the exceptional case -/

section Structure

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G] [Finite G]
  {ρ : Representation k G V} {J K R : Subgroup G}

omit [Finite G] in
theorem le_normalizer_left (h : Sixteen ρ J K R) : J ≤ Subgroup.normalizer (R : Set G) := by
  refine Subgroup.le_normalizer_iff.mpr fun j hj r hr => ?_
  have h1 : ⁅j, r⁆ ∈ R := by
    have h2 : ⁅j, r⁆ ∈ ⁅J, R⁆ := Subgroup.commutator_mem_commutator hj hr
    rwa [Subgroup.commutator_comm, h.commJ] at h2
  have e : j * r * j⁻¹ = ⁅j, r⁆ * r := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact R.mul_mem h1 hr

omit [Finite G] in
theorem Sixteen.symm (h : Sixteen ρ J K R) : Sixteen ρ K J R :=
  ⟨(Subgroup.commutator_comm K J).trans h.comm, h.two, h.sq, h.card, h.central, h.derived,
    h.commK, h.commJ, h.irr⟩

omit [Finite G] in
/-- Commutators of elements of `R` are central. -/
theorem comm_central (h : Sixteen ρ J K R) {a b : G} (ha : a ∈ R) (hb : b ∈ R) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  h.derived (Subgroup.commutator_mem_commutator ha hb)

omit [Finite G] in
theorem center_central (h : Sixteen ρ J K R) {z : R} (hz : z ∈ Subgroup.center R) :
    (z : G) ∈ Subgroup.center G :=
  h.central ⟨z, hz, rfl⟩

omit [Finite G] in
/-- An element of `R` centralized by `J` modulo the centre of `G` is central in `R`. -/
theorem fixed_central (h : Sixteen ρ J K R) (r : R)
    (hr : ∀ j ∈ J, (r : G)⁻¹ * (j * r * j⁻¹) ∈ Subgroup.center G) : r ∈ Subgroup.center R := by
  have key : ∀ s ∈ R, ∀ j ∈ J, (r : G) * ⁅s, j⁆ = ⁅s, j⁆ * r := by
    intro s hs j hj
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_
    obtain ⟨t, htdef⟩ : ∃ t, t = j * s⁻¹ * j⁻¹ := ⟨_, rfl⟩
    have e1 : ⁅s, j⁆ = s * t := by
      rw [htdef, commutatorElement_def]
      group
    have mulr : ∀ a b c : G, ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := fun a b c => by
      simp only [commutatorElement_def]
      group
    have conj_c : ∀ (a c : G), c ∈ Subgroup.center G → a * c * a⁻¹ = c := fun a c hc => by
      rw [Subgroup.mem_center_iff.mp hc a, mul_inv_cancel_right]
    have c2 : ⁅(r : G), s⁻¹⁆ ∈ Subgroup.center G := comm_central h r.2 (R.inv_mem hs)
    have ht : ⁅(r : G), t⁆ = ⁅(r : G), s⁻¹⁆ := by
      have h1 := hr j⁻¹ (J.inv_mem hj)
      rw [inv_inv] at h1
      have e2 : ⁅(r : G), t⁆ = j * ⁅j⁻¹ * (r : G) * j, s⁻¹⁆ * j⁻¹ := by
        rw [htdef]
        simp only [commutatorElement_def]
        group
      have e3 : j⁻¹ * (r : G) * j = r * ((r : G)⁻¹ * (j⁻¹ * r * j)) := by group
      rw [e2, e3, commutator_mul_central _ _ _ h1, conj_c j _ c2]
    have t_mem : t ∈ R := by
      have h1 : j * s⁻¹ * j⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.mp
        (le_normalizer_left h hj) s⁻¹).mp (R.inv_mem hs)
      exact htdef ▸ h1
    rw [e1, mulr, conj_c s _ (comm_central h r.2 t_mem), ht]
    have h2 := mulr (r : G) s s⁻¹
    rw [mul_inv_cancel, commutatorElement_one_right, conj_c s _ c2] at h2
    exact h2.symm
  have hle : R ≤ Subgroup.centralizer ({(r : G)} : Set G) := by
    conv_lhs => rw [← h.commJ]
    refine Subgroup.commutator_le.mpr fun s hs j hj => Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ rfl
    exact key s hs j hj
  refine Subgroup.mem_center_iff.mpr fun s => Subtype.ext ?_
  exact (Subgroup.mem_centralizer_iff.mp (hle s.2) r rfl).symm

omit [Finite G] in
/-- The central quotient of `R` is commutative. -/
theorem quot_comm (h : Sixteen ρ J K R) (a b : R ⧸ Subgroup.center R) : a * b = b * a := by
  refine commutatorElement_eq_one_iff_mul_comm.mp ?_
  induction a using QuotientGroup.induction_on with
  | _ a =>
    induction b using QuotientGroup.induction_on with
    | _ b =>
      change QuotientGroup.mk' (Subgroup.center R) ⁅a, b⁆ = 1
      refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_)
      exact Subgroup.mem_center_iff.mp (comm_central h a.2 b.2) y

/-- The two groups of automorphisms of the central quotient of `R` induced by `J` and `K`. -/
theorem action_facts (h : Sixteen ρ J K R) {H : Type} [Group H] (ι : H →* G)
    (hι : Function.Injective ι) (hn : ∀ x, ∀ r ∈ R, ι x * r * (ι x)⁻¹ ∈ R) (hJ : J ≤ ι.range)
    (hK : K ≤ ι.range) (hJp : ⁅J, J⁆ = J) (hKp : ⁅K, K⁆ = K) :
    let α := actR ι hn
    let X := (J.comap ι).map α
    let Y := (K.comap ι).map α
    (∀ x, ι x ∈ R → α x = 1) ∧ (∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) ∧
      (Nonempty (X ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 X) ≤ 5) ∧
      (Nonempty (Y ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 Y) ≤ 5) ∧
      (∀ S : Subgroup (R ⧸ Subgroup.center R), (∀ x ∈ X, ∀ w ∈ S, x w ∈ S) →
        (∀ y ∈ Y, ∀ w ∈ S, y w ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∃ U : Subgroup (R ⧸ Subgroup.center R), Nat.card U = 16 ∧
        ∀ v ∈ U, ∀ w ∈ U, v ≠ 1 → w ≠ 1 → ∃ x ∈ X, x v = w) ∧
      ∀ y ∈ Y, y ^ 2 ≠ 1 → ∀ w, y w = w → w = 1 := by
  intro α X Y
  let _ : CommGroup (R ⧸ Subgroup.center R) :=
    { (inferInstance : Group (R ⧸ Subgroup.center R)) with mul_comm := quot_comm h }
  have hW : ∀ w : R ⧸ Subgroup.center R, w ^ 2 = 1 := fun w => by
    induction w using QuotientGroup.induction_on with
    | _ w =>
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (h.sq w)
  have hR : ∀ x, ι x ∈ R → α x = 1 := by
    intro x hx
    refine MulEquiv.ext fun w => ?_
    induction w using QuotientGroup.induction_on with
    | _ w =>
      have e : conjOn ι hn x w = ⟨ι x, hx⟩ * w * ⟨ι x, hx⟩⁻¹ := rfl
      change (QuotientGroup.mk (conjOn ι hn x w) : R ⧸ Subgroup.center R) = QuotientGroup.mk w
      rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        mul_comm (QuotientGroup.mk (⟨ι x, hx⟩ : R) : R ⧸ Subgroup.center R),
        mul_inv_cancel_right]
  have comm : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 : ι ⁅x, y⁆ ∈ R := by
      rw [map_commutatorElement, ← h.comm]
      exact Subgroup.commutator_mem_commutator hx hy
    have h2 := hR _ h1
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
  have perf : ∀ A : Subgroup G, A ≤ ι.range → ⁅A, A⁆ = A →
      ⁅(A.comap ι).map α, (A.comap ι).map α⁆ = (A.comap ι).map α := by
    intro A hA hAp
    have h1 : (A.comap ι).map ι = A := Subgroup.map_comap_eq_self hA
    have h2 : ⁅A.comap ι, A.comap ι⁆ = A.comap ι :=
      Subgroup.map_injective hι (by rw [Subgroup.map_commutator, h1, hAp])
    rw [← Subgroup.map_commutator, h2]
  have fixed : ∀ A B : Subgroup G, Sixteen ρ A B R → A ≤ ι.range →
      ∀ w : R ⧸ Subgroup.center R, (∀ x ∈ (A.comap ι).map α, x w = w) → w = 1 := by
    intro A B hs hA w hw
    induction w using QuotientGroup.induction_on with
    | _ w =>
      refine (QuotientGroup.eq_one_iff _).mpr (fixed_central hs w fun a ha => ?_)
      obtain ⟨x, rfl⟩ := hA ha
      have h1 : (QuotientGroup.mk (conjOn ι hn x w) : R ⧸ Subgroup.center R) =
          QuotientGroup.mk w := hw _ ⟨x, ha, rfl⟩
      have h2 := (QuotientGroup.eq (s := Subgroup.center R)).mp h1.symm
      exact center_central hs h2
  have hp := pair_on_group (W := R ⧸ Subgroup.center R) h.card hW X Y (perf J hJ hJp)
    (perf K hK hKp) comm (fixed J K h hJ) (fixed K J h.symm hK)
  exact ⟨hR, comm, hp⟩

/-- The centre of `R` is its derived subgroup. -/
theorem center_eq_commutator (h : Sixteen ρ J K R) (hP : Pair J K) :
    Subgroup.center R = commutator R := by
  have hle : commutator R ≤ Subgroup.center R := by
    rw [commutator_def]
    refine Subgroup.commutator_le.mpr fun a _ b _ => Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext ?_
    exact Subgroup.mem_center_iff.mp (comm_central h a.2 b.2) y
  refine le_antisymm ?_ hle
  let N := Subgroup.normalizer (R : Set G)
  have hn : ∀ x : N, ∀ r ∈ R, N.subtype x * r * (N.subtype x)⁻¹ ∈ R := fun x r hr =>
    (Subgroup.mem_normalizer_iff.mp x.2 r).mp hr
  have hJN : J ≤ N := le_normalizer_left h
  have hKN : K ≤ N := le_normalizer_left h.symm
  obtain ⟨hR, -, -, ⟨⟨eY⟩, -⟩, -, -, hfix⟩ := action_facts h N.subtype N.subtype_injective hn
    (by rwa [Subgroup.range_subtype]) (by rwa [Subgroup.range_subtype]) hP.perfJ hP.perfK
  let α := actR N.subtype hn
  -- an element of `K` of odd order without fixed points on the central quotient
  obtain ⟨k, hkK, hkodd, hkfix⟩ : ∃ k : N, (k : G) ∈ K ∧ (orderOf k).Coprime 2 ∧
      ∀ w, α k w = w → w = 1 := by
    have h60 : Nat.card ((K.comap N.subtype).map α) = 60 := by
      rw [Nat.card_congr eY.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := (K.comap N.subtype).map α) 5
      (by rw [h60]; norm_num)
    obtain ⟨k0, hk0, e⟩ := y.2
    have hy5 : orderOf (α k0) = 5 := by rw [e, Subgroup.orderOf_coe, hy]
    obtain ⟨a, m, hm, hom⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos k0).ne' 2
      Nat.prime_two.ne_one
    refine ⟨k0 ^ 2 ^ a, pow_mem (show (k0 : G) ∈ K from hk0) _, ?_, fun w hw => ?_⟩
    · rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) (hom ▸ dvd_mul_right _ _), hom,
        Nat.mul_div_cancel_left _ (pow_pos two_pos a)]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm).symm
    · have hmem : α (k0 ^ 2 ^ a) ∈ (K.comap N.subtype).map α :=
        ⟨_, pow_mem hk0 _, rfl⟩
      refine hfix _ hmem (fun h2 => ?_) w hw
      rw [map_pow, ← pow_mul, ← pow_succ] at h2
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [hy5] at h3
      have h4 := Nat.prime_five.dvd_of_dvd_pow h3
      omega
  let β : N → MulAut (Abelianization R) := fun x => (conjOn N.subtype hn x).abelianizationCongr
  have β_of : ∀ x r, β x (Abelianization.of r) = Abelianization.of (conjOn N.subtype hn x r) :=
    fun _ _ => rfl
  have ind : ∀ (P : Abelianization R → Prop) (z), (∀ r, P (Abelianization.of r)) → P z :=
    fun P z hP => QuotientGroup.induction_on z hP
  -- conjugation by `J` and by `k` commute on the abelianization
  have βcomm : ∀ j : N, (j : G) ∈ J → ∀ z, β j (β k z) = β k (β j z) := by
    intro j hj z
    refine ind (fun z => β j (β k z) = β k (β j z)) z fun r => ?_
    have hc : N.subtype ⁅j, k⁆ ∈ R := by
      rw [map_commutatorElement, ← h.comm]
      exact Subgroup.commutator_mem_commutator hj hkK
    have e : conjOn N.subtype hn j (conjOn N.subtype hn k r) =
        ⟨_, hc⟩ * conjOn N.subtype hn k (conjOn N.subtype hn j r) * ⟨_, hc⟩⁻¹ := by
      refine Subtype.ext ?_
      change (j : G) * (k * r * (k : G)⁻¹) * (j : G)⁻¹ =
        ⁅(j : G), (k : G)⁆ * (k * (j * r * (j : G)⁻¹) * (k : G)⁻¹) * ⁅(j : G), (k : G)⁆⁻¹
      simp only [commutatorElement_def]
      group
    rw [β_of, β_of, β_of, β_of, e, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  let δ : Abelianization R →* Abelianization R :=
    (β k).toMonoidHom / MonoidHom.id (Abelianization R)
  have δ_apply : ∀ z, δ z = β k z / z := fun _ => rfl
  let Z : Subgroup (Abelianization R) := (Subgroup.center R).map Abelianization.of
  have fixZ : ∀ x : N, ∀ z ∈ Z, β x z = z := by
    rintro x _ ⟨c, hc, rfl⟩
    rw [β_of]
    congr 1
    refine Subtype.ext ?_
    change (x : G) * c * (x : G)⁻¹ = c
    rw [Subgroup.mem_center_iff.mp (center_central h hc) x, mul_inv_cancel_right]
  let _ : CommGroup (R ⧸ Subgroup.center R) :=
    { (inferInstance : Group (R ⧸ Subgroup.center R)) with mul_comm := quot_comm h }
  let π : Abelianization R →* R ⧸ Subgroup.center R :=
    Abelianization.lift (QuotientGroup.mk' (Subgroup.center R))
  have π_of : ∀ r, π (Abelianization.of r) = QuotientGroup.mk r := fun _ => rfl
  have πβ : ∀ z, π (β k z) = α k (π z) := by
    intro z
    refine ind (fun z => π (β k z) = α k (π z)) z fun r => ?_
    rw [β_of, π_of, π_of]
    rfl
  have hker : δ.ker = Z := by
    refine le_antisymm (fun z hz => ?_) fun z hz => ?_
    · have h1 : β k z = z := div_eq_one.mp ((δ_apply z).symm.trans hz)
      have h2 : π z = 1 := hkfix _ (by rw [← πβ, h1])
      revert h2
      refine ind (fun z => π z = 1 → z ∈ Z) z fun r hr => ?_
      exact ⟨r, (QuotientGroup.eq_one_iff _).mp hr, rfl⟩
    · refine MonoidHom.mem_ker.mpr ?_
      rw [δ_apply, fixZ k z hz, div_self']
  have two_group : IsPGroup 2 (Abelianization R) := h.two.to_quotient _
  have hdis : Disjoint δ.range Z := by
    refine Subgroup.disjoint_def.mpr fun {t} ht htZ => ?_
    obtain ⟨z, rfl⟩ := ht
    have h1 : β k z = δ z * z := by rw [δ_apply, div_mul_cancel]
    have hit : ∀ n : ℕ, ∀ r, z = Abelianization.of r →
        Abelianization.of (conjOn N.subtype hn (k ^ n) r) = δ z ^ n * z := by
      intro n r hr
      induction n with
      | zero => rw [pow_zero, map_one, pow_zero, one_mul, hr]; rfl
      | succ n ih =>
        rw [pow_succ', map_mul, MulAut.mul_apply, ← β_of, ih, map_mul, map_pow,
          fixZ k _ htZ, h1, ← mul_assoc, ← pow_succ]
    have h2 : δ z ^ orderOf k = 1 := by
      obtain ⟨r, hr⟩ : ∃ r, z = Abelianization.of r :=
        ind (fun z => ∃ r, z = Abelianization.of r) z fun r => ⟨r, rfl⟩
      have h3 := hit (orderOf k) r hr
      rw [pow_orderOf_eq_one, map_one] at h3
      change Abelianization.of r = _ at h3
      rw [← hr] at h3
      exact right_eq_mul.mp h3
    obtain ⟨a, ha⟩ := two_group (δ z)
    have h3 := pow_gcd_eq_one.mpr ⟨h2, ha⟩
    rwa [(Nat.Coprime.pow_right a hkodd).gcd_eq_one, pow_one] at h3
  have hsup : δ.range ⊔ Z = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (le_antisymm (Subgroup.card_le_card_group _) ?_)
    have h1 : Nat.card (Abelianization R) = Nat.card δ.range * Nat.card Z := by
      rw [← hker, ← Subgroup.index_ker, mul_comm, Subgroup.card_mul_index]
    rw [h1, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun x : δ.range × Z =>
      (⟨x.1.1 * x.2.1, Subgroup.mul_mem_sup x.1.2 x.2.2⟩ : (δ.range ⊔ Z : Subgroup _)))
      fun x y e => ?_
    exact Subgroup.mul_injective_of_disjoint hdis (congrArg Subtype.val e)
  have hall : R ≤ (δ.range.comap Abelianization.of).map R.subtype := by
    conv_lhs => rw [← h.commJ]
    refine Subgroup.commutator_le.mpr fun s hs j hj => ?_
    let jn : N := ⟨j, hJN hj⟩
    have hmem : ⁅s, j⁆ ∈ R := by
      have h1 : ⁅s, j⁆ ∈ ⁅R, J⁆ := Subgroup.commutator_mem_commutator hs hj
      rwa [h.commJ] at h1
    refine ⟨⟨⁅s, j⁆, hmem⟩, ?_, rfl⟩
    change Abelianization.of (⟨⁅s, j⁆, hmem⟩ : R) ∈ δ.range
    obtain ⟨u, hu⟩ : ∃ u, u = Abelianization.of (⟨s, hs⟩⁻¹ : R) := ⟨_, rfl⟩
    have e : (⟨⁅s, j⁆, hmem⟩ : R) = ⟨s, hs⟩ * conjOn N.subtype hn jn ⟨s, hs⟩⁻¹ := by
      refine Subtype.ext ?_
      change ⁅s, j⁆ = s * (j * s⁻¹ * j⁻¹)
      rw [commutatorElement_def]
      group
    have e' : Abelianization.of (⟨⁅s, j⁆, hmem⟩ : R) = β jn u / u := by
      rw [e, map_mul, ← β_of, ← hu, div_eq_mul_inv, hu, map_inv Abelianization.of, inv_inv,
        mul_comm]
    obtain ⟨a, ha, t, ht, hat⟩ := Subgroup.mem_sup_of_normal_right.mp
      (hsup ▸ Subgroup.mem_top u : u ∈ δ.range ⊔ Z)
    have h1 : β jn u / u = β jn a / a := by
      rw [← hat, map_mul, fixZ jn t ht, mul_div_mul_right_eq_div]
    obtain ⟨b, hb⟩ := ha
    have h2 : β jn a ∈ δ.range := by
      refine ⟨β jn b, ?_⟩
      rw [← hb, δ_apply, δ_apply, map_div, βcomm jn hj]
    rw [e', h1]
    exact div_mem h2 ⟨b, hb⟩
  have htop : δ.range = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    refine ind (fun z => z ∈ δ.range) z fun r => ?_
    obtain ⟨r', hr', e⟩ := hall r.2
    have : r' = r := Subtype.ext e
    exact this ▸ hr'
  intro c hc
  have hZ : Abelianization.of c ∈ Z := ⟨c, hc, rfl⟩
  have h1 : Abelianization.of c = 1 :=
    Subgroup.disjoint_def.mp hdis (htop ▸ Subgroup.mem_top _) hZ
  rw [← Abelianization.ker_of]
  exact h1

/-- The centre of `R` has order `2`. -/
theorem card_center [IsAlgClosed k] [FiniteDimensional k V] (h : Sixteen ρ J K R)
    (hP : Pair J K) (hρ : Function.Injective ρ) :
    Nat.card (Subgroup.center R) = 2 ∧ ∀ z ∈ Subgroup.center R, z ^ 2 = 1 := by
  have hcard := h.card
  have hc := center_eq_commutator h hP
  have hne : Subgroup.center R ≠ ⊥ := by
    intro h0
    have hab : ∀ a b : R, a * b = b * a := fun a b => by
      refine commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp ?_)
      rw [← h0, hc, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    have htop : Subgroup.center R = ⊤ :=
      eq_top_iff.mpr fun a _ => Subgroup.mem_center_iff.mpr fun b => hab b a
    have : Subsingleton (R ⧸ Subgroup.center R) := ⟨fun x y => by
      induction x using QuotientGroup.induction_on with
      | _ x =>
        induction y using QuotientGroup.induction_on with
        | _ y => exact QuotientGroup.eq.mpr (htop ▸ Subgroup.mem_top _)⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  have two : ∀ z ∈ Subgroup.center R, z ^ 2 = 1 := by
    let S : Subgroup R :=
      { carrier := {z | z ∈ Subgroup.center R ∧ z ^ 2 = 1}
        one_mem' := ⟨one_mem _, one_pow _⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
          rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hb.1 a), ha.2, hb.2, one_mul]⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have : commutator R ≤ S := by
      rw [commutator_def]
      refine Subgroup.commutator_le.mpr fun a _ b _ => ?_
      have hab : ⁅a, b⁆ ∈ Subgroup.center R := by
        rw [hc, commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      refine ⟨hab, ?_⟩
      have e : ⁅a * a, b⁆ = a * ⁅a, b⁆ * a⁻¹ * ⁅a, b⁆ := by
        simp only [commutatorElement_def]
        group
      have h1 : ⁅a * a, b⁆ = 1 := by
        refine commutatorElement_eq_one_iff_mul_comm.mpr ?_
        rw [← pow_two]
        exact (Subgroup.mem_center_iff.mp (h.sq a) b).symm
      rw [h1, Subgroup.mem_center_iff.mp hab a, mul_inv_cancel_right, ← pow_two] at e
      exact e.symm
    intro z hz
    exact (this (hc ▸ hz)).2
  have : Nontrivial V := by
    by_contra hv
    rw [not_nontrivial_iff_subsingleton] at hv
    refine hne (eq_bot_iff.mpr fun z _ => Subgroup.mem_bot.mpr (Subtype.ext (hρ ?_)))
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  let ρR : Representation k R V := ρ.comp R.subtype
  have scal : ∀ z ∈ Subgroup.center R, z ≠ 1 → ρR z = (-1 : k) • (1 : Module.End k V) := by
    intro z hz hz1
    obtain ⟨c, hcz⟩ := central_scalar ρR
      (fun W hW => h.irr W fun r hr v hv => hW ⟨r, hr⟩ v hv) z hz
    have h1 : (c * c) • (1 : Module.End k V) = (1 : k) • 1 := by
      have h2 : ρR (z ^ 2) = 1 := by rw [two z hz, map_one]
      rw [map_pow, hcz, pow_two, smul_mul_smul_comm, one_mul] at h2
      rw [h2, one_smul]
    have h2 : c * c = 1 := smul_left_injective k (one_ne_zero (α := Module.End k V)) h1
    rcases mul_self_eq_one_iff.mp h2 with h3 | h3
    · refine absurd (Subtype.ext (hρ ?_)) hz1
      change ρR z = ρ 1
      rw [hcz, h3, one_smul, map_one]
    · rw [hcz, h3]
  obtain ⟨z0, hz0, hz01⟩ := (Subgroup.center R).bot_or_exists_ne_one.resolve_left hne
  refine ⟨?_, two⟩
  refine Nat.card_eq_two_iff.mpr ⟨1, ⟨z0, hz0⟩, fun e => hz01 (congrArg Subtype.val e).symm, ?_⟩
  refine Set.eq_univ_iff_forall.mpr fun z => ?_
  by_cases hz : (z : R) = 1
  · exact Or.inl (Subtype.ext hz)
  refine Or.inr (Subtype.ext (Subtype.ext (hρ ?_)))
  exact (scal z z.2 hz).trans (scal z0 hz0 hz01).symm

/-- `R` contains an elementary abelian subgroup of order `32`. -/
theorem exists_elementary [IsAlgClosed k] [FiniteDimensional k V] (h : Sixteen ρ J K R)
    (hP : Pair J K) (hρ : Function.Injective ρ) :
    ∃ A : Subgroup R, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      Nat.card A = 2 ^ 5 := by
  obtain ⟨hZ, two⟩ := card_center h hP hρ
  let N := Subgroup.normalizer (R : Set G)
  have hn : ∀ x : N, ∀ r ∈ R, N.subtype x * r * (N.subtype x)⁻¹ ∈ R := fun x r hr =>
    (Subgroup.mem_normalizer_iff.mp x.2 r).mp hr
  have hJN : J ≤ N := le_normalizer_left h
  have hKN : K ≤ N := le_normalizer_left h.symm
  obtain ⟨-, -, -, -, -, ⟨U, hU, htr⟩, -⟩ := action_facts h N.subtype N.subtype_injective hn
    (by rwa [Subgroup.range_subtype]) (by rwa [Subgroup.range_subtype]) hP.perfJ hP.perfK
  let _ : CommGroup (R ⧸ Subgroup.center R) :=
    { (inferInstance : Group (R ⧸ Subgroup.center R)) with mul_comm := quot_comm h }
  have hW : ∀ w : R ⧸ Subgroup.center R, w ^ 2 = 1 := fun w => by
    induction w using QuotientGroup.induction_on with
    | _ w =>
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (h.sq w)
  let π := QuotientGroup.mk' (Subgroup.center R)
  let A : Subgroup R := U.comap π
  have hAcard : Nat.card A = 2 ^ 5 := by
    let f : A →* U := π.subgroupComap U
    have fs : Function.Surjective f :=
      π.subgroupComap_surjective_of_surjective U (QuotientGroup.mk'_surjective _)
    have hk : Nat.card f.ker = 2 := by
      rw [← hZ]
      have mem : ∀ x : f.ker, ((x : A) : R) ∈ Subgroup.center R := fun x =>
        (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2)
      have inA : ∀ z ∈ Subgroup.center R, z ∈ A := fun z hz => by
        change π z ∈ U
        rw [show π z = 1 from (QuotientGroup.eq_one_iff _).mpr hz]
        exact one_mem _
      refine Nat.card_congr
        { toFun := fun x => ⟨((x : A) : R), mem x⟩
          invFun := fun z => ⟨⟨z, inA z z.2⟩,
            MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr z.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h1 := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr fs, Subgroup.card_top, hk, hU] at h1
    rw [← h1]
    norm_num
  -- squares are the same on `A` outside the centre
  have sq_eq : ∀ a ∈ A, ∀ b ∈ A, π a ≠ 1 → π b ≠ 1 → b ^ 2 = a ^ 2 := by
    intro a ha b hb ha1 hb1
    obtain ⟨x, ⟨j, hj, rfl⟩, hx⟩ := htr (π a) ha (π b) hb ha1 hb1
    obtain ⟨c, hcdef⟩ : ∃ c, c = conjOn N.subtype hn j a := ⟨_, rfl⟩
    have h1 : π c = π b := by
      rw [hcdef]
      exact hx
    have h2 : c⁻¹ * b ∈ Subgroup.center R := QuotientGroup.eq.mp h1
    have h3 : b = c * (c⁻¹ * b) := (mul_inv_cancel_left _ _).symm
    have h4 : b ^ 2 = c ^ 2 := by
      conv_lhs => rw [h3]
      rw [Commute.mul_pow (Subgroup.mem_center_iff.mp h2 c), two _ h2, mul_one]
    rw [h4, hcdef, ← map_pow]
    refine Subtype.ext ?_
    change (j : G) * ((a ^ 2 : R) : G) * (j : G)⁻¹ = ((a ^ 2 : R) : G)
    rw [Subgroup.mem_center_iff.mp (center_central h (h.sq a)) j, mul_inv_cancel_right]
  have hsq : ∀ a ∈ A, a ^ 2 = 1 := by
    intro a ha
    by_cases ha1 : π a = 1
    · exact two a ((QuotientGroup.eq_one_iff _).mp ha1)
    by_contra hs
    classical
    have pick : ∀ F : Finset (R ⧸ Subgroup.center R), F.card ≤ 4 → ∃ w ∈ U, w ∉ F := by
      intro F hF
      by_contra hcon
      push Not at hcon
      have h1 : Nat.card U ≤ F.card := by
        refine (Nat.card_le_card_of_injective (fun u : U => (⟨u, hcon u u.2⟩ : F))
          fun x y e => Subtype.ext (congrArg (fun z : F => (z : R ⧸ Subgroup.center R)) e)).trans
          (by simp)
      omega
    obtain ⟨u, huU, huF⟩ := pick {1} (by simp)
    obtain ⟨v, hvU, hvF⟩ := pick {1, u} (Finset.card_le_two.trans (by omega))
    obtain ⟨w, hwU, hwF⟩ := pick {1, u, v, u * v} Finset.card_le_four
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huF hvF hwF
    have inv : ∀ z : R ⧸ Subgroup.center R, z⁻¹ = z := fun z =>
      inv_eq_of_mul_eq_one_left (by rw [← pow_two, hW])
    have ne_mul : ∀ y z : R ⧸ Subgroup.center R, z ≠ y → y * z ≠ 1 := fun y z hyz e =>
      hyz ((eq_inv_of_mul_eq_one_right e).trans (inv y))
    obtain ⟨a1, ha1'⟩ := QuotientGroup.mk'_surjective (Subgroup.center R) u
    obtain ⟨b1, hb1'⟩ := QuotientGroup.mk'_surjective (Subgroup.center R) v
    obtain ⟨c1, hc1'⟩ := QuotientGroup.mk'_surjective (Subgroup.center R) w
    have inA : ∀ y : R, π y ∈ U → y ∈ A := fun y hy => hy
    have ha1A : a1 ∈ A := inA a1 (ha1' ▸ huU)
    have hb1A : b1 ∈ A := inA b1 (hb1' ▸ hvU)
    have hc1A : c1 ∈ A := inA c1 (hc1' ▸ hwU)
    -- every element of `A` outside the centre has square `a ^ 2`
    have all : ∀ y ∈ A, π y ≠ 1 → y ^ 2 = a ^ 2 := fun y hy hy1 => sq_eq a ha y hy ha1 hy1
    have s2 : a ^ 2 * a ^ 2 = 1 := by
      rw [← pow_two]
      exact two _ (h.sq a)
    have comm_s : ∀ x ∈ A, ∀ y ∈ A, π x ≠ 1 → π y ≠ 1 → π x * π y ≠ 1 → ⁅x⁻¹, y⁆ = a ^ 2 := by
      intro x hx y hy h1 h2 h3
      have e : (x * y) ^ 2 = x ^ 2 * ⁅x⁻¹, y⁆ * y ^ 2 := by
        simp only [commutatorElement_def, pow_two]
        group
      rw [all x hx h1, all y hy h2, all (x * y) (mul_mem hx hy) (by rwa [map_mul])] at e
      have h4 : a ^ 2 * 1 = a ^ 2 * (⁅x⁻¹, y⁆ * a ^ 2) := by
        rw [mul_one, ← mul_assoc]
        exact e
      have h5 := mul_left_cancel h4
      exact mul_right_cancel (h5.symm.trans s2.symm)
    have hbc : π (b1 * c1) = v * w := by rw [map_mul, hb1', hc1']
    have n1 : u ≠ 1 := huF
    have n2 : v ≠ 1 := hvF.1
    have n3 : w ≠ 1 := hwF.1
    have n4 : u * v ≠ 1 := ne_mul u v hvF.2
    have n5 : u * w ≠ 1 := ne_mul u w hwF.2.1
    have n6 : v * w ≠ 1 := ne_mul v w hwF.2.2.1
    have n7 : u * (v * w) ≠ 1 := by
      rw [← mul_assoc]
      exact ne_mul (u * v) w hwF.2.2.2
    have c_ab := comm_s a1 ha1A b1 hb1A (ha1' ▸ n1) (hb1' ▸ n2)
      (by rw [ha1', hb1']; exact n4)
    have c_ac := comm_s a1 ha1A c1 hc1A (ha1' ▸ n1) (hc1' ▸ n3)
      (by rw [ha1', hc1']; exact n5)
    have c_abc := comm_s a1 ha1A (b1 * c1) (mul_mem hb1A hc1A) (ha1' ▸ n1) (hbc ▸ n6)
      (by rw [ha1', hbc]; exact n7)
    have e : ⁅a1⁻¹, b1 * c1⁆ = ⁅a1⁻¹, b1⁆ * (b1 * ⁅a1⁻¹, c1⁆ * b1⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [c_abc, c_ab, c_ac, Subgroup.mem_center_iff.mp (h.sq a) b1, mul_inv_cancel_right,
      s2] at e
    exact hs e
  refine ⟨A, hsq, fun a ha b hb => ?_, hAcard⟩
  have inv : ∀ y ∈ A, y⁻¹ = y := fun y hy =>
    inv_eq_of_mul_eq_one_left (by rw [← pow_two, hsq y hy])
  calc a * b = (a * b)⁻¹ := (inv _ (mul_mem ha hb)).symm
    _ = b * a := by rw [mul_inv_rev, inv a ha, inv b hb]

omit [Finite G] in
/-- An element commuting with `R` is central. -/
theorem central_of_commute [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (h : Sixteen ρ J K R) (hρ : Function.Injective ρ) (g : G) (hg : ∀ r ∈ R, r * g = g * r) :
    g ∈ Subgroup.center G := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ρ g)
  obtain ⟨u, hu, hu0⟩ := ha.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hu
  let W : Submodule k V := LinearMap.ker (ρ g - a • LinearMap.id)
  have hW : ∀ v, v ∈ W ↔ ρ g v = a • v := fun v => by simp [W, sub_eq_zero]
  have hinv : ∀ r ∈ R, ∀ v ∈ W, ρ r v ∈ W := fun r hr v hv => by
    rw [hW] at hv ⊢
    have e : ρ g (ρ r v) = ρ r (ρ g v) := by
      rw [← Module.End.mul_apply, ← map_mul, ← hg r hr, map_mul, Module.End.mul_apply]
    rw [e, hv, map_smul]
  have htop : W = ⊤ := (h.irr W hinv).resolve_left fun e => hu0 (by
    have := (hW u).mpr hu
    rwa [e, Submodule.mem_bot] at this)
  have hsc : ρ g = a • (1 : Module.End k V) :=
    LinearMap.ext fun v => (hW v).mp (htop ▸ Submodule.mem_top)
  refine Subgroup.mem_center_iff.mpr fun y => hρ ?_
  rw [map_mul, map_mul, hsc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- An element acting trivially on the central quotient of `R` acts on `R` as an element of `R`
does. -/
theorem exists_inner (h : Sixteen ρ J K R) (hZ : Nat.card (Subgroup.center R) = 2) (g : G)
    (hg : ∀ r : R, ∃ z ∈ Subgroup.center R, g * (r : G) * g⁻¹ = r * z) :
    ∃ s ∈ R, ∀ r ∈ R, r * (s⁻¹ * g) = s⁻¹ * g * r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CommGroup (R ⧸ Subgroup.center R) :=
    { (inferInstance : Group (R ⧸ Subgroup.center R)) with mul_comm := quot_comm h }
  have hW : ∀ w : R ⧸ Subgroup.center R, w ^ 2 = 1 := fun w => by
    induction w using QuotientGroup.induction_on with
    | _ w =>
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (h.sq w)
  have mem : ∀ s r : R, ⁅s, r⁆ ∈ Subgroup.center R := fun s r =>
    Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_center_iff.mp (comm_central h s.2 r.2) y)
  have mulr : ∀ s a b : R, ⁅s, a * b⁆ = ⁅s, a⁆ * ⁅s, b⁆ := fun s a b => by
    have e : ⁅s, a * b⁆ = ⁅s, a⁆ * (a * ⁅s, b⁆ * a⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e, Subgroup.mem_center_iff.mp (mem s b) a, mul_inv_cancel_right]
  have central_right : ∀ s z : R, z ∈ Subgroup.center R → ⁅s, z⁆ = 1 := fun s z hz =>
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz s)
  let χ : R → (R ⧸ Subgroup.center R →* Subgroup.center R) := fun s =>
    QuotientGroup.lift (Subgroup.center R)
      (MonoidHom.mk' (fun r => (⟨⁅s, r⁆, mem s r⟩ : Subgroup.center R)) fun a b =>
        Subtype.ext (mulr s a b))
      fun z hz => MonoidHom.mem_ker.mpr (Subtype.ext (central_right s z hz))
  let Φ : R ⧸ Subgroup.center R → (R ⧸ Subgroup.center R →* Subgroup.center R) :=
    fun w => Quotient.liftOn' w χ fun a b hab => by
      refine MonoidHom.ext fun x => ?_
      induction x using QuotientGroup.induction_on with
      | _ x =>
        refine Subtype.ext ?_
        change ⁅a, x⁆ = ⁅b, x⁆
        obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center R, b = a * z :=
          ⟨_, QuotientGroup.leftRel_apply.mp hab, (mul_inv_cancel_left _ _).symm⟩
        have hzx : z * x = x * z := (Subgroup.mem_center_iff.mp hz x).symm
        simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
        rw [← mul_assoc z x, hzx, mul_assoc x z, mul_inv_cancel_left]
  have Φ_inj : Function.Injective Φ := by
    intro a b hab
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b =>
        refine QuotientGroup.eq.mpr (Subgroup.mem_center_iff.mpr fun x => ?_)
        have h1 : ⁅a, x⁆ = ⁅b, x⁆ := congrArg Subtype.val
          (DFunLike.congr_fun hab (QuotientGroup.mk x))
        simp only [commutatorElement_def] at h1
        have h2 : a * x * a⁻¹ = b * x * b⁻¹ := mul_right_cancel h1
        calc x * (a⁻¹ * b) = a⁻¹ * (a * x * a⁻¹) * b := by group
          _ = a⁻¹ * b * x := by rw [h2]; group
  -- there are only `256` homomorphisms into the centre
  let : Module (ZMod 2) (Additive (R ⧸ Subgroup.center R)) :=
    AddCommGroup.zmodModule fun w => hW w.toMul
  have : Finite (Additive (R ⧸ Subgroup.center R)) :=
    Finite.of_equiv _ Additive.ofMul
  let ε : Subgroup.center R ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2) hZ (by simp)
  let ψ : (R ⧸ Subgroup.center R →* Subgroup.center R) →
      Module.Dual (ZMod 2) (Additive (R ⧸ Subgroup.center R)) := fun f =>
    (AddMonoidHom.mk' (fun w : Additive (R ⧸ Subgroup.center R) =>
      Multiplicative.toAdd (ε (f w.toMul))) fun a b => by
        change Multiplicative.toAdd (ε (f (a.toMul * b.toMul))) = _
        rw [map_mul, map_mul]
        rfl).toZModLinearMap 2
  have ψ_inj : Function.Injective ψ := fun f f' e => MonoidHom.ext fun w => by
    have h1 := LinearMap.congr_fun e (Additive.ofMul w)
    exact ε.injective (Multiplicative.toAdd.injective h1)
  have : Finite (Module.Dual (ZMod 2) (Additive (R ⧸ Subgroup.center R))) :=
    Finite.of_injective (β := Additive (R ⧸ Subgroup.center R) → ZMod 2) _
      DFunLike.coe_injective
  have hdual : Nat.card (Module.Dual (ZMod 2) (Additive (R ⧸ Subgroup.center R))) = 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq,
      ← Module.natCard_eq_pow_finrank]
    exact h.card
  have : Finite (R ⧸ Subgroup.center R →* Subgroup.center R) := Finite.of_injective ψ ψ_inj
  have Φ_surj : Function.Surjective Φ := by
    refine ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨Φ_inj, ?_⟩).2
    refine le_antisymm (Nat.card_le_card_of_injective Φ Φ_inj) ?_
    rw [h.card, ← hdual]
    exact Nat.card_le_card_of_injective ψ ψ_inj
  -- the commutator with `g`
  choose z hz hgz using hg
  have zmul : ∀ a b : R, z (a * b) = z a * z b := by
    intro a b
    refine Subtype.ext ?_
    have h1 := hgz (a * b)
    have h2 : g * ((a * b : R) : G) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by
      rw [MulMemClass.coe_mul]
      group
    rw [h2, hgz a, hgz b] at h1
    have hza : (z a : G) * b = b * z a :=
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp (hz a) b)).symm
    have h3 : ((a * b : R) : G) * ((z a : G) * z b) = ((a * b : R) : G) * (z (a * b) : G) := by
      rw [← h1, MulMemClass.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (b : G) (z a), ← hza,
        mul_assoc]
    exact (mul_left_cancel h3).symm
  have zc : ∀ c ∈ Subgroup.center R, z c = 1 := by
    intro c hc
    have h1 := hgz c
    rw [Subgroup.mem_center_iff.mp (center_central h hc) g, mul_inv_cancel_right] at h1
    exact Subtype.ext (left_eq_mul.mp h1)
  let χg : R ⧸ Subgroup.center R →* Subgroup.center R :=
    QuotientGroup.lift (Subgroup.center R)
      (MonoidHom.mk' (fun r => (⟨z r, hz r⟩ : Subgroup.center R)) fun a b =>
        Subtype.ext (zmul a b))
      fun c hc => MonoidHom.mem_ker.mpr (Subtype.ext (zc c hc))
  obtain ⟨w, hw⟩ := Φ_surj χg
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective w
  refine ⟨s, s.2, fun r hr => ?_⟩
  have h1 : ⁅s, (⟨r, hr⟩ : R)⁆ = z ⟨r, hr⟩ := congrArg Subtype.val
    (DFunLike.congr_fun hw (QuotientGroup.mk (⟨r, hr⟩ : R)))
  have h2 : (s : G) * r * (s : G)⁻¹ = g * r * g⁻¹ := by
    have h3 : (s : G) * r * (s : G)⁻¹ * r⁻¹ = (z ⟨r, hr⟩ : G) := congrArg Subtype.val h1
    have h4 : (z ⟨r, hr⟩ : G) * r = r * z ⟨r, hr⟩ :=
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp (hz ⟨r, hr⟩) ⟨r, hr⟩)).symm
    rw [hgz ⟨r, hr⟩]
    change (s : G) * r * (s : G)⁻¹ = r * (z ⟨r, hr⟩ : G)
    rw [← h4, ← h3, inv_mul_cancel_right]
  calc r * ((s : G)⁻¹ * g) = (s : G)⁻¹ * ((s : G) * r * (s : G)⁻¹) * g := by group
    _ = (s : G)⁻¹ * g * r := by
      rw [h2]
      group

end Structure

/-! ## The two copies of `A₅` -/

/-- If a perfect group acts on a finite commutative group through two commuting copies of `A₅`,
the images of two normal subgroups, and these have no common invariant subgroup, then the image of
the whole group is their product. -/
theorem two_alternating {L W : Type} [Group L] [Finite L] [CommGroup W] [Finite W]
    [Nontrivial W] (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (α : L →* MulAut W)
    (J K : Subgroup L) [J.Normal] [K.Normal] (hJ : ⁅J, J⁆ = J)
    (hXY : ∀ x ∈ J.map α, ∀ y ∈ K.map α, x * y = y * x)
    (eX : J.map α ≃* alternatingGroup (Fin 5)) (eY : K.map α ≃* alternatingGroup (Fin 5))
    (hXs : Nat.card (Sylow 2 (J.map α)) ≤ 5) (hYs : Nat.card (Sylow 2 (K.map α)) ≤ 5)
    (hirr : ∀ S : Subgroup W, (∀ x ∈ J.map α, ∀ w ∈ S, x w ∈ S) →
      (∀ y ∈ K.map α, ∀ w ∈ S, y w ∈ S) → S = ⊥ ∨ S = ⊤) :
    Nonempty (L ⧸ α.ker ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hXp : ⁅J.map α, J.map α⁆ = J.map α := by rw [← Subgroup.map_commutator, hJ]
  obtain ⟨X, hX⟩ : ∃ X : Subgroup (MulAut W), X = J.map α := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Subgroup (MulAut W), Y = K.map α := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (MulAut W), Γ = α.range := ⟨_, rfl⟩
  have hXle : X ≤ Γ := by
    rw [hX, hΓ]
    exact Subgroup.map_le_range α J
  have hYle : Y ≤ Γ := by
    rw [hY, hΓ]
    exact Subgroup.map_le_range α K
  have normal : ∀ N : Subgroup L, N.Normal → ((N.map α).subgroupOf Γ).Normal := by
    intro N hN
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨n, hn, e⟩ := Subgroup.mem_subgroupOf.mp hx
    have hg : (g : MulAut W) ∈ α.range := hΓ ▸ g.2
    obtain ⟨l, hl⟩ := hg
    refine Subgroup.mem_subgroupOf.mpr ⟨l * n * l⁻¹, hN.conj_mem n hn l, ?_⟩
    change α (l * n * l⁻¹) = (g : MulAut W) * x * (g : MulAut W)⁻¹
    rw [map_mul, map_mul, map_inv, hl, e]
  have : (X.subgroupOf Γ).Normal := hX ▸ normal J inferInstance
  have : (Y.subgroupOf Γ).Normal := hY ▸ normal K inferInstance
  rw [← hX] at eX hXs hXp
  rw [← hY] at eY hYs
  rw [← hX, ← hY] at hXY hirr
  have hΓp : ⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ = ⊤ := by
    refine Subgroup.map_injective Γ.subtype_injective ?_
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have h1 := congrArg (Subgroup.map α) hL
    rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, ← hΓ] at h1
  have eAX : X.subgroupOf Γ ≃* X := Subgroup.subgroupOfEquivOfLe hXle
  have eBY : Y.subgroupOf Γ ≃* Y := Subgroup.subgroupOfEquivOfLe hYle
  have hAs : Nat.card (Sylow 2 (X.subgroupOf Γ)) ≤ 5 := (card_sylow_le 2 eAX).trans hXs
  have hBs : Nat.card (Sylow 2 (Y.subgroupOf Γ)) ≤ 5 := (card_sylow_le 2 eBY).trans hYs
  have ABcomm : ∀ a ∈ X.subgroupOf Γ, ∀ b ∈ Y.subgroupOf Γ, a * b = b * a :=
    fun a ha b hb => Subtype.ext (hXY _ (Subgroup.mem_subgroupOf.mp ha) _
      (Subgroup.mem_subgroupOf.mp hb))
  have decomp : ∀ γ : Γ, ∃ a ∈ X.subgroupOf Γ, ∃ b ∈ Y.subgroupOf Γ, ∃ c : Γ,
      γ = a * b * c ∧ c ∈ Subgroup.centralizer (X.subgroupOf Γ : Set Γ) ∧
      c ∈ Subgroup.centralizer (Y.subgroupOf Γ : Set Γ) := by
    intro γ
    obtain ⟨a, ha, hc1⟩ := inner_of_few_sylow hΓp (X.subgroupOf Γ) (eAX.trans eX) hAs γ
    obtain ⟨b, hb, hc2⟩ :=
      inner_of_few_sylow hΓp (Y.subgroupOf Γ) (eBY.trans eY) hBs (a⁻¹ * γ)
    refine ⟨a, ha, b, hb, b⁻¹ * (a⁻¹ * γ), by group, ?_, hc2⟩
    have hbc : b ∈ Subgroup.centralizer (X.subgroupOf Γ : Set Γ) :=
      Subgroup.mem_centralizer_iff.mpr fun x hx => ABcomm x hx b hb
    exact mul_mem (inv_mem hbc) hc1
  have hirrH : ∀ S : Subgroup W, (∀ h ∈ X ⊔ Y, ∀ w ∈ S, h w ∈ S) → S = ⊥ ∨ S = ⊤ :=
    fun S hS => hirr S (fun x hx => hS x (Subgroup.mem_sup_left hx))
      fun y hy => hS y (Subgroup.mem_sup_right hy)
  have cent : ∀ c : Γ, c ∈ Subgroup.centralizer (X.subgroupOf Γ : Set Γ) →
      c ∈ Subgroup.centralizer (Y.subgroupOf Γ : Set Γ) →
      (c : MulAut W) ∈ Subgroup.centralizer ((X ⊔ Y : Subgroup _) : Set (MulAut W)) := by
    intro c hcA hcB
    have h1 : X ⊔ Y ≤ Subgroup.centralizer ({(c : MulAut W)} : Set (MulAut W)) := by
      refine sup_le (fun x hx => ?_) fun y hy => ?_
      · refine Subgroup.mem_centralizer_iff.mpr ?_
        rintro _ rfl
        exact (congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hcA ⟨x, hXle hx⟩
          (Subgroup.mem_subgroupOf.mpr hx))).symm
      · refine Subgroup.mem_centralizer_iff.mpr ?_
        rintro _ rfl
        exact (congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hcB ⟨y, hYle hy⟩
          (Subgroup.mem_subgroupOf.mpr hy))).symm
    refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
    exact (Subgroup.mem_centralizer_iff.mp (h1 hh) _ rfl).symm
  have hAB : X.subgroupOf Γ ⊔ Y.subgroupOf Γ = ⊤ := by
    let q := QuotientGroup.mk' (X.subgroupOf Γ ⊔ Y.subgroupOf Γ)
    have hq : ∀ γ : Γ, q γ = 1 := by
      refine hom_trivial_of_commute hΓp q fun γ γ' => ?_
      obtain ⟨a, ha, b, hb, c, e, hcA, hcB⟩ := decomp γ
      obtain ⟨a', ha', b', hb', c', e', hcA', hcB'⟩ := decomp γ'
      have red : ∀ a ∈ X.subgroupOf Γ, ∀ b ∈ Y.subgroupOf Γ, ∀ c : Γ,
          q (a * b * c) = q c := fun a ha b hb c => by
        have h1 : q (a * b) = 1 := (QuotientGroup.eq_one_iff _).mpr
          (mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb))
        rw [map_mul, h1, one_mul]
      rw [e, e', red a ha b hb, red a' ha' b' hb', ← map_mul, ← map_mul]
      refine congrArg q (Subtype.ext ?_)
      exact commute_of_irreducible (X ⊔ Y) hirrH _ _ (cent c hcA hcB) (cent c' hcA' hcB')
    exact eq_top_iff.mpr fun γ _ => (QuotientGroup.eq_one_iff γ).mp (hq γ)
  have hΓXY : X ⊔ Y = Γ := by
    have h1 := congrArg (Subgroup.map Γ.subtype) hAB
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hXle,
      Subgroup.map_subgroupOf_eq_of_le hYle, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at h1
  let φ : X × Y →* MulAut W :=
    MonoidHom.noncommCoprod X.subtype Y.subtype fun x y => hXY x x.2 y y.2
  have φ_apply : ∀ x : X × Y, φ x = (x.1 : MulAut W) * x.2 := fun _ => rfl
  have φ_range : φ.range = α.range := by
    rw [← hΓ, ← hΓXY]
    refine le_antisymm ?_ (sup_le (fun x hx => ?_) fun y hy => ?_)
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      exact Subgroup.mul_mem_sup x.2 y.2
    · refine ⟨(⟨x, hx⟩, 1), ?_⟩
      rw [φ_apply]
      exact mul_one x
    · refine ⟨(1, ⟨y, hy⟩), ?_⟩
      rw [φ_apply]
      exact one_mul y
  have φ_inj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).mpr ?_
    rintro ⟨x, y⟩ h
    have h1 : (x : MulAut W) * y = 1 := h
    have hxc : x ∈ Subgroup.center X := by
      refine Subgroup.mem_center_iff.mpr fun z => Subtype.ext ?_
      have e : (x : MulAut W) = (y : MulAut W)⁻¹ := eq_inv_of_mul_eq_one_left h1
      change (z : MulAut W) * x = x * z
      rw [e]
      exact (Commute.inv_right (hXY z z.2 y y.2)).eq
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup_five
    have : IsSimpleGroup X := eX.isSimpleGroup
    have hx1 : x = 1 := by
      rcases (inferInstance : (Subgroup.center X).Normal).eq_bot_or_eq_top with h2 | h2
      · rwa [h2, Subgroup.mem_bot] at hxc
      · have hab : ∀ a b : X, a * b = b * a := fun a b =>
          Subgroup.mem_center_iff.mp (h2 ▸ Subgroup.mem_top b : b ∈ Subgroup.center X) a
        have h3 : Nat.card X = 1 := by
          have : Subsingleton X := ⟨fun a b => by
            have h4 : ∀ z : X, z = 1 := fun z =>
              hom_trivial_of_commute (perfect_type hXp) (MonoidHom.id X) hab z
            rw [h4 a, h4 b]⟩
          exact Nat.card_of_subsingleton (1 : X)
        rw [Nat.card_congr eX.toEquiv, nat_card_alternatingGroup, Nat.card_fin] at h3
        exact absurd h3 (by decide)
    have hy1 : y = 1 := by
      rw [hx1, OneMemClass.coe_one, one_mul] at h1
      exact Subtype.ext h1
    rw [hx1, hy1]
    rfl
  exact ⟨(QuotientGroup.quotientKerEquivRange α).trans
    ((MulEquiv.subgroupCongr φ_range.symm).trans
      ((MonoidHom.ofInjective φ_inj).symm.trans (MulEquiv.prodCongr eX eY)))⟩

/-! ## The assembly -/

/-- The reduction to the group generated by two perfect subgroups normalized by a normal
subgroup containing them. -/
theorem to_sixteen {p d : ℕ} (hp : p.Prime) (hd : d ≤ 19) {k V L : Type} [Field k]
    [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group L]
    [Finite L] (hdim : Module.finrank k V = d) (ρ : Representation k L V)
    (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : Subgroup L) [T.Normal] {J K : Subgroup L} (hP : Pair J K) (hJT : J ≤ T) (hKT : K ≤ T)
    (hTJ : ∀ t ∈ T, ∀ j ∈ J, t * j * t⁻¹ ∈ J) (hTK : ∀ t ∈ T, ∀ c ∈ K, t * c * t⁻¹ ∈ K)
    (hne : ⁅J, K⁆ ≠ ⊥) : p ≠ 2 ∧ d = 16 ∧ Sixteen ρ J K ⁅J, K⁆ := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Subgroup L := J ⊔ K
  have hMT : M ≤ T := sup_le hJT hKT
  have hMn : ∀ t ∈ T, ∀ m ∈ M, t⁻¹ * m * t ∈ M := by
    intro t ht
    have h1 : M ≤ M.comap (MulAut.conj t⁻¹).toMonoidHom := by
      refine sup_le (fun j hj => ?_) fun c hc => ?_
      · exact Subgroup.mem_sup_left (hTJ _ (T.inv_mem ht) j hj)
      · exact Subgroup.mem_sup_right (hTK _ (T.inv_mem ht) c hc)
    intro m hm
    have h2 : t⁻¹ * m * (t⁻¹)⁻¹ ∈ M := h1 hm
    rwa [inv_inv] at h2
  have cancel : ∀ (g : L) (v : V), ρ g (ρ g⁻¹ v) = v := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have cancel' : ∀ (g : L) (v : V), ρ g⁻¹ (ρ g v) = v := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have push : ∀ (a b : L) (v : V), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul, Module.End.mul_apply]
  obtain ⟨c0, hc0, v0, hv0⟩ : ∃ c ∈ ⁅J, K⁆, ∃ v : V, ρ c v ≠ v := by
    by_contra h
    push Not at h
    refine hne (eq_bot_iff.mpr fun c hc => Subgroup.mem_bot.mpr (hρ ?_))
    rw [map_one]
    exact LinearMap.ext fun v => h c hc v
  have : Nontrivial V := ⟨⟨ρ c0 v0, v0, hv0⟩⟩
  -- a minimal `T`-invariant subspace on which `[J, K]` acts non-trivially
  obtain ⟨Y0, ⟨hY0, hY0T⟩, hY0min⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {Y | Y ≠ ⊥ ∧ ∀ t ∈ T, ∀ v ∈ Y, ρ t v ∈ Y}
    ⟨⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩
  have hsum : (⨆ g : L, Y0.map (ρ g)) = ⊤ := by
    refine (hirr _ fun a v hv => ?_).resolve_left fun h => hY0 (le_bot_iff.mp ?_)
    · have h1 : (⨆ g : L, Y0.map (ρ g)) ≤ (⨆ g : L, Y0.map (ρ g)).comap (ρ a) := by
        refine iSup_le fun g => ?_
        rintro _ ⟨y, hy, rfl⟩
        change ρ a (ρ g y) ∈ ⨆ g : L, Y0.map (ρ g)
        rw [push]
        exact le_iSup (fun g => Y0.map (ρ g)) (a * g) ⟨y, hy, rfl⟩
      exact h1 hv
    · rw [← h]
      intro y hy
      exact le_iSup (fun g => Y0.map (ρ g)) 1 ⟨y, hy, by rw [map_one, Module.End.one_apply]⟩
  obtain ⟨g, hg⟩ : ∃ g : L, ∃ c ∈ ⁅J, K⁆, ∃ v ∈ Y0.map (ρ g), ρ c v ≠ v := by
    by_contra h
    push Not at h
    have h1 : (⨆ g : L, Y0.map (ρ g)) ≤ LinearMap.ker (ρ c0 - LinearMap.id) :=
      iSup_le fun g v hv => sub_eq_zero.mpr (h g c0 hc0 v hv)
    rw [hsum] at h1
    exact hv0 (sub_eq_zero.mp (h1 (Submodule.mem_top : v0 ∈ ⊤)))
  let Y : Submodule k V := Y0.map (ρ g)
  have hYT : ∀ t ∈ T, ∀ v ∈ Y, ρ t v ∈ Y := by
    rintro t ht _ ⟨y, hy, rfl⟩
    have h1 : g⁻¹ * t * g ∈ T := by
      have h2 := (inferInstance : T.Normal).conj_mem t ht g⁻¹
      rwa [inv_inv] at h2
    refine ⟨ρ (g⁻¹ * t * g) y, hY0T _ h1 y hy, ?_⟩
    rw [push, push, show g * (g⁻¹ * t * g) = t * g by group]
  have hYmin : ∀ U ≤ Y, U ≠ ⊥ → (∀ t ∈ T, ∀ v ∈ U, ρ t v ∈ U) → U = Y := by
    intro U hU hU0 hUT
    let U0 : Submodule k V := U.map (ρ g⁻¹)
    have hle : U0 ≤ Y0 := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy, e⟩ := hU hu
      rw [← e, cancel']
      exact hy
    have h0 : U0 ≠ ⊥ := fun h => hU0 (eq_bot_iff.mpr fun u hu => by
      have h1 : ρ g⁻¹ u ∈ U0 := ⟨u, hu, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      have h2 := congrArg (ρ g) h1
      rwa [cancel, map_zero] at h2)
    have hT0 : ∀ t ∈ T, ∀ v ∈ U0, ρ t v ∈ U0 := by
      rintro t ht _ ⟨u, hu, rfl⟩
      have h1 : g * t * g⁻¹ ∈ T := (inferInstance : T.Normal).conj_mem t ht g
      refine ⟨ρ (g * t * g⁻¹) u, hUT _ h1 u hu, ?_⟩
      rw [push, push, show g⁻¹ * (g * t * g⁻¹) = t * g⁻¹ by group]
    have heq : U0 = Y0 := eq_of_le_of_not_lt hle fun hlt => hY0min U0 ⟨h0, hT0⟩ hlt
    refine le_antisymm hU ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← heq] at hy
    obtain ⟨u, hu, e⟩ := hy
    rw [← e, cancel]
    exact hu
  have hY0' : Y ≠ ⊥ := by
    obtain ⟨c, -, v, hv, hcv⟩ := hg
    intro h
    change v ∈ Y at hv
    rw [h, Submodule.mem_bot] at hv
    exact hcv (by rw [hv, map_zero])
  -- a minimal `M`-invariant subspace of it on which `[J, K]` acts non-trivially
  obtain ⟨Z0, ⟨hZ0, hZ0Y, hZ0M⟩, hZ0min⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {Z | Z ≠ ⊥ ∧ Z ≤ Y ∧ ∀ m ∈ M, ∀ v ∈ Z, ρ m v ∈ Z}
    ⟨Y, hY0', le_rfl, fun m hm v hv => hYT m (hMT hm) v hv⟩
  have hsum' : (⨆ t : T, Z0.map (ρ (t : L))) = Y := by
    refine hYmin _ (iSup_le fun t => ?_) (fun h => hZ0 (le_bot_iff.mp ?_)) fun a ha v hv => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hYT t t.2 z (hZ0Y hz)
    · rw [← h]
      intro z hz
      exact le_iSup (fun t : T => Z0.map (ρ (t : L))) 1 ⟨z, hz, by
        rw [OneMemClass.coe_one, map_one, Module.End.one_apply]⟩
    · have h1 : (⨆ t : T, Z0.map (ρ (t : L))) ≤
          (⨆ t : T, Z0.map (ρ (t : L))).comap (ρ a) := by
        refine iSup_le fun t => ?_
        rintro _ ⟨z, hz, rfl⟩
        change ρ a (ρ t z) ∈ ⨆ t : T, Z0.map (ρ (t : L))
        rw [push]
        exact le_iSup (fun t : T => Z0.map (ρ (t : L))) ⟨a * t, T.mul_mem ha t.2⟩ ⟨z, hz, rfl⟩
      exact h1 hv
  obtain ⟨t, c, hc, v, hv, hcv⟩ : ∃ t : T, ∃ c ∈ ⁅J, K⁆, ∃ v ∈ Z0.map (ρ (t : L)), ρ c v ≠ v := by
    by_contra h
    push Not at h
    obtain ⟨c, hc, v, hv, hcv⟩ := hg
    have h1 : (⨆ t : T, Z0.map (ρ (t : L))) ≤ LinearMap.ker (ρ c - LinearMap.id) :=
      iSup_le fun t v hv => sub_eq_zero.mpr (h t c hc v hv)
    rw [hsum'] at h1
    exact hcv (sub_eq_zero.mp (h1 hv))
  let Z : Submodule k V := Z0.map (ρ (t : L))
  have hZY : Z ≤ Y := by
    rintro _ ⟨z, hz, rfl⟩
    exact hYT t t.2 z (hZ0Y hz)
  have hZM : ∀ m ∈ M, ∀ v ∈ Z, ρ m v ∈ Z := by
    rintro m hm _ ⟨z, hz, rfl⟩
    refine ⟨ρ ((t : L)⁻¹ * m * t) z, hZ0M _ (hMn t t.2 m hm) z hz, ?_⟩
    rw [push, push, show (t : L) * ((t : L)⁻¹ * m * t) = m * t by group]
  have hZmin : ∀ U ≤ Z, U ≠ ⊥ → (∀ m ∈ M, ∀ v ∈ U, ρ m v ∈ U) → U = Z := by
    intro U hU hU0 hUM
    let U0 : Submodule k V := U.map (ρ (t : L)⁻¹)
    have hle : U0 ≤ Z0 := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, e⟩ := hU hu
      rw [← e, cancel']
      exact hz
    have h0 : U0 ≠ ⊥ := fun h => hU0 (eq_bot_iff.mpr fun u hu => by
      have h1 : ρ (t : L)⁻¹ u ∈ U0 := ⟨u, hu, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      have h2 := congrArg (ρ (t : L)) h1
      rwa [cancel, map_zero] at h2)
    have hM0 : ∀ m ∈ M, ∀ v ∈ U0, ρ m v ∈ U0 := by
      rintro m hm _ ⟨u, hu, rfl⟩
      have h1 : (t : L) * m * (t : L)⁻¹ ∈ M := by
        have h2 := hMn _ (T.inv_mem t.2) m hm
        rwa [inv_inv] at h2
      refine ⟨ρ (t * m * (t : L)⁻¹) u, hUM _ h1 u hu, ?_⟩
      rw [push, push, show (t : L)⁻¹ * (t * m * (t : L)⁻¹) = m * (t : L)⁻¹ by group]
    have heq : U0 = Z0 := eq_of_le_of_not_lt hle fun hlt => hZ0min U0
      ⟨h0, hle.trans hZ0Y, hM0⟩ hlt
    refine le_antisymm hU ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← heq] at hz
    obtain ⟨u, hu, e⟩ := hz
    rw [← e, cancel]
    exact hu
  -- the group `M` and its two subgroups
  let J0 := J.subgroupOf M
  let K0 := K.subgroupOf M
  have eJ : J0.map M.subtype = J := Subgroup.map_subgroupOf_eq_of_le le_sup_left
  have eK : K0.map M.subtype = K := Subgroup.map_subgroupOf_eq_of_le le_sup_right
  have eC : (⁅J0, K0⁆ : Subgroup M).map M.subtype = ⁅J, K⁆ := by
    rw [Subgroup.map_commutator, eJ, eK]
  have h0 : Pair J0 K0 := by
    refine ⟨Subgroup.map_injective M.subtype_injective ?_,
      Subgroup.map_injective M.subtype_injective ?_,
      fun c hc j hj => hP.normJ _ hc _ hj, fun j hj c hc => hP.normK _ hj _ hc, ?_⟩
    · rw [Subgroup.map_commutator, eJ, hP.perfJ]
    · rw [Subgroup.map_commutator, eK, hP.perfK]
    · have := hP.solv
      refine Group.isSolvable_of_isSolvable_injective
        (f := (M.subtype.comp (Subgroup.subtype ⁅J0, K0⁆)).codRestrict ⁅J, K⁆
          fun x => eC ▸ Subgroup.mem_map_of_mem M.subtype x.2) fun a b hab => ?_
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : (⁅J, K⁆ : Subgroup L) => (z : L)) hab))
  have s0 : J0 ⊔ K0 = ⊤ := by
    refine Subgroup.map_injective M.subtype_injective ?_
    rw [Subgroup.map_sup, eJ, eK, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hcM : c ∈ M := (Subgroup.commutator_le.mpr fun a haJ b hb => by
    have h1 : a ∈ M := Subgroup.mem_sup_left haJ
    have h2 : b ∈ M := Subgroup.mem_sup_right hb
    exact M.mul_mem (M.mul_mem (M.mul_mem h1 h2) (M.inv_mem h1)) (M.inv_mem h2) :
    (⁅J, K⁆ : Subgroup L) ≤ M) hc
  have hc0' : (⟨c, hcM⟩ : M) ∈ ⁅J0, K0⁆ := by
    obtain ⟨y, hy, e⟩ : c ∈ (⁅J0, K0⁆ : Subgroup M).map M.subtype := eC.symm ▸ hc
    exact (Subtype.ext e : y = ⟨c, hcM⟩) ▸ hy
  have hne0 : (⁅J0, K0⁆ : Subgroup M) ≠ ⊥ := fun h => by
    rw [h, Subgroup.map_bot] at eC
    exact hne eC.symm
  let σ : Representation k M Z :=
    { toFun := fun m => (ρ (m : L)).restrict (hZM m m.2)
      map_one' := LinearMap.ext fun v => Subtype.ext (by
        change ρ ((1 : M) : L) (v : V) = v
        rw [OneMemClass.coe_one, map_one, Module.End.one_apply])
      map_mul' := fun a b => LinearMap.ext fun v => Subtype.ext (by
        change ρ ((a * b : M) : L) (v : V) = ρ a (ρ b v)
        rw [MulMemClass.coe_mul, map_mul, Module.End.mul_apply]) }
  let Q := M ⧸ MonoidHom.ker σ
  let π := QuotientGroup.mk' (MonoidHom.ker σ)
  let σQ : Representation k Q Z := faithfulQuot σ
  have hσQ : Function.Injective σQ := faithfulQuot_injective σ
  let J1 := J0.map π
  let K1 := K0.map π
  have h1 : Pair J1 K1 := h0.map π
  have s1 : J1 ⊔ K1 = ⊤ := by
    rw [← Subgroup.map_sup, s0, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hirrQ : ∀ W : Submodule k Z, (∀ x, ∀ v ∈ W, σQ x v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases h : W = ⊥
    · exact Or.inl h
    refine Or.inr ?_
    have hW' : W.map Z.subtype = Z := by
      refine hZmin _ (Submodule.map_subtype_le _ _) (fun e => h ?_) fun m hm v hv => ?_
      · exact Submodule.map_injective_of_injective Z.injective_subtype
          (e.trans (Submodule.map_bot _).symm)
      · obtain ⟨w, hw, rfl⟩ := hv
        exact ⟨σQ (π ⟨m, hm⟩) w, hW _ w hw, rfl⟩
    refine eq_top_iff.mpr fun v _ => ?_
    obtain ⟨w, hw, hwv⟩ : (v : V) ∈ W.map Z.subtype := hW'.symm ▸ v.2
    exact (Subtype.ext hwv : w = v) ▸ hw
  have hneQ : (⁅J1, K1⁆ : Subgroup Q) ≠ ⊥ := by
    intro h
    have h2 : π ⟨c, hcM⟩ ∈ (⁅J1, K1⁆ : Subgroup Q) := by
      rw [← Subgroup.map_commutator]
      exact Subgroup.mem_map_of_mem π hc0'
    rw [h, Subgroup.mem_bot] at h2
    have h3 : σQ (π ⟨c, hcM⟩) = 1 := by rw [h2, map_one]
    exact hcv (congrArg Subtype.val (LinearMap.congr_fun h3 (⟨v, hv⟩ : Z)))
  have hZY' : Module.finrank k Z ≤ d := hdim ▸ Submodule.finrank_le Z
  have h16 : 16 ≤ Module.finrank k Z := by
    by_contra h
    have hcore := core_all (Module.finrank k Z) p hp (Or.inl (by omega)) k Q J1 K1 h1 Z rfl σQ
    have hpg : IsPGroup p (⁅J1, K1⁆ : Subgroup Q) := by
      rintro ⟨x, hx⟩
      obtain ⟨a, q, hq, hoq⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
      refine ⟨a, Subtype.ext (hσQ ?_)⟩
      change σQ (x ^ p ^ a) = σQ 1
      rw [map_one]
      refine hcore _ (pow_mem hx _) ?_
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
      exact (hp.coprime_iff_not_dvd.mpr hq).symm
    have : J1.Normal := h1.normalJ s1
    have : K1.Normal := h1.symm.normalJ (by rwa [sup_comm])
    exact hneQ (normal_pgroup_eq_bot σQ hσQ hirrQ _ hpg)
  obtain ⟨hp2, hZ16, -⟩ := sixteen_core hp h16 (hZY'.trans hd) h1 s1 rfl σQ hσQ hirrQ hneQ
  -- so `M` is irreducible on the whole space
  have hZtop : Z = ⊤ := by
    have h2 : ∀ a ∈ T, ∀ v ∈ Z, ρ a v ∈ Z := fun a ha =>
      invariant_of_large ρ M Z hZM hZmin (by omega) a fun m hm => hMn a ha m hm
    have hZ0' : Z ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hZ16
      omega
    have h3 : Z = Y := hYmin Z hZY hZ0' h2
    have h4 : ∀ a, ∀ v ∈ Y, ρ a v ∈ Y := fun a =>
      invariant_of_large ρ T Y hYT hYmin (by rw [← h3]; omega) a fun x hx => by
        have h5 := (inferInstance : T.Normal).conj_mem x hx a⁻¹
        rwa [inv_inv] at h5
    rw [h3]
    exact (hirr Y h4).resolve_left hY0'
  have hd16 : d = 16 := by
    rw [← hdim, ← finrank_top k V, ← hZtop]
    exact hZ16
  refine ⟨hp2, hd16, ?_⟩
  let ρM : Representation k M V := ρ.comp M.subtype
  have hirrM : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρM x v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases h : W = ⊥
    · exact Or.inl h
    refine Or.inr ?_
    rw [← hZtop]
    exact hZmin W (hZtop ▸ le_top) h fun m hm v hv => hW ⟨m, hm⟩ v hv
  obtain ⟨-, -, S⟩ := sixteen_core hp (le_refl 16) (by omega) h0 s0 (hdim.trans hd16) ρM
    (hρ.comp M.subtype_injective) hirrM hne0
  -- transport to `L`
  obtain ⟨R0, hR0⟩ : ∃ R0 : Subgroup M, R0 = ⁅J0, K0⁆ := ⟨_, rfl⟩
  rw [← hR0] at S eC
  rw [← eC]
  let e : R0 ≃* R0.map M.subtype := R0.equivMapOfInjective M.subtype M.subtype_injective
  have ecent : ∀ x : R0, x ∈ Subgroup.center R0 ↔ e x ∈ Subgroup.center (R0.map M.subtype) := by
    intro x
    constructor
    · intro hx
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
    · intro hx
      refine Subgroup.mem_center_iff.mpr fun y => e.injective ?_
      rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hx (e y)]
  have emap : (Subgroup.center R0).map e.toMonoidHom = Subgroup.center (R0.map M.subtype) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨?_, fun h => ⟨x, (ecent x).mpr h, rfl⟩⟩
    rintro ⟨x', hx', h⟩
    have : x' = x := e.injective h
    exact (ecent x).mp (this ▸ hx')
  have hirrR : ∀ W : Submodule k V, (∀ r ∈ R0.map M.subtype, ∀ v ∈ W, ρ r v ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => S.irr W fun r hr v hv => hW (r : L) ⟨r, hr, rfl⟩ v hv
  have central : (Subgroup.center (R0.map M.subtype)).map (R0.map M.subtype).subtype ≤
      Subgroup.center L := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c1, hc1⟩ := central_scalar (ρ.comp (R0.map M.subtype).subtype)
      (fun W hW => hirrR W fun r hr v hv => hW ⟨r, hr⟩ v hv) z hz
    refine Subgroup.mem_center_iff.mpr fun y => hρ ?_
    change ρ (y * (z : L)) = ρ ((z : L) * y)
    have h5 : ρ (z : L) = c1 • (1 : Module.End k V) := hc1
    rw [map_mul, map_mul, h5, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨?_, S.two.map M.subtype, fun x => ?_, ?_, central, ?_, ?_, ?_, hirrR⟩
  · rw [eC]
  · obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_pow]
    exact (ecent _).mp (S.sq y)
  · rw [← S.card]
    exact (Nat.card_congr (QuotientGroup.congr _ _ e emap).toEquiv).symm
  · rw [← Subgroup.map_commutator]
    rintro _ ⟨a, ha, rfl⟩
    have haR : a ∈ R0 := Subgroup.commutator_le_self R0 ha
    have h6 : (⟨a, haR⟩ : R0) ∈ Subgroup.center R0 := Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp (S.derived ha) y)
    exact central ⟨e ⟨a, haR⟩, (ecent _).mp h6, rfl⟩
  · conv_rhs => rw [← S.commJ]
    rw [Subgroup.map_commutator, eJ]
  · conv_rhs => rw [← S.commK]
    rw [Subgroup.map_commutator, eK]

/-- Theorem 5.2(2) for a faithful irreducible representation. -/
theorem unique_general {p d : ℕ} (hp : p.Prime) (hd : d ≤ 19) {k V L : Type} [Field k]
    [IsAlgClosed k] [CharP k p] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group L]
    [Finite L] (hdim : Module.finrank k V = d) (ρ : Representation k L V)
    (hρ : Function.Injective ρ)
    (hρirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hL : commutator L = ⊤) (hJ : ¬ FactorCommutativity L ⊥) :
    p ≠ 2 ∧ d = 16 ∧ ∃ (E : Subgroup L) (_ : E.Normal),
      Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧ commutator E = Subgroup.center E ∧
      (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
      (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        Nat.card A = 2 ^ 5) ∧
      E ⊓ Subgroup.center L = (Subgroup.center E).map E.subtype ∧
      Nonempty (L ⧸ (E ⊔ Subgroup.center L) ≃* A5 × A5) := by
  have hLp : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by rw [← commutator_def, hL]
  obtain ⟨E1, hE1, E2, hE2, h12, hcomm⟩ : ∃ E ∈ socleFactors (L ⧸ solvRadical L),
      ∃ E' ∈ socleFactors (L ⧸ solvRadical L), E ≠ E' ∧
        ¬ ⁅perfectLift L E, perfectLift L E'⁆ ≤ ⊥ := by
    by_contra h
    push Not at h
    exact hJ fun E hE E' hE' hne => h E hE E' hE' hne
  let i : Factors L := ⟨E1, hE1⟩
  let j : Factors L := ⟨E2, hE2⟩
  have hij : i ≠ j := fun e => h12 (congrArg Subtype.val e)
  have hPij := pair_lifts L i j hij
  have hne : ⁅lift i, lift j⁆ ≠ ⊥ := fun h => hcomm h.le
  let T := socleLift L
  have hTn : ∀ m : Factors L, ∀ t ∈ T, ∀ x ∈ lift m, t * x * t⁻¹ ∈ lift m := fun m t ht x hx =>
    conj_mem_lift (act_of_mem_socleLift ht m) hx
  obtain ⟨hp2, hd16, S⟩ := to_sixteen hp hd hdim ρ hρ hρirr T hPij (lift_le_socleLift i)
    (lift_le_socleLift j) (hTn i) (hTn j) hne
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨R, hR⟩ : ∃ R : Subgroup L, R = ⁅lift i, lift j⁆ := ⟨_, rfl⟩
  rw [← hR] at S
  have hZ := (card_center S hPij hρ).1
  have hcard : Nat.card R = 2 ^ 9 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center R), S.card, hZ]
    norm_num
  -- there is no third factor
  have two_only : ∀ m : Factors L, m = i ∨ m = j := by
    intro m
    by_contra hm
    rw [not_or] at hm
    obtain ⟨hmi, hmj⟩ := hm
    let K' : Subgroup L := lift j ⊔ lift m
    have hK'T : K' ≤ T := sup_le (lift_le_socleLift j) (lift_le_socleLift m)
    have hTK' : ∀ t ∈ T, ∀ x ∈ K', t * x * t⁻¹ ∈ K' := by
      intro t ht
      have h1 : K' ≤ K'.comap (MulAut.conj t).toMonoidHom :=
        sup_le (fun x hx => Subgroup.mem_sup_left (hTn j t ht x hx))
          fun x hx => Subgroup.mem_sup_right (hTn m t ht x hx)
      exact fun x hx => h1 hx
    have hP' : Pair (lift i) K' := by
      refine ⟨lift_perfect i, ?_, fun x hx a ha => hTn i x (hK'T hx) a ha,
        fun a ha x hx => hTK' a (lift_le_socleLift i ha) x hx, ?_⟩
      · refine le_antisymm (Subgroup.commutator_le_self _) (sup_le ?_ ?_)
        · conv_lhs => rw [← lift_perfect j]
          exact Subgroup.commutator_mono le_sup_left le_sup_left
        · conv_lhs => rw [← lift_perfect m]
          exact Subgroup.commutator_mono le_sup_right le_sup_right
      · have hcen : K' ≤ (Subgroup.centralizer ((lift i).map (rad L) : Set _)).comap (rad L) := by
          have h1 : ∀ n : Factors L, i ≠ n → lift n ≤
              (Subgroup.centralizer ((lift i).map (rad L) : Set _)).comap (rad L) := by
            intro n hin b hb
            refine Subgroup.mem_centralizer_iff.mpr ?_
            rintro _ ⟨a, ha, rfl⟩
            have h2 := comm_mem_radical hin ha hb
            have h3 : rad L ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
            rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
          exact sup_le (h1 j hij) (h1 m (Ne.symm hmi))
        have hle : (⁅lift i, K'⁆ : Subgroup L) ≤ solvRadical L := by
          refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
          refine (QuotientGroup.eq_one_iff _).mp ?_
          change rad L ⁅a, b⁆ = 1
          rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
          exact Subgroup.mem_centralizer_iff.mp (hcen hb) _ ⟨a, ha, rfl⟩
        have := (text_solvRadical_proved L).1
        exact Group.isSolvable_of_isSolvable_injective
          (f := Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    have hRR' : R ≤ ⁅lift i, K'⁆ := hR ▸ Subgroup.commutator_mono le_rfl le_sup_left
    have hne' : ⁅lift i, K'⁆ ≠ ⊥ := fun h => hne (le_bot_iff.mp (h ▸ hR ▸ hRR'))
    obtain ⟨-, -, S'⟩ := to_sixteen hp hd hdim ρ hρ hρirr T hP' (lift_le_socleLift i) hK'T
      (hTn i) hTK' hne'
    have hZ' := (card_center S' hP' hρ).1
    have hcard' : Nat.card (⁅lift i, K'⁆ : Subgroup L) = 2 ^ 9 := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.center (⁅lift i, K'⁆ : Subgroup L)), S'.card, hZ']
      norm_num
    have heq : R = ⁅lift i, K'⁆ := Subgroup.eq_of_le_of_card_ge hRR' (by rw [hcard, hcard'])
    rw [← heq] at S'
    let N := Subgroup.normalizer (R : Set L)
    have hn : ∀ x : N, ∀ r ∈ R, N.subtype x * r * (N.subtype x)⁻¹ ∈ R := fun x r hr =>
      (Subgroup.mem_normalizer_iff.mp x.2 r).mp hr
    have hiN : lift i ≤ N := le_normalizer_left S
    have hjN : lift j ≤ N := le_normalizer_left S.symm
    have hK'N : K' ≤ N := le_normalizer_left S'.symm
    have hmN : lift m ≤ N := le_sup_right.trans hK'N
    have rng : ∀ A : Subgroup L, A ≤ N → A ≤ N.subtype.range := fun A hA => by
      rwa [Subgroup.range_subtype]
    obtain ⟨-, -, -, ⟨⟨eY⟩, -⟩, -⟩ := action_facts S N.subtype N.subtype_injective hn
      (rng _ hiN) (rng _ hjN) hPij.perfJ hPij.perfK
    obtain ⟨-, -, -, ⟨⟨eY'⟩, -⟩, -⟩ := action_facts S' N.subtype N.subtype_injective hn
      (rng _ hiN) (rng _ hK'N) hP'.perfJ hP'.perfK
    let α := actR N.subtype hn
    let Y := ((lift j).comap N.subtype).map α
    let Y' := (K'.comap N.subtype).map α
    let M := ((lift m).comap N.subtype).map α
    have h60 : ∀ A : Subgroup (MulAut (R ⧸ Subgroup.center R)),
        (A ≃* alternatingGroup (Fin 5)) → Nat.card A = 60 := fun A e => by
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have hYY' : Y = Y' := Subgroup.eq_of_le_of_card_ge
      (Subgroup.map_mono (Subgroup.comap_mono le_sup_left))
      (by rw [h60 Y eY, h60 Y' eY'])
    have hMY : M ≤ Y := hYY' ▸ Subgroup.map_mono (Subgroup.comap_mono le_sup_right)
    have hmp : ⁅(lift m).comap N.subtype, (lift m).comap N.subtype⁆ =
        (lift m).comap N.subtype := by
      have h1 : ((lift m).comap N.subtype).map N.subtype = lift m :=
        Subgroup.map_comap_eq_self (rng _ hmN)
      exact Subgroup.map_injective N.subtype_injective
        (by rw [Subgroup.map_commutator, h1, lift_perfect])
    have hMp : ⁅M, M⁆ = M := by rw [← Subgroup.map_commutator, hmp]
    have hMne : M ≠ ⊥ := by
      intro h
      have hc : lift m ≤ Subgroup.center L := by
        have hMc : ⁅lift m, R⁆ ≤ Subgroup.center L := by
          refine Subgroup.commutator_le.mpr fun x hx r hr => ?_
          have h1 : α ⟨x, hmN hx⟩ ∈ M := ⟨_, hx, rfl⟩
          rw [h, Subgroup.mem_bot] at h1
          have h2 : (QuotientGroup.mk (conjOn N.subtype hn ⟨x, hmN hx⟩ ⟨r, hr⟩) :
              R ⧸ Subgroup.center R) = QuotientGroup.mk ⟨r, hr⟩ :=
            DFunLike.congr_fun h1 (QuotientGroup.mk (⟨r, hr⟩ : R))
          have h3 := (QuotientGroup.eq (s := Subgroup.center R)).mp h2.symm
          have h4 : r⁻¹ * (x * r * x⁻¹) ∈ Subgroup.center L := center_central S h3
          have e : ⁅x, r⁆ = r * (r⁻¹ * (x * r * x⁻¹)) * r⁻¹ := by
            rw [commutatorElement_def]
            group
          rw [e, Subgroup.mem_center_iff.mp h4 r, mul_inv_cancel_right]
          exact h4
        have h5 : ⁅⁅lift m, R⁆, lift m⁆ = ⊥ :=
          eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun z hz a _ => Subgroup.mem_bot.mpr
            (commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp (hMc hz) a).symm))
        have h6 := comm_eq_bot_of_perfect (lift_perfect m) h5
        intro x hx
        refine central_of_commute S hρ x fun r hr => ?_
        have h7 : ⁅x, r⁆ ∈ (⊥ : Subgroup L) := h6 ▸ Subgroup.commutator_mem_commutator hx hr
        exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h7)).symm
      refine lift_ne_bot m ?_
      rw [← lift_perfect m]
      exact eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b _ => Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (hc ha) b).symm))
    have hMY' : M = Y := by
      have h32 : 32 < Nat.card M := by
        by_contra h
        refine hMne (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr ?_)
        exact congrArg Subtype.val
          (trivial_of_card_le (perfect_type hMp) (by omega) (⟨x, hx⟩ : M))
      have hdvd : Nat.card M ∣ 60 := h60 Y eY ▸ Subgroup.card_dvd_of_le hMY
      refine Subgroup.eq_of_le_of_card_ge hMY ?_
      rw [h60 Y eY]
      obtain ⟨q, hq⟩ := hdvd
      rcases Nat.lt_or_ge q 2 with h | h
      · interval_cases q <;> omega
      · have := Nat.mul_le_mul_left (Nat.card M) h
        omega
    -- so `Y = [Y, M]` is the image of a solvable group
    have hsolv : Group.IsSolvable Y := by
      let C : Subgroup N := ⁅(lift j).comap N.subtype, (lift m).comap N.subtype⁆
      have hC : C.map α = Y := by
        rw [Subgroup.map_commutator]
        change ⁅Y, M⁆ = Y
        rw [hMY', ← Subgroup.map_commutator]
        have h1 : ((lift j).comap N.subtype).map N.subtype = lift j :=
          Subgroup.map_comap_eq_self (rng _ hjN)
        have h2 : ⁅(lift j).comap N.subtype, (lift j).comap N.subtype⁆ =
            (lift j).comap N.subtype :=
          Subgroup.map_injective N.subtype_injective
            (by rw [Subgroup.map_commutator, h1, lift_perfect])
        rw [h2]
      have hCrad : C.map N.subtype ≤ solvRadical L := by
        rw [Subgroup.map_commutator]
        refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact comm_mem_radical (Ne.symm hmj) ha' hb'
      have := (text_solvRadical_proved L).1
      have : Group.IsSolvable C := Group.isSolvable_of_isSolvable_injective
        (f := (N.subtype.comp C.subtype).codRestrict (solvRadical L)
          fun x => hCrad ⟨x, x.2, rfl⟩)
        fun a b h => Subtype.ext (Subtype.ext
          (congrArg (fun z : solvRadical L => (z : L)) h))
      rw [← hC]
      exact Group.isSolvable_of_surjective (f := α.subgroupMap C) (α.subgroupMap_surjective C)
    have hYp : ⁅Y, Y⁆ = Y := hMY' ▸ hMp
    have h1 : Nat.card Y = 1 := by
      have : Subsingleton Y := ⟨fun a b => by
        have h2 := fun z : Y => trivial_of_perfect_solvable (perfect_type hYp) z
        rw [h2 a, h2 b]⟩
      exact Nat.card_of_subsingleton (1 : Y)
    have := h60 Y eY
    omega
  -- hence conjugation fixes both factors and `R` is normal
  have htriv : ∀ g : L, ∀ m : Factors L, act g m = m := by
    intro g m
    have hc : Nat.card (Factors L) ≤ 4 := by
      have h1 : Nat.card (Factors L) ≤ Nat.card Bool := by
        refine Nat.card_le_card_of_surjective (fun b : Bool => if b then i else j) fun n => ?_
        rcases two_only n with h | h
        · exact ⟨true, h.symm⟩
        · exact ⟨false, h.symm⟩
      rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h1
      omega
    rw [perm_four hc hLp (act (G := L)) g]
    rfl
  have normal : ∀ m : Factors L, (lift m).Normal := fun m =>
    ⟨fun x hx g => conj_mem_lift (htriv g m) hx⟩
  have := normal i
  have := normal j
  have hRn : R.Normal := hR ▸ inferInstance
  have hn : ∀ x : L, ∀ r ∈ R, MonoidHom.id L x * r * (MonoidHom.id L x)⁻¹ ∈ R :=
    fun x r hr => hRn.conj_mem r hr x
  have rng : ∀ A : Subgroup L, A ≤ (MonoidHom.id L).range := fun A x _ => ⟨x, rfl⟩
  obtain ⟨hRtriv, hXY, ⟨⟨eX⟩, hXs⟩, ⟨⟨eY⟩, hYs⟩, hirrW, -⟩ := action_facts S (MonoidHom.id L)
    (fun _ _ h => h) hn (rng _) (rng _) hPij.perfJ hPij.perfK
  obtain ⟨α, hα⟩ : ∃ α, α = actR (MonoidHom.id L) hn := ⟨_, rfl⟩
  rw [Subgroup.comap_id, Subgroup.comap_id, ← hα] at hXY hirrW
  have eX' : (lift i).map α ≃* alternatingGroup (Fin 5) :=
    (MulEquiv.subgroupCongr (by rw [Subgroup.comap_id, hα])).trans eX
  have eY' : (lift j).map α ≃* alternatingGroup (Fin 5) :=
    (MulEquiv.subgroupCongr (by rw [Subgroup.comap_id, hα])).trans eY
  have hXs' : Nat.card (Sylow 2 ((lift i).map α)) ≤ 5 := by
    rw [hα]
    rwa [Subgroup.comap_id] at hXs
  have hYs' : Nat.card (Sylow 2 ((lift j).map α)) ≤ 5 := by
    rw [hα]
    rwa [Subgroup.comap_id] at hYs
  have : Nontrivial (R ⧸ Subgroup.center R) := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [S.card]
    omega
  let _ : CommGroup (R ⧸ Subgroup.center R) :=
    { (inferInstance : Group (R ⧸ Subgroup.center R)) with mul_comm := quot_comm S }
  -- the image of `L` is the product of the two images
  obtain ⟨iso0⟩ := two_alternating (W := R ⧸ Subgroup.center R) hLp α (lift i) (lift j)
    (lift_perfect i) hXY eX' eY' hXs' hYs' hirrW
  have hker : α.ker = R ⊔ Subgroup.center L := by
    refine le_antisymm (fun g hg => ?_) (sup_le (fun r hr => ?_) fun z hz => ?_)
    · have hg1 : actR (MonoidHom.id L) hn g = 1 := hα ▸ hg
      obtain ⟨s, hs, hsg⟩ := exists_inner S hZ g fun r => by
        have h1 : (QuotientGroup.mk (conjOn (MonoidHom.id L) hn g r) :
            R ⧸ Subgroup.center R) = QuotientGroup.mk r :=
          DFunLike.congr_fun hg1 (QuotientGroup.mk r)
        have h2 := (QuotientGroup.eq (s := Subgroup.center R)).mp h1.symm
        refine ⟨_, h2, ?_⟩
        change g * (r : L) * g⁻¹ = r * ((r : L)⁻¹ * (g * r * g⁻¹))
        rw [mul_inv_cancel_left]
      have h3 := central_of_commute S hρ (s⁻¹ * g) hsg
      rw [show g = s * (s⁻¹ * g) from (mul_inv_cancel_left _ _).symm]
      exact Subgroup.mul_mem_sup hs h3
    · rw [hα]
      exact hRtriv r hr
    · rw [hα]
      refine MulEquiv.ext fun w => ?_
      induction w using QuotientGroup.induction_on with
      | _ w =>
        change (QuotientGroup.mk (conjOn (MonoidHom.id L) hn z w) : R ⧸ Subgroup.center R) =
          QuotientGroup.mk w
        congr 1
        refine Subtype.ext ?_
        change z * (w : L) * z⁻¹ = w
        rw [← Subgroup.mem_center_iff.mp hz w, mul_inv_cancel_right]
  have iso : L ⧸ (R ⊔ Subgroup.center L) ≃* A5 × A5 :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans iso0
  refine ⟨hp2, hd16, R, hRn, hcard, hZ, (center_eq_commutator S hPij).symm, S.sq,
    exists_elementary S hPij hρ, ?_, ⟨iso⟩⟩
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp hxc y), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, center_central S hz⟩

end UniqueAux

/-- Theorem 5.2(2). -/
theorem thm_5_2_2_proved (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 19)
    (L : Subgroup (Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure (ZMod p)))) [Finite L]
    (hirr : ∀ W : Submodule (AlgebraicClosure (ZMod p)) (Fin d → AlgebraicClosure (ZMod p)),
      (∀ g ∈ L, ∀ w ∈ W, Matrix.mulVec
        (g : Matrix (Fin d) (Fin d) (AlgebraicClosure (ZMod p))) w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hL : commutator L = ⊤) (_hO : pCore p L = ⊥) (hJ : ¬ FactorCommutativity L ⊥) :
    p ≠ 2 ∧ d = 16 ∧ ∃ (E : Subgroup L) (_ : E.Normal),
      Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧ commutator E = Subgroup.center E ∧
      (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
      (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        Nat.card A = 2 ^ 5) ∧
      E ⊓ Subgroup.center L = (Subgroup.center E).map E.subtype ∧
      Nonempty (L ⧸ (E ⊔ Subgroup.center L) ≃* A5 × A5) := by
  let ρ : Representation (AlgebraicClosure (ZMod p)) L
      (Fin d → AlgebraicClosure (ZMod p)) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) (AlgebraicClosure (ZMod p))
        ≃ₐ[AlgebraicClosure (ZMod p)] _).toAlgHom.toRingHom
      |>.toMonoidHom.comp ((Units.coeHom _).comp L.subtype)
  exact UniqueAux.unique_general (Fact.out : p.Prime) hd (Module.finrank_fin_fun _) ρ
    (fun a b h => Subtype.ext (Units.ext (Matrix.toLinAlgEquiv'.injective h)))
    (fun W hW => hirr W fun g hg w hw => hW ⟨g, hg⟩ w hw) hL hJ

end CosetCSP
