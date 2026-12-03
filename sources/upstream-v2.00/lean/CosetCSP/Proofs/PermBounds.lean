/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.FactorTransfer
import CosetCSP.Proofs.TerminalBlocks
import CosetCSP.Proofs.PhaseAClosure

/-!
# Lemma 5.4(2): the symmetric-group bounds

Let `J` and `K` be perfect subgroups of a finite group which normalize each other and whose
commutator is solvable, and let the group act on a set. If the set has at most `39` points, then
`[J, K]` acts trivially. If it has at most `74` points, then `[J, K]` acts as a `2`-group (the
lemma is stated for `64` points; the same proof reaches `74`).

The proof is by induction on the number of points. A group with several orbits is treated orbit by
orbit. If `J` is intransitive, its orbits are small, and a perfect group on few points has no
solvable normal subgroup (at most `7` points), or only `2`-groups as solvable normal subgroups (at
most `14` points). If `J` and `K` are transitive, take a minimal normal subgroup `D` inside
`[J, K]`. If `D` is intransitive, the images of `J` and `K` on its orbits commute, so both act
regularly, which a perfect group of order at most `37` cannot do. So `D` is regular and abelian,
and the group modulo `D` acts on the set `D`, or on pairs of elements of `D`, which is smaller.
-/

open scoped commutatorElement
open Equiv

namespace CosetCSP

namespace PermBoundAux

open LiftAux PhaseAAux

/-! ## Perfect groups of small order -/

section Small

variable {G : Type} [Group G]

/-- A perfect solvable group is trivial. -/
theorem trivial_of_perfect_solvable [Group.IsSolvable G]
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (x : G) : x = 1 := by
  have h : (⊤ : Subgroup G) = ⊥ := eq_bot_of_perfect_solvable hG
  exact Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x)

/-- A perfect subgroup is a perfect group. -/
theorem perfect_type {A : Subgroup G} (hA : ⁅A, A⁆ = A) :
    ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = ⊤ := by
  refine Subgroup.map_injective A.subtype_injective ?_
  rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hA]

/-- The image of a perfect group is a perfect group. -/
theorem perfect_range {H : Type} [Group H] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (f : G →* H) : ⁅(⊤ : Subgroup f.range), (⊤ : Subgroup f.range)⁆ = ⊤ := by
  have h := map_perfect hG f.rangeRestrict
  rwa [Subgroup.map_top_of_surjective _ f.rangeRestrict_surjective] at h

/-- A perfect group maps trivially into a commutative group. -/
theorem hom_comm_trivial {H : Type} [CommGroup H]
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (f : G →* H) (g : G) : f g = 1 :=
  Abelianization.commutator_subset_ker f
    (show g ∈ commutator G by rw [commutator_def, hG]; exact Subgroup.mem_top g)

/-- A perfect group whose image has pairwise commuting elements maps trivially. -/
theorem hom_trivial_of_commute {H : Type} [Group H]
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (f : G →* H)
    (hc : ∀ a b, f a * f b = f b * f a) (g : G) : f g = 1 := by
  have h1 : ⁅(⊤ : Subgroup f.range), (⊤ : Subgroup f.range)⁆ = ⊥ := by
    refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr ?_)
    rintro ⟨_, a, rfl⟩ _ ⟨_, b, rfl⟩ _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (hc a b)
  have h2 : (⊤ : Subgroup f.range) = ⊥ := (perfect_range hG f).symm.trans h1
  have h3 : (⟨f g, g, rfl⟩ : f.range) ∈ (⊥ : Subgroup f.range) := h2 ▸ Subgroup.mem_top _
  exact congrArg Subtype.val (Subgroup.mem_bot.mp h3)

theorem solvable_of_card_pow [Finite G] {p k : ℕ} (hp : p.Prime) (h : Nat.card G = p ^ k) :
    Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have := (IsPGroup.of_card h).isNilpotent
  infer_instance

/-- A perfect group with a solvable normal subgroup and a solvable quotient is trivial. -/
theorem trivial_of_extension (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] [Group.IsSolvable (G ⧸ N)] (x : G) :
    x = 1 := by
  have : Group.IsSolvable G := by
    refine Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) ?_
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
  exact trivial_of_perfect_solvable hG x

/-- A perfect group acts trivially on at most three points. -/
theorem perm_three {α : Type} [Finite α] (hα : Nat.card α ≤ 3)
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (f : G →* Perm α) (g : G) : f g = 1 := by
  classical
  have := Fintype.ofFinite α
  rcases le_or_gt (Nat.card α) 1 with h1 | h1
  · have : Subsingleton α := Finite.card_le_one_iff_subsingleton.mp h1
    exact Subsingleton.elim _ _
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp h1
  have hmem : ∀ g, f g ∈ alternatingGroup α := fun g =>
    Perm.mem_alternatingGroup.mpr (hom_comm_trivial hG (Perm.sign.comp f) g)
  let f' : G →* alternatingGroup α := f.codRestrict _ hmem
  have h2 : 2 * Nat.card (alternatingGroup α) = (Nat.card α).factorial := by
    rw [← Nat.card_perm, ← alternatingGroup.index_eq_two (α := α), mul_comm]
    exact (alternatingGroup α).card_mul_index
  have : Group.IsSolvable (alternatingGroup α) := by
    have h3 : Nat.card α = 2 ∨ Nat.card α = 3 := by omega
    rcases h3 with h3 | h3
    · have e : Nat.card (alternatingGroup α) = 1 := by
        rw [h3, show (2 : ℕ).factorial = 2 from rfl] at h2
        omega
      exact solvable_of_card_pow (k := 0) Nat.prime_three (by rw [e, pow_zero])
    · have e : Nat.card (alternatingGroup α) = 3 := by
        rw [h3, show (3 : ℕ).factorial = 6 from rfl] at h2
        omega
      exact solvable_of_card_pow (k := 1) Nat.prime_three (by rw [e, pow_one])
  have h := trivial_of_perfect_solvable (G := f'.range) (perfect_range hG f') ⟨f' g, g, rfl⟩
  exact congrArg (fun a : f'.range => ((a.1 : alternatingGroup α) : Perm α)) h

/-- A perfect group has a single Sylow `p`-subgroup if it has at most three. -/
theorem sylow_one [Finite G] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (p : ℕ) [Fact p.Prime]
    (h : Nat.card (Sylow p G) ≤ 3) : Subsingleton (Sylow p G) := by
  refine ⟨fun P Q => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have ht := DFunLike.congr_fun (perm_three h hG (MulAction.toPermHom G (Sylow p G)) g) P
  exact ht.symm.trans hg

theorem sylow_index [Finite G] {p a m : ℕ} [Fact p.Prime] (P : Sylow p G)
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) : (P : Subgroup G).index = m := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have hf : (p ^ a * m).factorization p = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  have hc : Nat.card (P : Subgroup G) = p ^ a := by rw [P.card_eq_multiplicity, h, hf]
  have h2 := (P : Subgroup G).card_mul_index
  rw [hc, h] at h2
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h2

/-- A perfect group of order at most `32` is trivial. -/
theorem trivial_of_card_le [Finite G] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (h : Nat.card G ≤ 32) (x : G) : x = 1 := by
  have hpow : ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k → x = 1 := fun p k hp e => by
    have := solvable_of_card_pow (G := G) hp e
    exact trivial_of_perfect_solvable hG x
  have key : ∀ p a m r k : ℕ, p.Prime → r.Prime → Nat.card G = p ^ a * m → ¬ p ∣ m →
      m = r ^ k → (∀ d, d ∣ m → d ≡ 1 [MOD p] → d ≤ 3) → x = 1 := by
    intro p a m r k hp hr e hm hmr hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hi := sylow_index P e hm
    have h3 := hd _ (hi ▸ P.card_dvd_index) (card_sylow_modEq_one p G)
    have := sylow_one hG p h3
    have : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    have : Group.IsSolvable (P : Subgroup G) := by
      have := P.isPGroup'.isNilpotent
      infer_instance
    have : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
      solvable_of_card_pow (k := k) hr (by
        rw [← Subgroup.index_eq_card, hi, hmr])
    exact trivial_of_extension hG (P : Subgroup G) x
  have small : ∀ m p : ℕ, m ≤ 3 → 0 < m → ∀ d, d ∣ m → d ≡ 1 [MOD p] → d ≤ 3 :=
    fun m _ hm h0 d hd _ => (Nat.le_of_dvd h0 hd).trans hm
  have h0 : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  rw [hn] at h h0
  interval_cases n
  · exact hpow 2 0 Nat.prime_two (by omega)
  · exact hpow 2 1 Nat.prime_two (by omega)
  · exact hpow 3 1 Nat.prime_three (by omega)
  · exact hpow 2 2 Nat.prime_two (by omega)
  · exact hpow 5 1 (by norm_num) (by omega)
  · exact key 3 1 2 2 1 Nat.prime_three Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 3 (by norm_num) (by norm_num))
  · exact hpow 7 1 (by norm_num) (by omega)
  · exact hpow 2 3 Nat.prime_two (by omega)
  · exact hpow 3 2 Nat.prime_three (by omega)
  · exact key 5 1 2 2 1 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 5 (by norm_num) (by norm_num))
  · exact hpow 11 1 (by norm_num) (by omega)
  · exact key 2 2 3 3 1 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
      (small 3 2 (by norm_num) (by norm_num))
  · exact hpow 13 1 (by norm_num) (by omega)
  · exact key 7 1 2 2 1 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 7 (by norm_num) (by norm_num))
  · exact key 5 1 3 3 1 (by norm_num) Nat.prime_three (by omega) (by norm_num) (by norm_num)
      (small 3 5 (by norm_num) (by norm_num))
  · exact hpow 2 4 Nat.prime_two (by omega)
  · exact hpow 17 1 (by norm_num) (by omega)
  · exact key 3 2 2 2 1 Nat.prime_three Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 3 (by norm_num) (by norm_num))
  · exact hpow 19 1 (by norm_num) (by omega)
  · refine key 5 1 4 2 2 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      fun d hd hm => ?_
    have := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    omega
  · exact key 7 1 3 3 1 (by norm_num) Nat.prime_three (by omega) (by norm_num) (by norm_num)
      (small 3 7 (by norm_num) (by norm_num))
  · exact key 11 1 2 2 1 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 11 (by norm_num) (by norm_num))
  · exact hpow 23 1 (by norm_num) (by omega)
  · exact key 2 3 3 3 1 Nat.prime_two Nat.prime_three (by omega) (by norm_num) (by norm_num)
      (small 3 2 (by norm_num) (by norm_num))
  · exact hpow 5 2 (by norm_num) (by omega)
  · exact key 13 1 2 2 1 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (small 2 13 (by norm_num) (by norm_num))
  · exact hpow 3 3 Nat.prime_three (by omega)
  · refine key 7 1 4 2 2 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      fun d hd hm => ?_
    have := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    omega
  · exact hpow 29 1 (by norm_num) (by omega)
  · have s : Squarefree (2 * 3 * 5) := by
      rw [Nat.squarefree_mul (by norm_num), Nat.squarefree_mul (by norm_num)]
      exact ⟨⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩,
        (show Nat.Prime 5 by norm_num).prime.squarefree⟩
    have := IsZGroup.of_squarefree (G := G) (by rw [hn]; exact s)
    exact trivial_of_perfect_solvable hG x
  · exact hpow 31 1 (by norm_num) (by omega)
  · exact hpow 2 5 Nat.prime_two (by omega)

/-- A perfect group acts trivially on at most four points. -/
theorem perm_four {α : Type} [Finite α] (hα : Nat.card α ≤ 4)
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (f : G →* Perm α) (g : G) : f g = 1 := by
  have hcard : Nat.card f.range ≤ 32 := by
    refine (Subgroup.card_le_card_group f.range).trans ?_
    rw [Nat.card_perm]
    exact (Nat.factorial_le hα).trans (by decide)
  exact congrArg Subtype.val
    (trivial_of_card_le (perfect_range hG f) hcard ⟨f g, g, rfl⟩)

/-- A perfect group of order at most `37` is trivial. -/
theorem trivial_of_card_le37 [Finite G] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (h : Nat.card G ≤ 37) (x : G) : x = 1 := by
  by_cases h32 : Nat.card G ≤ 32
  · exact trivial_of_card_le hG h32 x
  -- a normal Sylow subgroup with a quotient of prime-power order
  have key : ∀ p a m r k : ℕ, p.Prime → r.Prime → Nat.card G = p ^ a * m → ¬ p ∣ m →
      m = r ^ k → (∀ _ : Fact p.Prime, Subsingleton (Sylow p G)) → x = 1 := by
    intro p a m r k hp hr e hm hmr hone
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hi := sylow_index P e hm
    have := hone ⟨hp⟩
    have : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    have : Group.IsSolvable (P : Subgroup G) := by
      have := P.isPGroup'.isNilpotent
      infer_instance
    have : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
      solvable_of_card_pow (k := k) hr (by rw [← Subgroup.index_eq_card, hi, hmr])
    exact trivial_of_extension hG (P : Subgroup G) x
  have one : ∀ p a m : ℕ, Nat.card G = p ^ a * m → ¬ p ∣ m → 0 < m → m < p →
      ∀ _ : Fact p.Prime, Subsingleton (Sylow p G) := by
    intro p a m e hm h0 hmp _
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hi := sylow_index P e hm
    have hdvd : Nat.card (Sylow p G) ∣ m := hi ▸ P.card_dvd_index
    have hle := Nat.le_of_dvd h0 hdvd
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact (Nat.card_eq_one_iff_unique.mp hmod).1
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  have h33 : 33 ≤ n := by omega
  rw [hn] at h
  interval_cases n
  · exact key 11 1 3 3 1 (by norm_num) Nat.prime_three (by omega) (by norm_num) (by norm_num)
      (one 11 1 3 (by omega) (by norm_num) (by norm_num) (by norm_num))
  · exact key 17 1 2 2 1 (by norm_num) Nat.prime_two (by omega) (by norm_num) (by norm_num)
      (one 17 1 2 (by omega) (by norm_num) (by norm_num) (by norm_num))
  · exact key 7 1 5 5 1 (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (one 7 1 5 (by omega) (by norm_num) (by norm_num) (by norm_num))
  · -- order `36`: at most four Sylow `3`-subgroups
    refine key 3 2 4 2 2 Nat.prime_three Nat.prime_two (by omega) (by norm_num) (by norm_num)
      fun _ => ⟨fun P Q => ?_⟩
    have hi : (P : Subgroup G).index = 4 :=
      sylow_index P (show Nat.card G = 3 ^ 2 * 4 by omega) (by norm_num)
    have h4 : Nat.card (Sylow 3 G) ≤ 4 :=
      Nat.le_of_dvd (by norm_num) (hi ▸ P.card_dvd_index)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    have ht := DFunLike.congr_fun (perm_four h4 hG (MulAction.toPermHom G (Sylow 3 G)) g) P
    exact ht.symm.trans hg
  · have := solvable_of_card_pow (G := G) (p := 37) (k := 1) (by norm_num) (by omega)
    exact trivial_of_perfect_solvable hG x

end Small

/-! ## Induced actions -/

section Actions

variable {G : Type} [Group G] {α : Type}

/-- A permutation action is transitive. -/
def Trans (f : G →* Perm α) : Prop := ∀ x y, ∃ g, f g x = y

theorem apply_inv_apply (f : G →* Perm α) (g : G) (x : α) : f g⁻¹ (f g x) = x := by
  rw [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]

theorem apply_apply_inv (f : G →* Perm α) (g : G) (x : α) : f g (f g⁻¹ x) = x := by
  rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]

theorem apply_mul' (f : G →* Perm α) (g g' : G) (x : α) : f (g * g') x = f g (f g' x) := by
  rw [map_mul, Perm.mul_apply]

/-- The action on an invariant set. -/
def subAct (f : G →* Perm α) (P : α → Prop) (h : ∀ g x, P x → P (f g x)) :
    G →* Perm {x // P x} where
  toFun g :=
    { toFun := fun x => ⟨f g x.1, h g x.1 x.2⟩
      invFun := fun x => ⟨f g⁻¹ x.1, h g⁻¹ x.1 x.2⟩
      left_inv := fun x => Subtype.ext (apply_inv_apply f g x.1)
      right_inv := fun x => Subtype.ext (apply_apply_inv f g x.1) }
  map_one' := Equiv.ext fun x => Subtype.ext (by
    change f 1 x.1 = x.1
    rw [map_one, Perm.one_apply])
  map_mul' g g' := Equiv.ext fun x => Subtype.ext (apply_mul' f g g' x.1)

theorem subAct_val (f : G →* Perm α) (P : α → Prop) (h : ∀ g x, P x → P (f g x)) (g : G)
    (x : {x // P x}) : (subAct f P h g x).1 = f g x.1 := rfl

/-- The action on the classes of an invariant equivalence relation. -/
def quotAct (f : G →* Perm α) (s : Setoid α) (h : ∀ g x y, s x y → s (f g x) (f g y)) :
    G →* Perm (Quotient s) where
  toFun g :=
    { toFun := Quotient.map (f g) (fun x y e => h g x y e)
      invFun := Quotient.map (f g⁻¹) (fun x y e => h g⁻¹ x y e)
      left_inv := fun q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk s) (apply_inv_apply f g x)
      right_inv := fun q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk s) (apply_apply_inv f g x) }
  map_one' := Equiv.ext fun q => Quotient.inductionOn q fun x =>
    congrArg (Quotient.mk s) (by rw [map_one, Perm.one_apply])
  map_mul' g g' := Equiv.ext fun q => Quotient.inductionOn q fun x =>
    congrArg (Quotient.mk s) (apply_mul' f g g' x)

theorem quotAct_mk (f : G →* Perm α) (s : Setoid α) (h : ∀ g x y, s x y → s (f g x) (f g y))
    (g : G) (x : α) : quotAct f s h g (Quotient.mk s x) = Quotient.mk s (f g x) := rfl

/-- The orbits of a subgroup. -/
def orbSetoid (f : G →* Perm α) (N : Subgroup G) : Setoid α where
  r x y := ∃ a ∈ N, f a x = y
  iseqv :=
    { refl := fun x => ⟨1, N.one_mem, by rw [map_one, Perm.one_apply]⟩
      symm := fun ⟨a, ha, e⟩ => ⟨a⁻¹, N.inv_mem ha, e ▸ apply_inv_apply f a _⟩
      trans := fun ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
        ⟨b * a, N.mul_mem hb ha, by rw [apply_mul', e, e']⟩ }

theorem orbSetoid_invariant (f : G →* Perm α) (N : Subgroup G) [hN : N.Normal] (g : G) (x y : α)
    (h : orbSetoid f N x y) : orbSetoid f N (f g x) (f g y) := by
  obtain ⟨a, ha, e⟩ := h
  refine ⟨g * a * g⁻¹, hN.conj_mem a ha g, ?_⟩
  rw [apply_mul', apply_mul', apply_inv_apply, e]

/-- The action on the orbits of a normal subgroup. -/
abbrev blockAct (f : G →* Perm α) (N : Subgroup G) [N.Normal] :
    G →* Perm (Quotient (orbSetoid f N)) :=
  quotAct f _ (orbSetoid_invariant f N)

/-- In a transitive action all orbits of a normal subgroup have the same size. -/
theorem card_eq_blocks [Finite α] (f : G →* Perm α) (ht : Trans f) (N : Subgroup G) [N.Normal]
    (x : α) : Nat.card α =
      Nat.card (Quotient (orbSetoid f N)) * Nat.card {y // orbSetoid f N x y} := by
  classical
  let s := orbSetoid f N
  have e : ∀ q : Quotient s, Nonempty ({y // Quotient.mk s y = q} ≃ {y // s x y}) := by
    intro q
    obtain ⟨z, rfl⟩ : ∃ z, Quotient.mk s z = q := Quotient.exists_rep q
    obtain ⟨g, hg⟩ := ht z x
    have fwd : ∀ y, Quotient.mk s y = Quotient.mk s z → s x (f g y) := by
      intro y hy
      have h1 := orbSetoid_invariant f N g _ _ (Quotient.exact hy)
      rw [hg] at h1
      exact s.iseqv.symm h1
    have bwd : ∀ y, s x y → Quotient.mk s (f g⁻¹ y) = Quotient.mk s z := by
      intro y hy
      have h1 := orbSetoid_invariant f N g⁻¹ _ _ hy
      rw [← hg, apply_inv_apply] at h1
      exact Quotient.sound (s.iseqv.symm h1)
    exact ⟨{ toFun := fun y => ⟨f g y.1, fwd y.1 y.2⟩
             invFun := fun y => ⟨f g⁻¹ y.1, bwd y.1 y.2⟩
             left_inv := fun y => Subtype.ext (apply_inv_apply f g y.1)
             right_inv := fun y => Subtype.ext (apply_apply_inv f g y.1) }⟩
  have := Fintype.ofFinite (Quotient s)
  rw [Nat.card_congr ((Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans
    ((Equiv.sigmaCongrRight fun q => Classical.choice (e q)).trans
      (Equiv.sigmaEquivProd _ _))), Nat.card_prod]

/-- Without transitivity every orbit is smaller than the set. -/
theorem orbit_lt [Finite α] (f : G →* Perm α) (h : ¬ Trans f) (x : α) :
    Nat.card {y // ∃ g, f g x = y} < Nat.card α := by
  obtain ⟨y, hy⟩ : ∃ y, ¬ ∃ g, f g x = y := by
    by_contra hc
    push Not at hc
    refine h fun a b => ?_
    obtain ⟨g, hg⟩ := hc a
    obtain ⟨g', hg'⟩ := hc b
    refine ⟨g' * g⁻¹, ?_⟩
    rw [apply_mul', ← hg, apply_inv_apply, hg']
  exact Finite.card_subtype_lt (x := y) hy

/-- The action on an orbit. -/
abbrev orbitAct (f : G →* Perm α) (x : α) : G →* Perm {y // ∃ g, f g x = y} :=
  subAct f _ fun g _ ⟨g', e⟩ => ⟨g * g', by rw [apply_mul', e]⟩

theorem mem_orbit_self (f : G →* Perm α) (x : α) : ∃ g, f g x = x :=
  ⟨1, by rw [map_one, Perm.one_apply]⟩

/-- A subgroup acting through `p`-power orders on every point is a `p`-group. -/
theorem isPGroup_of_pointwise [Finite α] (f : G →* Perm α) (hf : Function.Injective f) (p : ℕ)
    (B : Subgroup G) (h : ∀ b ∈ B, ∀ x, ∃ k, f (b ^ p ^ k) x = x) : IsPGroup p B := by
  classical
  have := Fintype.ofFinite α
  rintro ⟨b, hb⟩
  choose k hk using h b hb
  refine ⟨Finset.univ.sup k, Subtype.ext (hf (Equiv.ext fun x => ?_))⟩
  change f (b ^ p ^ Finset.univ.sup k) x = f 1 x
  have hle : k x ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ x)
  rw [← Nat.add_sub_of_le hle, pow_add, pow_mul, map_pow, map_one, Perm.one_apply]
  exact Perm.pow_apply_eq_self_of_apply_eq_self (hk x) _

/-- Two commuting transitive groups of permutations are regular. -/
theorem card_eq_of_commuting [Finite α] [Nonempty α] (A B : Subgroup (Perm α))
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hA : ∀ x y, ∃ a ∈ A, a x = y)
    (hB : ∀ x y, ∃ b ∈ B, b x = y) : Nat.card A = Nat.card α := by
  obtain ⟨x0⟩ := ‹Nonempty α›
  refine Nat.card_eq_of_bijective (fun a : A => a.1 x0) ⟨fun a a' e => ?_, fun y => ?_⟩
  · refine Subtype.ext (Equiv.ext fun y => ?_)
    obtain ⟨b, hb, rfl⟩ := hB x0 y
    have h1 := DFunLike.congr_fun (hc a.1 a.2 b hb) x0
    have h2 := DFunLike.congr_fun (hc a'.1 a'.2 b hb) x0
    simp only [Perm.mul_apply] at h1 h2
    rw [h1, h2]
    exact congrArg b e
  · obtain ⟨a, ha, e⟩ := hA x0 y
    exact ⟨⟨a, ha⟩, e⟩

/-- Classes with at least two elements are at most half as many as the elements. -/
theorem two_mul_card_quotient_le [Finite α] (s : Setoid α)
    (h : ∀ x, ∃ y, y ≠ x ∧ s x y) : 2 * Nat.card (Quotient s) ≤ Nat.card α := by
  choose other hne hrel using h
  let pick : Quotient s × Bool → α := fun q => bif q.2 then other q.1.out else q.1.out
  have hcls : ∀ q, Quotient.mk s (pick q) = q.1 := by
    rintro ⟨q, b⟩
    cases b
    · exact q.out_eq
    · exact (Quotient.sound (s.iseqv.symm (hrel q.out))).trans q.out_eq
  have hinj : Function.Injective pick := by
    rintro ⟨q, b⟩ ⟨q', b'⟩ e
    have hq : q = q' :=
      (hcls (q, b)).symm.trans ((congrArg (Quotient.mk s) e).trans (hcls (q', b')))
    subst hq
    cases b <;> cases b'
    · rfl
    · exact (hne _ e.symm).elim
    · exact (hne _ e).elim
    · rfl
  have := Nat.card_le_card_of_injective pick hinj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this

end Actions

/-! ## Minimal normal subgroups, regular actions -/

section Regular

variable {G : Type} [Group G] [Finite G]

/-- A solvable minimal normal subgroup is elementary abelian. -/
theorem minimal_solvable {D : Subgroup G} (hD : IsMinimalNormal D) (hs : Group.IsSolvable D) :
    (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧ ∃ p : ℕ, p.Prime ∧ ∀ a ∈ D, a ^ p = 1 := by
  have := hD.1
  have hab : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := by
    have h1 : ⁅D, D⁆ = ⊥ := by
      refine (hD.2.2 _ inferInstance (Subgroup.commutator_le_self D)).resolve_right fun e => ?_
      exact hD.2.1 (eq_bot_of_perfect_solvable e)
    intro a ha b hb
    exact (Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h1 hb) a ha)
  refine ⟨hab, ?_⟩
  have : Nontrivial D := (Subgroup.nontrivial_iff_ne_bot D).mpr hD.2.1
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd
    (show Nat.card D ≠ 1 from (Finite.one_lt_card (α := D)).ne')
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let E : Subgroup G :=
    { carrier := {x | x ∈ D ∧ x ^ p = 1}
      one_mem' := ⟨D.one_mem, one_pow p⟩
      mul_mem' := fun {x y} hx hy => ⟨D.mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hab x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun hx => ⟨D.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hE : E.Normal := ⟨fun x hx g => ⟨hD.1.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  have hED : E = D := by
    refine (hD.2.2 E hE fun x hx => hx.1).resolve_left fun e => ?_
    have h1 : (a : G) ∈ E := ⟨a.2, by
      have := pow_orderOf_eq_one a
      rw [ha] at this
      exact congrArg Subtype.val this⟩
    rw [e, Subgroup.mem_bot] at h1
    have h2 : a = 1 := Subtype.ext h1
    rw [h2, orderOf_one] at ha
    exact hp.one_lt.ne ha
  refine ⟨p, hp, fun x hx => ?_⟩
  rw [← hED] at hx
  exact hx.2

/-- A transitive abelian subgroup of a faithful action is regular and equals its centralizer. -/
theorem regular_data {α : Type} [Finite α] (f : G →* Perm α) (hf : Function.Injective f)
    (D : Subgroup G) (hab : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a)
    (ht : ∀ x y, ∃ d ∈ D, f d x = y) (x0 : α) :
    Nat.card D = Nat.card α ∧ ∀ g, (∀ d ∈ D, g * d = d * g) → g ∈ D := by
  have fix : ∀ g : G, (∀ d ∈ D, g * d = d * g) → f g x0 = x0 → g = 1 := by
    intro g hg h0
    refine hf (Equiv.ext fun y => ?_)
    obtain ⟨d, hd, rfl⟩ := ht x0 y
    rw [map_one, Perm.one_apply, ← apply_mul', hg d hd, apply_mul', h0]
  refine ⟨Nat.card_eq_of_bijective (fun d : D => f d.1 x0) ⟨fun d e h => ?_, fun y => ?_⟩, ?_⟩
  · have h1 : e.1⁻¹ * d.1 = 1 := by
      refine fix _ (fun c hc => hab _ (D.mul_mem (D.inv_mem e.2) d.2) c hc) ?_
      rw [apply_mul', show f d.1 x0 = f e.1 x0 from h, apply_inv_apply]
    exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  · obtain ⟨d, hd, e⟩ := ht x0 y
    exact ⟨⟨d, hd⟩, e⟩
  · intro g hg
    obtain ⟨d, hd, e⟩ := ht x0 (f g x0)
    have h1 : d⁻¹ * g = 1 := by
      refine fix _ (fun c hc => ?_) (by rw [apply_mul', ← e, apply_inv_apply])
      have h2 : d⁻¹ * c = c * d⁻¹ := hab _ (D.inv_mem hd) c hc
      rw [mul_assoc, hg c hc, ← mul_assoc, h2, mul_assoc]
    rwa [← inv_mul_eq_one.mp h1]

end Regular

/-! ## Actions of a perfect group on a small group -/

section SmallAut

variable {G D : Type} [Group G] [Group D]

/-- The action by automorphisms on the elements other than `1`. -/
abbrev neOneAct (ψ : G →* MulAut D) : G →* Perm {d : D // d ≠ 1} :=
  subAct ((MulAction.toPermHom (MulAut D) D).comp ψ) _ fun g d hd h =>
    hd ((ψ g).injective (h.trans (map_one (ψ g)).symm))

theorem eq_one_of_neOne (ψ : G →* MulAut D) (g : G) (h : neOneAct ψ g = 1) : ψ g = 1 := by
  refine MulEquiv.ext fun d => ?_
  by_cases hd : d = 1
  · rw [hd, map_one, map_one]
  · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨d, hd⟩)

theorem card_neOne_lt [Finite D] : Nat.card {d : D // d ≠ 1} < Nat.card D :=
  Finite.card_subtype_lt (x := 1) fun h => h rfl

theorem aut_trivial_of_card_le [Finite D] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (ψ : G →* MulAut D) (h : Nat.card D ≤ 5) (g : G) : ψ g = 1 :=
  eq_one_of_neOne ψ g (perm_four (by have := card_neOne_lt (D := D); omega) hG _ g)

theorem aut_trivial_of_prime [Finite D] (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (ψ : G →* MulAut D) {p : ℕ} (hp : p.Prime) (h : Nat.card D = p) (g : G) : ψ g = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic D := isCyclic_of_prime_card h
  let e := IsCyclic.mulAutMulEquiv D
  have h1 := hom_comm_trivial hG (e.toMonoidHom.comp ψ) g
  exact e.injective (h1.trans (map_one e).symm)

/-- The classes `{d, d⁻¹}` of the elements other than `1`. -/
def pairSetoid (D : Type) [Group D] : Setoid {d : D // d ≠ 1} where
  r x y := y.1 = x.1 ∨ y.1 = x.1⁻¹
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm) fun e => Or.inr (by rw [e, inv_inv])
      trans := fun h h' => by
        rcases h with e | e <;> rcases h' with e' | e'
        · exact Or.inl (e'.trans e)
        · exact Or.inr (by rw [e', e])
        · exact Or.inr (e'.trans e)
        · exact Or.inl (by rw [e', e, inv_inv]) }

/-- The action on the classes `{d, d⁻¹}`. -/
abbrev pairAct (ψ : G →* MulAut D) : G →* Perm (Quotient (pairSetoid D)) :=
  quotAct (neOneAct ψ) (pairSetoid D) fun g x y h => by
    rcases h with e | e
    · exact Or.inl (congrArg (ψ g) e)
    · exact Or.inr ((congrArg (ψ g) e).trans (map_inv (ψ g) x.1))

theorem pm_of_pairAct (ψ : G →* MulAut D) (g : G) (h : pairAct ψ g = 1) (d : D) :
    ψ g d = d ∨ ψ g d = d⁻¹ := by
  by_cases hd : d = 1
  · exact Or.inl (by rw [hd, map_one])
  have h1 := DFunLike.congr_fun h (Quotient.mk (pairSetoid D) ⟨d, hd⟩)
  have h2 := Quotient.exact h1.symm
  exact h2

theorem two_mul_card_pairs_le [Finite D] (h2 : ∀ d : D, d ≠ 1 → d⁻¹ ≠ d) :
    2 * Nat.card (Quotient (pairSetoid D)) ≤ Nat.card {d : D // d ≠ 1} :=
  two_mul_card_quotient_le _ fun x =>
    ⟨⟨x.1⁻¹, inv_ne_one.mpr x.2⟩, fun e => h2 x.1 x.2 (congrArg Subtype.val e), Or.inr rfl⟩

theorem inv_ne_self {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {d : D} (hd : d ^ p = 1)
    (h1 : d ≠ 1) : d⁻¹ ≠ d := by
  intro e
  have h2 : d ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← e]
    exact inv_mul_cancel d
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hodd)
  have h3 := pow_gcd_eq_one.mpr ⟨h2, hd⟩
  rw [hc.gcd_eq_one, pow_one] at h3
  exact h1 h3

end SmallAut

/-! ## Solvable normal subgroups of a perfect group on few points -/

/-- A perfect group on at most seven points: its solvable normal subgroups act trivially. -/
theorem seven (n : ℕ) : ∀ (G : Type) [Group G] [Finite G],
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ →
    ∀ (B : Subgroup G) [B.Normal], Group.IsSolvable B → ∀ (α : Type) [Finite α],
    Nat.card α = n → n ≤ 7 → ∀ (f : G →* Perm α), ∀ b ∈ B, f b = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hG B _ hB α _ hα hn f b hb
    by_cases ht : Trans f
    swap
    · refine Equiv.ext fun x => ?_
      have hlt := hα ▸ orbit_lt f ht x
      have h := ih _ hlt G hG B hB _ rfl (by omega) (orbitAct f x) b hb
      exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x, mem_orbit_self f x⟩)
    let g := f.rangeRestrict
    let ι := f.range.subtype
    have hι : Function.Injective ι := f.range.subtype_injective
    have hG1 : ⁅(⊤ : Subgroup f.range), (⊤ : Subgroup f.range)⁆ = ⊤ := perfect_range hG f
    have : (B.map g).Normal := Subgroup.Normal.map inferInstance g f.rangeRestrict_surjective
    have hB1 : Group.IsSolvable (B.map g) :=
      Group.isSolvable_of_surjective (f := g.subgroupMap B) (g.subgroupMap_surjective B)
    suffices h : B.map g = ⊥ by
      have h1 : g b ∈ B.map g := Subgroup.mem_map_of_mem g hb
      rw [h, Subgroup.mem_bot] at h1
      exact congrArg Subtype.val h1
    by_contra hne
    obtain ⟨D, hD, hDB⟩ := exists_minimalNormal_le (B.map g) inferInstance hne
    have := hD.1
    have hDs : Group.IsSolvable D := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion hDB) (Subgroup.inclusion_injective hDB)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    have ht1 : Trans ι := fun x y => by
      obtain ⟨a, ha⟩ := ht x y
      exact ⟨g a, ha⟩
    have hmove : ∀ x, ∃ d ∈ D, ι d x ≠ x := by
      intro x
      obtain ⟨d, hd, hd1⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
      obtain ⟨y, hy⟩ : ∃ y, ι d y ≠ y := by
        by_contra hc
        push Not at hc
        exact hd1 (hι (Equiv.ext fun y => by rw [map_one]; exact hc y))
      obtain ⟨a, rfl⟩ := ht1 x y
      refine ⟨a⁻¹ * d * a, by simpa using hD.1.conj_mem d hd a⁻¹, fun e => hy ?_⟩
      have h1 := congrArg (ι a) e
      rwa [apply_mul', apply_mul', apply_apply_inv] at h1
    have : Nonempty α := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      obtain ⟨d, hd, hd1⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
      exact hd1 (hι (Equiv.ext fun y => (hc.false y).elim))
    obtain ⟨x0⟩ := ‹Nonempty α›
    have hblock : 2 ≤ Nat.card {y // orbSetoid ι D x0 y} := by
      obtain ⟨d, hd, hmv⟩ := hmove x0
      have : Nontrivial {y // orbSetoid ι D x0 y} :=
        ⟨⟨x0, Setoid.refl' _ x0⟩, ⟨ι d x0, d, hd, rfl⟩,
          fun e => hmv (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    have hcount := card_eq_blocks ι ht1 D x0
    have hQ : Nat.card (Quotient (orbSetoid ι D)) ≤ 3 := by
      have h1 := Nat.mul_le_mul_left (Nat.card (Quotient (orbSetoid ι D))) hblock
      omega
    have htr : ∀ x y, ∃ d ∈ D, ι d x = y := by
      intro x y
      obtain ⟨a, ha⟩ := ht1 x y
      have h1 := DFunLike.congr_fun (perm_three hQ hG1 (blockAct ι D) a) (Quotient.mk _ x)
      have h2 : Quotient.mk (orbSetoid ι D) y = Quotient.mk _ x := ha ▸ h1
      exact Setoid.symm' _ (Quotient.exact h2)
    obtain ⟨hcard, hcent⟩ := regular_data ι hι D hab htr x0
    let ψ : f.range →* MulAut D := MulAut.conjNormal
    have hψ : ∀ a, ψ a = 1 := by
      intro a
      rcases le_or_gt (Nat.card D) 5 with h5 | h5
      · exact aut_trivial_of_card_le hG1 ψ h5 a
      have h67 : Nat.card D = 6 ∨ Nat.card D = 7 := by omega
      rcases h67 with h6 | h7
      · have hpg : IsPGroup p D := fun d => ⟨1, by
          rw [pow_one]; exact Subtype.ext (hpow d.1 d.2)⟩
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨k, hk⟩ := hpg.exists_card_eq
        have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := k) (by rw [← hk, h6]; norm_num)
        have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := k) (by rw [← hk, h6]; norm_num)
        have f2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
        have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
        exact absurd (f2.trans f3.symm) (by norm_num)
      · exact aut_trivial_of_prime hG1 ψ (by norm_num) h7 a
    have hall : ∀ a : f.range, a ∈ D := fun a => hcent a fun d hd => by
      have h1 := congrArg Subtype.val (DFunLike.congr_fun (hψ a) ⟨d, hd⟩)
      rw [MulAut.conjNormal_apply] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    refine hD.2.1 ((Subgroup.eq_bot_iff_forall D).mpr fun d _ => ?_)
    have : Group.IsSolvable f.range := Group.isSolvable_of_isSolvable_injective
      (f := (MonoidHom.id f.range).codRestrict D hall)
      fun _ _ e => congrArg Subtype.val e
    exact trivial_of_perfect_solvable hG1 d

/-- A perfect group on at most fourteen points: its solvable normal subgroups act as
`2`-groups. -/
theorem fourteen (n : ℕ) : ∀ (G : Type) [Group G] [Finite G],
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ →
    ∀ (B : Subgroup G) [B.Normal], Group.IsSolvable B → ∀ (α : Type) [Finite α],
    Nat.card α = n → n ≤ 14 → ∀ (f : G →* Perm α), IsPGroup 2 (B.map f) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hG B _ hB α _ hα hn f
    let g := f.rangeRestrict
    let ι := f.range.subtype
    have hι : Function.Injective ι := f.range.subtype_injective
    have hG1 : ⁅(⊤ : Subgroup f.range), (⊤ : Subgroup f.range)⁆ = ⊤ := perfect_range hG f
    have : (B.map g).Normal := Subgroup.Normal.map inferInstance g f.rangeRestrict_surjective
    have hB1 : Group.IsSolvable (B.map g) :=
      Group.isSolvable_of_surjective (f := g.subgroupMap B) (g.subgroupMap_surjective B)
    suffices h : IsPGroup 2 (B.map g) by
      have e : (B.map g).map ι = B.map f := by
        rw [Subgroup.map_map]
        rfl
      exact e ▸ h.map ι
    by_cases ht : Trans ι
    swap
    · refine isPGroup_of_pointwise ι hι 2 _ fun b hb x => ?_
      have hlt := hα ▸ orbit_lt ι ht x
      have h := ih _ hlt f.range hG1 (B.map g) hB1 _ rfl (by omega) (orbitAct ι x)
      obtain ⟨k, hk⟩ := h ⟨_, Subgroup.mem_map_of_mem (orbitAct ι x) hb⟩
      have hk' : orbitAct ι x (b ^ 2 ^ k) = 1 := by
        rw [map_pow]
        exact congrArg Subtype.val hk
      refine ⟨k, ?_⟩
      exact congrArg Subtype.val (DFunLike.congr_fun hk' ⟨x, mem_orbit_self ι x⟩)
    by_cases hne : B.map g = ⊥
    · rw [hne]
      exact IsPGroup.of_bot
    obtain ⟨D, hD, hDB⟩ := exists_minimalNormal_le (B.map g) inferInstance hne
    have := hD.1
    have hDs : Group.IsSolvable D := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion hDB) (Subgroup.inclusion_injective hDB)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d0, hd0, hd01⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
    obtain ⟨y0, hy0⟩ : ∃ y, ι d0 y ≠ y := by
      by_contra hc
      push Not at hc
      exact hd01 (hι (Equiv.ext fun y => by rw [map_one]; exact hc y))
    have hmove : ∀ x, ∃ d ∈ D, ι d x ≠ x := by
      intro x
      obtain ⟨a, rfl⟩ := ht x y0
      refine ⟨a⁻¹ * d0 * a, by simpa using hD.1.conj_mem d0 hd0 a⁻¹, fun e => hy0 ?_⟩
      have h1 := congrArg (ι a) e
      rwa [apply_mul', apply_mul', apply_apply_inv] at h1
    have hblock : ∀ x, 2 ≤ Nat.card {y // orbSetoid ι D x y} := by
      intro x
      obtain ⟨d, hd, hmv⟩ := hmove x
      have : Nontrivial {y // orbSetoid ι D x y} :=
        ⟨⟨x, Setoid.refl' _ x⟩, ⟨ι d x, d, hd, rfl⟩,
          fun e => hmv (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    have hcount := card_eq_blocks ι ht D y0
    rcases le_or_gt (Nat.card (Quotient (orbSetoid ι D))) 1 with hc | hc
    swap
    · have h5 : 5 ≤ Nat.card (Quotient (orbSetoid ι D)) := by
        by_contra h4
        have : Nontrivial (Quotient (orbSetoid ι D)) := Finite.one_lt_card_iff_nontrivial.mp hc
        obtain ⟨q, q', hqq⟩ := exists_pair_ne (Quotient (orbSetoid ι D))
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨x', rfl⟩ := Quotient.exists_rep q'
        obtain ⟨a, ha⟩ := ht x x'
        have h1 := DFunLike.congr_fun
          (perm_four (by omega) hG1 (blockAct ι D) a) (Quotient.mk _ x)
        exact hqq (h1.symm.trans (congrArg (Quotient.mk _) ha))
      have h2 : Nat.card {y // orbSetoid ι D y0 y} = 2 := by
        have h3 := Nat.mul_le_mul_right (Nat.card {y // orbSetoid ι D y0 y}) h5
        have := hblock y0
        omega
      have hsize : ∀ x, Nat.card {y // orbSetoid ι D x y} = 2 := by
        intro x
        have h3 := card_eq_blocks ι ht D x
        have h4 : 0 < Nat.card (Quotient (orbSetoid ι D)) := by omega
        exact (Nat.eq_of_mul_eq_mul_left h4 (h3.symm.trans hcount)).trans h2
      have h6 : Nat.card (Quotient (orbSetoid ι D)) ≤ 7 := by
        rw [h2] at hcount
        omega
      refine isPGroup_of_pointwise ι hι 2 _ fun b hb x => ⟨1, ?_⟩
      have triv := seven _ f.range hG1 (B.map g) hB1 _ rfl h6 (blockAct ι D) b hb
      have step : ∀ z, orbSetoid ι D z (ι b z) := fun z =>
        Setoid.symm' _ (Quotient.exact (DFunLike.congr_fun triv (Quotient.mk _ z)))
      rw [pow_one, pow_two, apply_mul']
      by_contra hxx
      have h1 : ι b x ≠ x := fun e => hxx (by rw [e, e])
      have h7 : ι b (ι b x) ≠ ι b x := fun e => h1 ((ι b).injective e)
      let three : Fin 3 → {y // orbSetoid ι D x y} :=
        ![⟨x, Setoid.refl' _ x⟩, ⟨ι b x, step x⟩,
          ⟨ι b (ι b x), Setoid.trans' _ (step x) (step _)⟩]
      have hinj : Function.Injective three := by
        intro i j e
        have e' := congrArg Subtype.val e
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact (h1 e').elim
          | exact (h1 e'.symm).elim
          | exact (hxx e').elim
          | exact (hxx e'.symm).elim
          | exact (h7 e').elim
          | exact (h7 e'.symm).elim
      have h8 := Nat.card_le_card_of_injective three hinj
      rw [Nat.card_fin, hsize x] at h8
      omega
    have : Subsingleton (Quotient (orbSetoid ι D)) := Finite.card_le_one_iff_subsingleton.mp hc
    have htr : ∀ x y, ∃ d ∈ D, ι d x = y := fun x y =>
      Quotient.exact (Subsingleton.elim (Quotient.mk (orbSetoid ι D) x) (Quotient.mk _ y))
    obtain ⟨hcard, hcent⟩ := regular_data ι hι D hab htr y0
    let ψ : f.range →* MulAut D := MulAut.conjNormal
    have comm_of : ∀ a, ψ a = 1 → a ∈ D := fun a h => hcent a fun d hd => by
      have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨d, hd⟩)
      rw [MulAut.conjNormal_apply] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    have notall : ¬ ∀ a, ψ a = 1 := by
      intro h
      have : Group.IsSolvable f.range := Group.isSolvable_of_isSolvable_injective
        (f := (MonoidHom.id f.range).codRestrict D fun a => comm_of a (h a))
        fun _ _ e => congrArg Subtype.val e
      exact hd01 (trivial_of_perfect_solvable hG1 d0)
    have hpg : IsPGroup p D := fun d => ⟨1, by rw [pow_one]; exact Subtype.ext (hpow d.1 d.2)⟩
    obtain ⟨k, hk⟩ := hpg.exists_card_eq
    have h5 : ¬ Nat.card D ≤ 5 := fun h => notall (aut_trivial_of_card_le hG1 ψ h)
    have hnp : ¬ (Nat.card D).Prime := fun h => notall (aut_trivial_of_prime hG1 ψ h rfl)
    have h14 : Nat.card D ≤ 14 := by omega
    have two_primes : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q * r ∣ Nat.card D → False := by
      intro q r hq hr hqr hdvd
      have e1 : q ∣ p := hq.dvd_of_dvd_pow (n := k) (hk ▸ (dvd_mul_right q r).trans hdvd)
      have e2 : r ∣ p := hr.dvd_of_dvd_pow (n := k) (hk ▸ (dvd_mul_left r q).trans hdvd)
      exact hqr (((Nat.prime_dvd_prime_iff_eq hq hp).mp e1).trans
        ((Nat.prime_dvd_prime_iff_eq hr hp).mp e2).symm)
    have h89 : Nat.card D = 8 ∨ Nat.card D = 9 := by
      have c6 : Nat.card D ≠ 6 := fun e => two_primes 2 3 Nat.prime_two Nat.prime_three
        (by norm_num) (by rw [e])
      have c10 : Nat.card D ≠ 10 := fun e => two_primes 2 5 Nat.prime_two (by norm_num)
        (by norm_num) (by rw [e])
      have c12 : Nat.card D ≠ 12 := fun e => two_primes 2 3 Nat.prime_two Nat.prime_three
        (by norm_num) (by rw [e]; norm_num)
      have c14 : Nat.card D ≠ 14 := fun e => two_primes 2 7 Nat.prime_two (by norm_num)
        (by norm_num) (by rw [e])
      have c7 : Nat.card D ≠ 7 := fun e => hnp (by rw [e]; norm_num)
      have c11 : Nat.card D ≠ 11 := fun e => hnp (by rw [e]; norm_num)
      have c13 : Nat.card D ≠ 13 := fun e => hnp (by rw [e]; norm_num)
      omega
    rcases h89 with h8 | h9
    · have hp2 : p = 2 := by
        have e : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := k) (by rw [← hk, h8]; norm_num)
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp e).symm
      have h7 : Nat.card {d : D // d ≠ 1} ≤ 7 := by
        have := card_neOne_lt (D := D)
        omega
      have hBD : B.map g ≤ D := fun b hb =>
        comm_of b (eq_one_of_neOne ψ b
          (seven _ f.range hG1 (B.map g) hB1 _ rfl h7 (neOneAct ψ) b hb))
      exact (hp2 ▸ hpg).of_injective (Subgroup.inclusion hBD) (Subgroup.inclusion_injective hBD)
    · refine (notall fun a => ?_).elim
      have hp3 : p = 3 := by
        have e : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := k) (by rw [← hk, h9]; norm_num)
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e).symm
      have h2 : ∀ d : D, d ≠ 1 → d⁻¹ ≠ d := fun d hd =>
        inv_ne_self hp (by omega) (Subtype.ext (hpow d.1 d.2)) hd
      have h4 : Nat.card (Quotient (pairSetoid D)) ≤ 4 := by
        have := two_mul_card_pairs_le h2
        have := card_neOne_lt (D := D)
        omega
      have hpm : ∀ a d, ψ a d = d ∨ ψ a d = d⁻¹ := fun a d =>
        pm_of_pairAct ψ a (perm_four h4 hG1 (pairAct ψ) a) d
      refine hom_trivial_of_commute hG1 ψ (fun a c => MulEquiv.ext fun d => ?_) a
      change ψ a (ψ c d) = ψ c (ψ a d)
      rcases hpm a d with e1 | e1 <;> rcases hpm c d with e2 | e2 <;>
        simp only [e1, e2, map_inv]

/-! ## Two perfect subgroups with solvable commutator -/

/-- `J` and `K` are perfect, normalize each other, and `[J, K]` is solvable. -/
structure Pair {G : Type} [Group G] (J K : Subgroup G) : Prop where
  perfJ : ⁅J, J⁆ = J
  perfK : ⁅K, K⁆ = K
  normJ : ∀ k ∈ K, ∀ j ∈ J, k * j * k⁻¹ ∈ J
  normK : ∀ j ∈ J, ∀ k ∈ K, j * k * j⁻¹ ∈ K
  solv : Group.IsSolvable (⁅J, K⁆ : Subgroup G)

namespace Pair

variable {G H : Type} [Group G] [Group H] {J K : Subgroup G}

theorem symm (h : Pair J K) : Pair K J :=
  ⟨h.perfK, h.perfJ, h.normK, h.normJ, Subgroup.commutator_comm J K ▸ h.solv⟩

theorem map (h : Pair J K) (f : G →* H) : Pair (J.map f) (K.map f) where
  perfJ := map_perfect h.perfJ f
  perfK := map_perfect h.perfK f
  normJ := by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨j, hj, rfl⟩
    exact ⟨k * j * k⁻¹, h.normJ k hk j hj, by simp⟩
  normK := by
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    exact ⟨j * k * j⁻¹, h.normK j hj k hk, by simp⟩
  solv := by
    rw [← Subgroup.map_commutator]
    have := h.solv
    exact Group.isSolvable_of_surjective (f := f.subgroupMap _) (f.subgroupMap_surjective _)

theorem normalJ (h : Pair J K) (hs : J ⊔ K = ⊤) : J.Normal := by
  refine Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (hs ▸ sup_le Subgroup.le_normalizer ?_))
  exact Subgroup.le_normalizer_iff.mpr h.normJ

/-- Reduction to a faithful action of a group generated by `J` and `K`. -/
theorem reduce [Finite G] (h : Pair J K) {α : Type} [Finite α] (f : G →* Perm α) :
    ∃ (G1 : Type) (_ : Group G1) (_ : Finite G1) (J1 K1 : Subgroup G1) (f1 : G1 →* Perm α),
      Pair J1 K1 ∧ J1 ⊔ K1 = ⊤ ∧ Function.Injective f1 ∧
        (⁅J1, K1⁆ : Subgroup G1).map f1 = (⁅J, K⁆ : Subgroup G).map f := by
  let M : Subgroup G := J ⊔ K
  let J0 := J.subgroupOf M
  let K0 := K.subgroupOf M
  have eJ : J0.map M.subtype = J := Subgroup.map_subgroupOf_eq_of_le le_sup_left
  have eK : K0.map M.subtype = K := Subgroup.map_subgroupOf_eq_of_le le_sup_right
  have h0 : Pair J0 K0 := by
    refine ⟨Subgroup.map_injective M.subtype_injective ?_,
      Subgroup.map_injective M.subtype_injective ?_,
      fun k hk j hj => h.normJ _ hk _ hj, fun j hj k hk => h.normK _ hj _ hk, ?_⟩
    · rw [Subgroup.map_commutator, eJ, h.perfJ]
    · rw [Subgroup.map_commutator, eK, h.perfK]
    · have e : (⁅J0, K0⁆ : Subgroup M).map M.subtype = ⁅J, K⁆ := by
        rw [Subgroup.map_commutator, eJ, eK]
      have := h.solv
      refine Group.isSolvable_of_isSolvable_injective
        (f := (M.subtype.comp (Subgroup.subtype ⁅J0, K0⁆)).codRestrict ⁅J, K⁆
          fun x => e ▸ Subgroup.mem_map_of_mem M.subtype x.2) fun a b hab => ?_
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : (⁅J, K⁆ : Subgroup G) => (z : G)) hab))
  have s0 : J0 ⊔ K0 = ⊤ := by
    refine Subgroup.map_injective M.subtype_injective ?_
    rw [Subgroup.map_sup, eJ, eK, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  let f0 := f.comp M.subtype
  let g := f0.rangeRestrict
  refine ⟨f0.range, inferInstance, inferInstance, J0.map g, K0.map g, f0.range.subtype,
    h0.map g, ?_, f0.range.subtype_injective, ?_⟩
  · rw [← Subgroup.map_sup, s0, Subgroup.map_top_of_surjective _ f0.rangeRestrict_surjective]
  · rw [← Subgroup.map_commutator, Subgroup.map_map,
      show f0.range.subtype.comp g = f.comp M.subtype from rfl, ← Subgroup.map_map,
      Subgroup.map_commutator J0 K0, eJ, eK]

end Pair

/-! ## The last step: an irreducible module -/

section Module

variable {G : Type} [Group G] [Finite G]

/-- Two commuting perfect groups cannot act on a small minimal normal subgroup which is its own
centralizer. -/
theorem module_false {J K D : Subgroup G} (h : Pair J K) (hs : J ⊔ K = ⊤)
    (hD : IsMinimalNormal D) (hab : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a) {p : ℕ} (hp : p.Prime)
    (hpow : ∀ a ∈ D, a ^ p = 1) (hJK : (⁅J, K⁆ : Subgroup G) ≤ D)
    (hcent : ∀ g, (∀ d ∈ D, g * d = d * g) → g ∈ D) (hJ : ¬ J ≤ D) (hK : ¬ K ≤ D)
    (hnum : ∀ e : ℕ, 2 ≤ e → 6 ≤ p ^ e → p ^ e * p ^ e ≤ Nat.card D → False) : False := by
  have := hD.1
  have hJn : J.Normal := h.normalJ hs
  let ψ : G →* MulAut D := MulAut.conjNormal
  have ψval : ∀ g (d : D), (ψ g d : G) = g * d * g⁻¹ := fun g d => MulAut.conjNormal_apply g d
  have ψone : ∀ g, ψ g = 1 → g ∈ D := fun g hg => hcent g fun d hd => by
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hg ⟨d, hd⟩)
    rw [ψval] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  have ψD : ∀ g ∈ D, ψ g = 1 := fun g hg => MulEquiv.ext fun d => Subtype.ext (by
    rw [ψval, hab g hg d d.2, mul_inv_cancel_right]
    rfl)
  have ψcomm : ∀ j ∈ J, ∀ k ∈ K, ψ j * ψ k = ψ k * ψ j := by
    intro j hj k hk
    have h1 := ψD _ (hJK (Subgroup.commutator_mem_commutator hj hk))
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have hJp := perfect_type h.perfJ
  have hKp := perfect_type h.perfK
  obtain ⟨W, ⟨hWD, hW1, hWJ⟩, hWmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {W : Subgroup G | W ≤ D ∧ W ≠ ⊥ ∧ ∀ j ∈ J, ∀ w ∈ W, j * w * j⁻¹ ∈ W}
    ⟨D, le_rfl, hD.2.1, fun j _ w hw => hD.1.conj_mem w hw j⟩
  have min : ∀ U : Subgroup G, U ≤ W → (∀ j ∈ J, ∀ u ∈ U, j * u * j⁻¹ ∈ U) → U = ⊥ ∨ U = W := by
    intro U hU hUJ
    by_cases h1 : U = ⊥
    · exact Or.inl h1
    exact Or.inr (hU.eq_of_not_lt (hWmin U ⟨hU.trans hWD, h1, hUJ⟩))
  have full : ∀ U : Subgroup G, U ≤ D → U ≠ ⊥ → (∀ j ∈ J, ∀ u ∈ U, j * u * j⁻¹ ∈ U) →
      (∀ k ∈ K, ∀ u ∈ U, k * u * k⁻¹ ∈ U) → U = D := by
    intro U hU h1 hUJ hUK
    have hUn : U.Normal := by
      refine Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (hs ▸ sup_le ?_ ?_))
      · exact Subgroup.le_normalizer_iff.mpr hUJ
      · exact Subgroup.le_normalizer_iff.mpr hUK
    exact (hD.2.2 U hUn hU).resolve_left h1
  by_cases hWfull : W = D
  · -- the action of `J` is irreducible: its centralizer is a finite division ring
    let : CommGroup D :=
      { (inferInstance : Group D) with mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
    let act : G → AddMonoid.End (Additive D) := fun g => (ψ g).toMonoidHom.toAdditive
    let R : Subring (AddMonoid.End (Additive D)) :=
      Subring.centralizer (Set.range fun j : J => act j.1)
    have hR : ∀ r : AddMonoid.End (Additive D), r ∈ R ↔
        ∀ j ∈ J, ∀ x, ψ j (r x).toMul = (r (Additive.ofMul (ψ j x.toMul))).toMul := by
      intro r
      constructor
      · intro hr j hj x
        have h1 := DFunLike.congr_fun (Subring.mem_centralizer_iff.mp hr _ ⟨⟨j, hj⟩, rfl⟩) x
        exact h1
      · intro hr
        refine Subring.mem_centralizer_iff.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact DFunLike.ext _ _ fun x => hr j.1 j.2 x
    have inj : ∀ r ∈ R, r ≠ 0 → Function.Injective r := by
      intro r hr h0
      let U : Subgroup G := (AddSubgroup.toSubgroup' r.ker).map D.subtype
      have hUW : U ≤ W := by
        rw [hWfull]
        exact Subgroup.map_subtype_le _
      have hUJ : ∀ j ∈ J, ∀ u ∈ U, j * u * j⁻¹ ∈ U := by
        rintro j hj _ ⟨d, hd, rfl⟩
        refine ⟨ψ j d, ?_, ψval j d⟩
        change r (Additive.ofMul (ψ j d)) = 0
        have h1 := (hR r).mp hr j hj (Additive.ofMul d)
        have h2 : r (Additive.ofMul d) = 0 := hd
        rw [h2] at h1
        exact (h1.symm.trans (map_one (ψ j)) : _)
      rcases min U hUW hUJ with h1 | h1
      · refine (injective_iff_map_eq_zero r).mpr fun x hx => ?_
        have h2 : (x.toMul : G) ∈ U := ⟨x.toMul, hx, rfl⟩
        rw [h1, Subgroup.mem_bot] at h2
        exact Subtype.ext h2
      · refine (h0 (DFunLike.ext _ _ fun x => ?_)).elim
        have h2 : (x.toMul : G) ∈ U := by
          rw [h1, hWfull]
          exact x.toMul.2
        obtain ⟨d, hd, e⟩ := h2
        have e' : d = x.toMul := Subtype.ext e
        change r x = 0
        rw [show x = Additive.ofMul d from (congrArg Additive.ofMul e').symm]
        exact hd
    have : Nontrivial R := by
      refine ⟨0, 1, fun e => ?_⟩
      obtain ⟨d, hd, hd1⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
      have h1 := DFunLike.congr_fun (congrArg Subtype.val e) (Additive.ofMul (⟨d, hd⟩ : D))
      exact hd1 (congrArg (fun z : Additive D => (z.toMul : G)) h1).symm
    have : NoZeroDivisors R := ⟨fun {a b} e => by
      by_cases ha : a = 0
      · exact Or.inl ha
      refine Or.inr (Subtype.ext (DFunLike.ext _ _ fun x => ?_))
      refine inj a.1 a.2 (fun e' => ha (Subtype.ext e')) ?_
      have h1 := DFunLike.congr_fun (congrArg Subtype.val e) x
      exact h1.trans (map_zero a.1).symm⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    have : Finite (AddMonoid.End (Additive D)) :=
      Finite.of_injective (fun r : AddMonoid.End (Additive D) => (r : Additive D → Additive D))
        DFunLike.coe_injective
    have field := Finite.isDomain_to_isField R
    have inR : ∀ k ∈ K, act k ∈ R := fun k hk => (hR _).mpr fun j hj x =>
      DFunLike.congr_fun (ψcomm j hj k hk) x.toMul
    have triv : ∀ k : K, ψ k.1 = 1 := by
      refine fun k => hom_trivial_of_commute hKp (ψ.comp K.subtype) (fun a b => ?_) k
      refine MulEquiv.ext fun d => ?_
      have h1 := congrArg Subtype.val
        (field.mul_comm ⟨act a.1, inR a.1 a.2⟩ ⟨act b.1, inR b.1 b.2⟩)
      exact congrArg Additive.toMul (DFunLike.congr_fun h1 (Additive.ofMul d))
    exact hK fun k hk => ψone k (triv ⟨k, hk⟩)
  · -- two different conjugates of `W`
    let conjW : G → Subgroup G := fun k => W.map (MulAut.conj k).toMonoidHom
    have conjD : ∀ k, conjW k ≤ D := by
      rintro k _ ⟨w, hw, rfl⟩
      exact hD.1.conj_mem w (hWD hw) k
    have conjJ : ∀ k : G, ∀ j ∈ J, ∀ u ∈ conjW k, j * u * j⁻¹ ∈ conjW k := by
      rintro k j hj _ ⟨w, hw, rfl⟩
      have hj' : k⁻¹ * j * k ∈ J := by simpa using hJn.conj_mem j hj k⁻¹
      refine ⟨_, hWJ _ hj' w hw, ?_⟩
      change k * (k⁻¹ * j * k * w * (k⁻¹ * j * k)⁻¹) * k⁻¹ = j * (k * w * k⁻¹) * j⁻¹
      group
    obtain ⟨k, hk, hkW⟩ : ∃ k ∈ K, conjW k ≠ W := by
      by_contra hc
      push Not at hc
      refine hWfull (full W hWD hW1 hWJ fun k hk u hu => ?_)
      have h1 : k * u * k⁻¹ ∈ conjW k := ⟨u, hu, rfl⟩
      rwa [hc k hk] at h1
    have hcard : Nat.card (conjW k) = Nat.card W :=
      (Nat.card_congr ((MulAut.conj k).subgroupMap W).toEquiv).symm
    have hdisj : W ⊓ conjW k = ⊥ := by
      refine (min _ inf_le_left fun j hj u hu =>
        ⟨hWJ j hj u hu.1, conjJ k j hj u hu.2⟩).resolve_right fun e => hkW ?_
      have hle : W ≤ conjW k := inf_eq_left.mp e
      exact (SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle
        (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard.le)
        (Set.toFinite _))).symm
    have hsq : Nat.card W * Nat.card W ≤ Nat.card D := by
      let m : W × conjW k → D := fun q => ⟨q.1.1 * q.2.1, D.mul_mem (hWD q.1.2) (conjD k q.2.2)⟩
      have hm : Function.Injective m := by
        intro a b e
        have e1 : (a.1.1 : G) * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val e
        have e2 : (b.1.1 : G)⁻¹ * a.1.1 = b.2.1 * (a.2.1)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, e1, inv_mul_cancel_left]
        have h1 : (b.1.1 : G)⁻¹ * a.1.1 ∈ W ⊓ conjW k :=
          ⟨W.mul_mem (W.inv_mem b.1.2) a.1.2,
            e2 ▸ (conjW k).mul_mem b.2.2 ((conjW k).inv_mem a.2.2)⟩
        rw [hdisj, Subgroup.mem_bot] at h1
        have h2 : (a.1.1 : G) = b.1.1 := (inv_mul_eq_one.mp h1).symm
        rw [h2] at e1
        exact Prod.ext (Subtype.ext h2) (Subtype.ext (mul_left_cancel e1))
      have := Nat.card_le_card_of_injective m hm
      rwa [Nat.card_prod, hcard] at this
    have moves : ¬ ∀ j ∈ J, ∀ w ∈ W, j * w * j⁻¹ = w := by
      intro hfix
      let U : Subgroup G := ⨆ k : K, conjW k.1
      have hUD : U ≤ D := iSup_le fun k => conjD k.1
      have hU1 : U ≠ ⊥ := fun e => hW1 (eq_bot_iff.mpr (e ▸ le_iSup_of_le (1 : K) (by
        intro w hw
        exact ⟨w, hw, by simp⟩)))
      have hUJ : ∀ j ∈ J, ∀ u ∈ U, j * u * j⁻¹ ∈ U := by
        intro j hj
        have hle : U ≤ U.comap (MulAut.conj j).toMonoidHom :=
          iSup_le fun k u hu => le_iSup (fun k : K => conjW k.1) k (conjJ k.1 j hj u hu)
        exact fun u hu => hle hu
      have hUK : ∀ k ∈ K, ∀ u ∈ U, k * u * k⁻¹ ∈ U := by
        intro k' hk'
        have hle : U ≤ U.comap (MulAut.conj k').toMonoidHom := by
          refine iSup_le fun k u hu => ?_
          obtain ⟨w, hw, rfl⟩ := hu
          refine le_iSup (fun k : K => conjW k.1) (⟨k', hk'⟩ * k) ⟨w, hw, ?_⟩
          change (k' * k.1) * w * (k' * k.1)⁻¹ = k' * (k.1 * w * k.1⁻¹) * k'⁻¹
          group
        exact fun u hu => hle hu
      have hUfull := full U hUD hU1 hUJ hUK
      refine hJ fun j hj => hcent j fun d hd => ?_
      have hle : U ≤ Subgroup.centralizer {j} := by
        refine iSup_le fun k u hu => ?_
        obtain ⟨w, hw, rfl⟩ := hu
        refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
        have hj' : k.1⁻¹ * j * k.1 ∈ J := by simpa using hJn.conj_mem j hj k.1⁻¹
        have h1 := mul_inv_eq_iff_eq_mul.mp (hfix _ hj' w hw)
        change k.1 * w * k.1⁻¹ * j = j * (k.1 * w * k.1⁻¹)
        have h2 := congrArg (fun z => k.1 * z * k.1⁻¹) h1
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h2 ⊢
        exact h2.symm
      rw [← hUfull] at hd
      exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hd)).symm
    -- the action of `J` on `W`
    let χ : J →* MulAut W :=
      { toFun := fun j =>
          { toFun := fun w => ⟨j.1 * w.1 * j.1⁻¹, hWJ j.1 j.2 w.1 w.2⟩
            invFun := fun w => ⟨j.1⁻¹ * w.1 * j.1⁻¹⁻¹, hWJ _ (J.inv_mem j.2) w.1 w.2⟩
            left_inv := fun w => Subtype.ext (by
              change j.1⁻¹ * (j.1 * w.1 * j.1⁻¹) * j.1⁻¹⁻¹ = w.1
              group)
            right_inv := fun w => Subtype.ext (by
              change j.1 * (j.1⁻¹ * w.1 * j.1⁻¹⁻¹) * j.1⁻¹ = w.1
              group)
            map_mul' := fun a b => Subtype.ext (by
              change j.1 * (a.1 * b.1) * j.1⁻¹ =
                (j.1 * a.1 * j.1⁻¹) * (j.1 * b.1 * j.1⁻¹)
              group) }
        map_one' := MulEquiv.ext fun w => Subtype.ext (by
          change (1 : G) * w.1 * (1 : G)⁻¹ = w.1
          group)
        map_mul' := fun a b => MulEquiv.ext fun w => Subtype.ext (by
          change (a.1 * b.1) * w.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * w.1 * b.1⁻¹) * a.1⁻¹
          group) }
    have χne : ¬ ∀ j, χ j = 1 := fun h1 => moves fun j hj w hw =>
      congrArg Subtype.val (DFunLike.congr_fun (h1 ⟨j, hj⟩) ⟨w, hw⟩)
    have h6 : 6 ≤ Nat.card W := by
      by_contra hc
      exact χne (aut_trivial_of_card_le hJp χ (by omega))
    have hpg : IsPGroup p W := fun w => ⟨1, by
      rw [pow_one]; exact Subtype.ext (hpow w.1 (hWD w.2))⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e, he⟩ := hpg.exists_card_eq
    have he2 : 2 ≤ e := by
      by_contra hc
      have h01 : e = 0 ∨ e = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [pow_zero] at he
        omega
      · rw [pow_one] at he
        exact χne (aut_trivial_of_prime hJp χ hp he)
    exact hnum e he2 (he ▸ h6) (he ▸ hsq)

end Module

/-! ## The two bounds -/

/-- The set-up of the last two cases: `J` is transitive, or its orbits are small. -/
theorem blocks_of_intransitive {G : Type} [Group G] [Finite G] {J K : Subgroup G} (h : Pair J K)
    (hs : J ⊔ K = ⊤) {α : Type} [Finite α] (f : G →* Perm α) (ht : Trans f)
    (hJ : ¬ ∀ x y, ∃ j ∈ J, f j x = y) (x : α) :
    have := h.normalJ hs
    5 * Nat.card {y // orbSetoid f J x y} ≤ Nat.card α := by
  intro this
  have h5 : 5 ≤ Nat.card (Quotient (orbSetoid f J)) := by
    by_contra h4
    refine hJ fun a b => ?_
    have hJK : ∀ g : G, ∀ z, ∃ k ∈ K, orbSetoid f J (f k z) (f g z) := by
      intro g z
      have hg : g ∈ J ⊔ K := hs ▸ Subgroup.mem_top g
      obtain ⟨j, hj, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      exact ⟨k, hk, j, hj, (apply_mul' f j k z).symm⟩
    have triv : ∀ k : K, blockAct f J k.1 = 1 := fun k =>
      perm_four (by omega) (perfect_type h.perfK) ((blockAct f J).comp K.subtype) k
    obtain ⟨g, hg⟩ := ht a b
    obtain ⟨k, hk, hr⟩ := hJK g a
    have h1 : Quotient.mk (orbSetoid f J) (f k a) = Quotient.mk _ a :=
      DFunLike.congr_fun (triv ⟨k, hk⟩) (Quotient.mk _ a)
    have h2 : orbSetoid f J a (f g a) :=
      Setoid.trans' _ (Setoid.symm' _ (Quotient.exact h1)) hr
    exact hg ▸ h2
  have hc := card_eq_blocks f ht J x
  rw [hc]
  exact Nat.mul_le_mul_right _ h5

/-- On at most `39` points the commutator acts trivially. -/
theorem bound39 (n : ℕ) : n ≤ 39 → ∀ (G : Type) [Group G] [Finite G] (J K : Subgroup G),
    Pair J K → ∀ (α : Type) [Finite α], Nat.card α = n → ∀ f : G →* Perm α,
    (⁅J, K⁆ : Subgroup G).map f = ⊥ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn G0 _ _ J0 K0 h0 α _ hα f0
    obtain ⟨G, _, _, J, K, f, h, hs, hf, e⟩ := h0.reduce f0
    rw [← e]
    suffices hbot : (⁅J, K⁆ : Subgroup G) = ⊥ by rw [hbot, Subgroup.map_bot]
    by_contra hN
    have hJn : J.Normal := h.normalJ hs
    have hKn : K.Normal := h.symm.normalJ (sup_comm J K ▸ hs)
    have trivial_of : (∀ x ∈ (⁅J, K⁆ : Subgroup G), ∀ z, f x z = z) → False := fun hx =>
      hN ((Subgroup.eq_bot_iff_forall _).mpr fun x hxm => hf (Equiv.ext fun z => by
        rw [map_one]
        exact hx x hxm z))
    have ht : Trans f := by
      by_contra ht
      refine trivial_of fun x hx z => ?_
      have hlt := hα ▸ orbit_lt f ht z
      have h1 := ih _ hlt (by omega) G J K h _ rfl (orbitAct f z)
      have h2 : orbitAct f z x ∈ (⊥ : Subgroup _) := h1 ▸ Subgroup.mem_map_of_mem _ hx
      exact congrArg Subtype.val
        (DFunLike.congr_fun (Subgroup.mem_bot.mp h2) ⟨z, mem_orbit_self f z⟩)
    have trans_of : ∀ (A B : Subgroup G) [A.Normal], Pair A B → A ⊔ B = ⊤ →
        (⁅A, B⁆ : Subgroup G) = ⁅J, K⁆ → ∀ x y, ∃ a ∈ A, f a x = y := by
      intro A B _ hAB hsAB eAB
      by_contra hA
      refine trivial_of fun x hx z => ?_
      have hsize := blocks_of_intransitive hAB hsAB f ht hA z
      rw [← eAB] at hx
      have hxA : x ∈ A := Subgroup.commutator_le_left A B hx
      have : ((⁅A, B⁆ : Subgroup G).subgroupOf A).Normal := by
        rw [eAB]
        infer_instance
      have hsol : Group.IsSolvable ((⁅A, B⁆ : Subgroup G).subgroupOf A) := by
        have := hAB.solv
        exact Group.isSolvable_of_isSolvable_injective
          (f := (A.subtype.comp ((⁅A, B⁆ : Subgroup G).subgroupOf A).subtype).codRestrict
            ⁅A, B⁆ fun y => y.2) fun a b e => Subtype.ext (Subtype.ext
              (congrArg (fun w : (⁅A, B⁆ : Subgroup G) => (w : G)) e))
      let r : A →* Perm {y // orbSetoid f A z y} :=
        subAct (f.comp A.subtype) _ fun a y hy => Setoid.trans' _ hy ⟨a.1, a.2, rfl⟩
      have h1 := seven _ A (perfect_type hAB.perfJ) _ hsol _ rfl (by omega) r ⟨x, hxA⟩ hx
      exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨z, Setoid.refl' _ z⟩)
    have tJ := trans_of J K h hs rfl
    have tK := trans_of K J h.symm (sup_comm J K ▸ hs) (Subgroup.commutator_comm K J)
    obtain ⟨D, hD, hDN⟩ := exists_minimalNormal_le (⁅J, K⁆ : Subgroup G) inferInstance hN
    have := hD.1
    have hDs : Group.IsSolvable D := by
      have := h.solv
      exact Group.isSolvable_of_isSolvable_injective
        (f := Subgroup.inclusion hDN) (Subgroup.inclusion_injective hDN)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    obtain ⟨d0, hd0, hd01⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
    obtain ⟨y0, hy0⟩ : ∃ y, f d0 y ≠ y := by
      by_contra hc
      push Not at hc
      exact hd01 (hf (Equiv.ext fun y => by rw [map_one]; exact hc y))
    have : Nonempty α := ⟨y0⟩
    have hblock : 2 ≤ Nat.card {y // orbSetoid f D y0 y} := by
      have : Nontrivial {y // orbSetoid f D y0 y} :=
        ⟨⟨y0, Setoid.refl' _ y0⟩, ⟨f d0 y0, d0, hd0, rfl⟩,
          fun e => hy0 (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    have hn2 : 2 ≤ n := by
      have : Nontrivial α := ⟨y0, f d0 y0, hy0.symm⟩
      exact hα ▸ Finite.one_lt_card
    have htr : ∀ x y, ∃ d ∈ D, f d x = y := by
      have hcount := card_eq_blocks f ht D y0
      rcases le_or_gt (Nat.card (Quotient (orbSetoid f D))) 1 with hc | hc
      · have : Subsingleton (Quotient (orbSetoid f D)) :=
          Finite.card_le_one_iff_subsingleton.mp hc
        exact fun x y =>
          Quotient.exact (Subsingleton.elim (Quotient.mk (orbSetoid f D) x) (Quotient.mk _ y))
      exfalso
      let q := blockAct f D
      have hlt : Nat.card (Quotient (orbSetoid f D)) < n ∧
          Nat.card (Quotient (orbSetoid f D)) ≤ 32 := by
        have h1 := Nat.mul_le_mul_left (Nat.card (Quotient (orbSetoid f D))) hblock
        omega
      have h1 := ih _ hlt.1 (by omega) G J K h _ rfl q
      have hcomm : ∀ a ∈ J.map q, ∀ b ∈ K.map q, a * b = b * a := by
        intro a ha b hb
        have h2 : ⁅a, b⁆ ∈ (⊥ : Subgroup _) := by
          rw [← h1, Subgroup.map_commutator]
          exact Subgroup.commutator_mem_commutator ha hb
        exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h2)
      have onto : ∀ A : Subgroup G, (∀ x y, ∃ a ∈ A, f a x = y) →
          ∀ x y, ∃ a ∈ A.map q, a x = y := by
        intro A hA x y
        obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        obtain ⟨y, rfl⟩ := Quotient.exists_rep y
        obtain ⟨a, ha, e⟩ := hA x y
        exact ⟨q a, Subgroup.mem_map_of_mem q ha, congrArg (Quotient.mk _) e⟩
      have : Nonempty (Quotient (orbSetoid f D)) := ⟨Quotient.mk _ y0⟩
      have hreg := card_eq_of_commuting (J.map q) (K.map q) hcomm (onto J tJ) (onto K tK)
      have htriv := trivial_of_card_le (perfect_type (h.map q).perfJ) (hreg ▸ hlt.2)
      have : Nontrivial (Quotient (orbSetoid f D)) := Finite.one_lt_card_iff_nontrivial.mp hc
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (Quotient (orbSetoid f D))
      obtain ⟨a, ha, e⟩ := onto J tJ x y
      have h2 : a = 1 := congrArg Subtype.val (htriv ⟨a, ha⟩)
      exact hxy (by rw [← e, h2, Perm.one_apply])
    obtain ⟨hcard, hcent⟩ := regular_data f hf D hab htr y0
    let ψ : G →* MulAut D := MulAut.conjNormal
    have hND : (⁅J, K⁆ : Subgroup G) ≤ D := by
      intro x hx
      have hlt : Nat.card {d : D // d ≠ 1} < n := by
        have := card_neOne_lt (D := D)
        omega
      have h1 := ih _ hlt (by omega) G J K h _ rfl (neOneAct ψ)
      have h2 : neOneAct ψ x ∈ (⊥ : Subgroup _) := h1 ▸ Subgroup.mem_map_of_mem _ hx
      have h3 := eq_one_of_neOne ψ x (Subgroup.mem_bot.mp h2)
      refine hcent x fun d hd => ?_
      have h4 := congrArg Subtype.val (DFunLike.congr_fun h3 ⟨d, hd⟩)
      rw [MulAut.conjNormal_apply] at h4
      exact mul_inv_eq_iff_eq_mul.mp h4
    have notin : ∀ A : Subgroup G, ⁅A, A⁆ = A → (∀ x y, ∃ a ∈ A, f a x = y) → ¬ A ≤ D := by
      intro A hA tA hle
      have h1 : A = ⊥ := by
        refine eq_bot_iff.mpr (hA ▸ Subgroup.commutator_le.mpr fun a ha b hb => ?_)
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact hab a (hle ha) b (hle hb)
      obtain ⟨a, ha, e⟩ := tA y0 (f d0 y0)
      rw [h1, Subgroup.mem_bot] at ha
      rw [ha, map_one, Perm.one_apply] at e
      exact hy0 e.symm
    refine module_false h hs hD hab hp hpow hND hcent (notin J h.perfJ tJ) (notin K h.perfK tK)
      fun e he h6 hsq => ?_
    have h39 : p ^ e * p ^ e ≤ 39 := by omega
    have h66 : p ^ e = 6 := by
      have : p ^ e < 7 := by
        by_contra h7
        have := Nat.mul_le_mul (Nat.le_of_not_lt h7) (Nat.le_of_not_lt h7)
        omega
      omega
    have e2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := e) (by rw [h66]; norm_num)
    have e3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := e) (by rw [h66]; norm_num)
    have f2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp e2
    have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e3
    omega

/-- On at most `74` points the commutator acts as a `2`-group. -/
theorem bound74 (n : ℕ) : n ≤ 74 → ∀ (G : Type) [Group G] [Finite G] (J K : Subgroup G),
    Pair J K → ∀ (α : Type) [Finite α], Nat.card α = n → ∀ f : G →* Perm α,
    IsPGroup 2 ((⁅J, K⁆ : Subgroup G).map f) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn G0 _ _ J0 K0 h0 α _ hα f0
    obtain ⟨G, _, _, J, K, f, h, hs, hf, e⟩ := h0.reduce f0
    rw [← e]
    suffices h2 : IsPGroup 2 (⁅J, K⁆ : Subgroup G) from h2.map f
    by_cases hN : (⁅J, K⁆ : Subgroup G) = ⊥
    · rw [hN]
      exact IsPGroup.of_bot
    have hJn : J.Normal := h.normalJ hs
    have hKn : K.Normal := h.symm.normalJ (sup_comm J K ▸ hs)
    -- a smaller action gives a `2`-power of each element which acts trivially
    have smaller : ∀ (β : Type) [Finite β], Nat.card β < n → ∀ r : G →* Perm β,
        ∀ x ∈ (⁅J, K⁆ : Subgroup G), ∃ k : ℕ, r (x ^ 2 ^ k) = 1 := by
      intro β _ hlt r x hx
      have h1 := ih _ hlt (by omega) G J K h β rfl r
      obtain ⟨k, hk⟩ := h1 ⟨r x, Subgroup.mem_map_of_mem r hx⟩
      exact ⟨k, by rw [map_pow]; exact congrArg Subtype.val hk⟩
    by_cases ht : Trans f
    swap
    · refine isPGroup_of_pointwise f hf 2 _ fun x hx z => ?_
      obtain ⟨k, hk⟩ := smaller _ (hα ▸ orbit_lt f ht z) (orbitAct f z) x hx
      refine ⟨k, ?_⟩
      exact congrArg Subtype.val (DFunLike.congr_fun hk ⟨z, mem_orbit_self f z⟩)
    have trans_of : ∀ (A B : Subgroup G) [A.Normal], Pair A B → A ⊔ B = ⊤ →
        (⁅A, B⁆ : Subgroup G) = ⁅J, K⁆ → (∀ x y, ∃ a ∈ A, f a x = y) ∨
          IsPGroup 2 (⁅J, K⁆ : Subgroup G) := by
      intro A B _ hAB hsAB eAB
      by_cases hA : ∀ x y, ∃ a ∈ A, f a x = y
      · exact Or.inl hA
      refine Or.inr (isPGroup_of_pointwise f hf 2 _ fun x hx z => ?_)
      have hsize := blocks_of_intransitive hAB hsAB f ht hA z
      rw [← eAB] at hx
      have hxA : x ∈ A := Subgroup.commutator_le_left A B hx
      have : ((⁅A, B⁆ : Subgroup G).subgroupOf A).Normal := by
        rw [eAB]
        infer_instance
      have hsol : Group.IsSolvable ((⁅A, B⁆ : Subgroup G).subgroupOf A) := by
        have := hAB.solv
        exact Group.isSolvable_of_isSolvable_injective
          (f := (A.subtype.comp ((⁅A, B⁆ : Subgroup G).subgroupOf A).subtype).codRestrict
            ⁅A, B⁆ fun y => y.2) fun a b e => Subtype.ext (Subtype.ext
              (congrArg (fun w : (⁅A, B⁆ : Subgroup G) => (w : G)) e))
      let r : A →* Perm {y // orbSetoid f A z y} :=
        subAct (f.comp A.subtype) _ fun a y hy => Setoid.trans' _ hy ⟨a.1, a.2, rfl⟩
      have h1 := fourteen _ A (perfect_type hAB.perfJ) _ hsol _ rfl (by omega) r
      obtain ⟨k, hk⟩ := h1 ⟨r ⟨x, hxA⟩, Subgroup.mem_map_of_mem r hx⟩
      have hk' : r (⟨x, hxA⟩ ^ 2 ^ k) = 1 := by
        rw [map_pow]
        exact congrArg Subtype.val hk
      refine ⟨k, ?_⟩
      exact congrArg Subtype.val (DFunLike.congr_fun hk' ⟨z, Setoid.refl' _ z⟩)
    rcases trans_of J K h hs rfl with tJ | done
    swap
    · exact done
    rcases trans_of K J h.symm (sup_comm J K ▸ hs) (Subgroup.commutator_comm K J) with tK | done
    swap
    · exact done
    obtain ⟨D, hD, hDN⟩ := exists_minimalNormal_le (⁅J, K⁆ : Subgroup G) inferInstance hN
    have := hD.1
    have hDs : Group.IsSolvable D := by
      have := h.solv
      exact Group.isSolvable_of_isSolvable_injective
        (f := Subgroup.inclusion hDN) (Subgroup.inclusion_injective hDN)
    obtain ⟨hab, p, hp, hpow⟩ := minimal_solvable hD hDs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d0, hd0, hd01⟩ := (D.bot_or_exists_ne_one).resolve_left hD.2.1
    obtain ⟨y0, hy0⟩ : ∃ y, f d0 y ≠ y := by
      by_contra hc
      push Not at hc
      exact hd01 (hf (Equiv.ext fun y => by rw [map_one]; exact hc y))
    have : Nonempty α := ⟨y0⟩
    have hblock : 2 ≤ Nat.card {y // orbSetoid f D y0 y} := by
      have : Nontrivial {y // orbSetoid f D y0 y} :=
        ⟨⟨y0, Setoid.refl' _ y0⟩, ⟨f d0 y0, d0, hd0, rfl⟩,
          fun e => hy0 (congrArg Subtype.val e).symm⟩
      exact Finite.one_lt_card
    have htr : ∀ x y, ∃ d ∈ D, f d x = y := by
      have hcount := card_eq_blocks f ht D y0
      rcases le_or_gt (Nat.card (Quotient (orbSetoid f D))) 1 with hc | hc
      · have : Subsingleton (Quotient (orbSetoid f D)) :=
          Finite.card_le_one_iff_subsingleton.mp hc
        exact fun x y =>
          Quotient.exact (Subsingleton.elim (Quotient.mk (orbSetoid f D) x) (Quotient.mk _ y))
      exfalso
      let q := blockAct f D
      have h37 : Nat.card (Quotient (orbSetoid f D)) ≤ 37 := by
        have h1 := Nat.mul_le_mul_left (Nat.card (Quotient (orbSetoid f D))) hblock
        omega
      have h1 := bound39 _ (h37.trans (by norm_num)) G J K h _ rfl q
      have hcomm : ∀ a ∈ J.map q, ∀ b ∈ K.map q, a * b = b * a := by
        intro a ha b hb
        have h2 : ⁅a, b⁆ ∈ (⊥ : Subgroup _) := by
          rw [← h1, Subgroup.map_commutator]
          exact Subgroup.commutator_mem_commutator ha hb
        exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h2)
      have onto : ∀ A : Subgroup G, (∀ x y, ∃ a ∈ A, f a x = y) →
          ∀ x y, ∃ a ∈ A.map q, a x = y := by
        intro A hA x y
        obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        obtain ⟨y, rfl⟩ := Quotient.exists_rep y
        obtain ⟨a, ha, e⟩ := hA x y
        exact ⟨q a, Subgroup.mem_map_of_mem q ha, congrArg (Quotient.mk _) e⟩
      have : Nonempty (Quotient (orbSetoid f D)) := ⟨Quotient.mk _ y0⟩
      have hreg := card_eq_of_commuting (J.map q) (K.map q) hcomm (onto J tJ) (onto K tK)
      have htriv := trivial_of_card_le37 (perfect_type (h.map q).perfJ) (hreg ▸ h37)
      have : Nontrivial (Quotient (orbSetoid f D)) := Finite.one_lt_card_iff_nontrivial.mp hc
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (Quotient (orbSetoid f D))
      obtain ⟨a, ha, e⟩ := onto J tJ x y
      have h2 : a = 1 := congrArg Subtype.val (htriv ⟨a, ha⟩)
      exact hxy (by rw [← e, h2, Perm.one_apply])
    obtain ⟨hcard, hcent⟩ := regular_data f hf D hab htr y0
    let ψ : G →* MulAut D := MulAut.conjNormal
    have comm_of : ∀ a, ψ a = 1 → a ∈ D := fun a h1 => hcent a fun d hd => by
      have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨d, hd⟩)
      rw [MulAut.conjNormal_apply] at h2
      exact mul_inv_eq_iff_eq_mul.mp h2
    have hne1 : Nat.card {d : D // d ≠ 1} < n := by
      have := card_neOne_lt (D := D)
      omega
    by_cases hp2 : p = 2
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := smaller _ hne1 (neOneAct ψ) x hx
      have h1 := comm_of _ (eq_one_of_neOne ψ _ hk)
      refine ⟨k + 1, Subtype.ext ?_⟩
      change x ^ 2 ^ (k + 1) = 1
      have h3 := hpow _ h1
      rw [hp2] at h3
      rw [pow_succ, pow_mul]
      exact h3
    exfalso
    have h2 : ∀ d : D, d ≠ 1 → d⁻¹ ≠ d := fun d hd =>
      inv_ne_self hp hp2 (Subtype.ext (hpow d.1 d.2)) hd
    have h36 : Nat.card (Quotient (pairSetoid D)) ≤ 36 := by
      have := two_mul_card_pairs_le h2
      omega
    have hpairs := bound39 _ (h36.trans (by norm_num)) G J K h _ rfl (pairAct ψ)
    -- elements of the commutator act on `D` as `1` or as inversion, hence centrally
    have central : ∀ x ∈ (⁅J, K⁆ : Subgroup G), ∀ β : MulAut D, ψ x * β = β * ψ x := by
      intro x hx β
      have h1 : pairAct ψ x ∈ (⊥ : Subgroup _) := hpairs ▸ Subgroup.mem_map_of_mem _ hx
      have hpm := pm_of_pairAct ψ x (Subgroup.mem_bot.mp h1)
      have uniform : (∀ d, ψ x d = d) ∨ ∀ d, ψ x d = d⁻¹ := by
        by_contra hc
        push Not at hc
        obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
        have ha' : ψ x a = a⁻¹ := (hpm a).resolve_left ha
        have hb' : ψ x b = b := (hpm b).resolve_right hb
        have hab' : ∀ u v : D, u * v = v * u := fun u v =>
          Subtype.ext (hab u.1 u.2 v.1 v.2)
        have ha1 : a ≠ 1 := fun e1 => ha (by rw [e1, map_one])
        have hb1 : b ≠ 1 := fun e1 => hb (by rw [e1, map_one, inv_one])
        rcases hpm (a * b) with h3 | h3
        · rw [map_mul, ha', hb'] at h3
          exact h2 a ha1 (mul_right_cancel h3)
        · rw [map_mul, ha', hb', mul_inv_rev, hab' b⁻¹ a⁻¹] at h3
          exact h2 b hb1 (mul_left_cancel h3).symm
      refine MulEquiv.ext fun d => ?_
      change ψ x (β d) = β (ψ x d)
      rcases uniform with u | u
      · rw [u, u]
      · rw [u, u, map_inv]
    have hND : (⁅J, K⁆ : Subgroup G) ≤ D := by
      have c1 : ⁅⁅J.map ψ, K.map ψ⁆, J.map ψ⁆ = ⊥ := by
        refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b _ => ?_)
        rw [← Subgroup.map_commutator] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact central x hx b
      have c2 : ⁅⁅K.map ψ, J.map ψ⁆, J.map ψ⁆ = ⊥ := by
        rw [Subgroup.commutator_comm (K.map ψ)]
        exact c1
      have c3 := Subgroup.commutator_commutator_eq_bot_of_rotate c1 c2
      rw [(h.map ψ).perfJ, ← Subgroup.map_commutator] at c3
      intro x hx
      have h1 : ψ x ∈ (⊥ : Subgroup (MulAut D)) := c3 ▸ Subgroup.mem_map_of_mem ψ hx
      exact comm_of x (Subgroup.mem_bot.mp h1)
    have notin : ∀ A : Subgroup G, ⁅A, A⁆ = A → (∀ x y, ∃ a ∈ A, f a x = y) → ¬ A ≤ D := by
      intro A hA tA hle
      have h1 : A = ⊥ := by
        refine eq_bot_iff.mpr (hA ▸ Subgroup.commutator_le.mpr fun a ha b hb => ?_)
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact hab a (hle ha) b (hle hb)
      obtain ⟨a, ha, e⟩ := tA y0 (f d0 y0)
      rw [h1, Subgroup.mem_bot] at ha
      rw [ha, map_one, Perm.one_apply] at e
      exact hy0 e.symm
    refine module_false h hs hD hab hp hpow hND hcent (notin J h.perfJ tJ) (notin K h.perfK tK)
      fun e he _ hsq => ?_
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have h9 : 9 ≤ p ^ e :=
      (show 9 = 3 ^ 2 from rfl) ▸ (Nat.pow_le_pow_left hp3 2).trans
        (Nat.pow_le_pow_right (by omega) he)
    have := Nat.mul_le_mul h9 h9
    omega

end PermBoundAux

/-! ## The statements for the perfect lifts -/

section Final

open PermBoundAux FactorAux

variable (L : Type) [Group L] [Finite L]

theorem pair_lifts (i j : Factors L) (hij : i ≠ j) : Pair (lift i) (lift j) where
  perfJ := lift_perfect i
  perfK := lift_perfect j
  normJ := fun _ hk _ ha => conj_mem_lift (act_of_mem_lift hk i) ha
  normK := fun _ ha _ hk => conj_mem_lift (act_of_mem_lift ha j) hk
  solv := by
    have hle : (⁅lift i, lift j⁆ : Subgroup L) ≤ solvRadical L :=
      Subgroup.commutator_le.mpr fun a ha b hb => comm_mem_radical hij ha hb
    have := (text_solvRadical_proved L).1
    exact Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem le_core (p : ℕ) {H : Type} [Group H] (A : Subgroup H) (hn : A.Normal)
    (hp : IsPGroup p A) : A ≤ pCore p H :=
  le_iSup (fun i : {A : Subgroup H // A.Normal ∧ IsPGroup p A} => i.1) ⟨A, hn, hp⟩

theorem lem_5_4_2_bound39_proved (n : ℕ) (hn : n ≤ 39) (L : Subgroup (Equiv.Perm (Fin n))) :
    FactorCommutativity L ⊥ := by
  intro E hE E' hE' hne
  have hp := pair_lifts L ⟨E, hE⟩ ⟨E', hE'⟩ fun e => hne (congrArg Subtype.val e)
  have h := bound39 n hn L _ _ hp (Fin n) (Nat.card_fin n) L.subtype
  exact ((Subgroup.map_eq_bot_iff_of_injective _ L.subtype_injective).mp h).le

theorem lem_5_4_2_bound74_proved (n : ℕ) (hn : n ≤ 74) (L : Subgroup (Equiv.Perm (Fin n))) :
    FactorCommutativity L (pCore 2 L) := by
  intro E hE E' hE' hne
  let i : Factors L := ⟨E, hE⟩
  let j : Factors L := ⟨E', hE'⟩
  have hp := pair_lifts L i j fun e => hne (congrArg Subtype.val e)
  have h := bound74 n hn L _ _ hp (Fin n) (Nat.card_fin n) L.subtype
  change (⁅lift i, lift j⁆ : Subgroup L) ≤ pCore 2 L
  have h2 : IsPGroup 2 (⁅lift i, lift j⁆ : Subgroup L) :=
    h.of_injective (L.subtype.subgroupMap _) fun a b e => by
      have e' := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext e')
  let T := socleLift L
  have hT : (⁅lift i, lift j⁆ : Subgroup L) ≤ T := Subgroup.commutator_le.mpr fun a ha b hb => by
    have h1 : a ∈ T := lift_le_socleLift i ha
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
  have hcore : (⁅lift i, lift j⁆ : Subgroup L).subgroupOf T ≤ pCore 2 T :=
    le_core 2 _ hn' (h2.comap_of_injective T.subtype T.subtype_injective)
  have hnormal : ((pCore 2 T).map T.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h3 : MulAut.conjNormal g y ∈ pCore 2 T :=
      BlockAux.map_pCore_le 2 (MulAut.conjNormal g : MulAut T) ⟨y, hy, rfl⟩
    exact ⟨_, h3, MulAut.conjNormal_apply g y⟩
  have hpg : IsPGroup 2 ((pCore 2 T).map T.subtype) :=
    (BlockAux.pCore_isPGroup 2).map T.subtype
  refine le_trans ?_ (le_core 2 _ hnormal hpg)
  intro x hx
  exact ⟨⟨x, hT hx⟩, hcore (show (⟨x, hT hx⟩ : T) ∈ _ from hx), rfl⟩

theorem lem_5_4_2_bound64_proved (n : ℕ) (hn : n ≤ 64) (L : Subgroup (Equiv.Perm (Fin n))) :
    FactorCommutativity L (pCore 2 L) :=
  lem_5_4_2_bound74_proved n (by omega) L

end Final

end CosetCSP
