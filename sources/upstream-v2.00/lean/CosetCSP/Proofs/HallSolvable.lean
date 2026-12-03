/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Hall subgroups of finite solvable groups: the `p'` case

Existence of a subgroup of order prime to `p` and index a power of `p` in a finite solvable
group, and the fact that every subgroup of order prime to `p` lies in a conjugate of it.
-/

namespace CosetCSP

open Subgroup
open scoped commutatorElement

universe u

section Basic

variable {G : Type*} [Group G]

/-- A `p'`-Hall subgroup: its order is prime to `p` and its index is a power of `p`. -/
structure IsHallPrime (p : ℕ) (H : Subgroup G) : Prop where
  not_dvd : ¬ p ∣ Nat.card H
  index_pow : ∃ n : ℕ, H.index = p ^ n

/-- A conjugate of a `p'`-Hall subgroup is a `p'`-Hall subgroup. -/
theorem IsHallPrime.conj {p : ℕ} {H : Subgroup G} (hH : IsHallPrime p H) (g : G) :
    IsHallPrime p (H.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨?_, ?_⟩
  · rw [card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective]
    exact hH.not_dvd
  · obtain ⟨n, hn⟩ := hH.index_pow
    exact ⟨n, (index_map_equiv H (MulAut.conj g)).trans hn⟩

/-- Conjugating twice is conjugating by the product. -/
theorem map_conj_map_conj (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [map_map]
  congr 1
  ext x
  simp [mul_assoc]

/-- The order of the preimage of a subgroup of a quotient. -/
theorem card_comap_mk' [Finite G] (N : Subgroup G) [N.Normal] (K : Subgroup (G ⧸ N)) :
    Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card K := by
  have h1 := (K.comap (QuotientGroup.mk' N)).card_mul_index
  rw [index_comap_of_surjective K (QuotientGroup.mk'_surjective N)] at h1
  have h2 := N.card_mul_index
  rw [index_eq_card N, ← K.card_mul_index, ← mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) (h1.trans h2.symm)

end Basic

section AbelianNormal

variable {G : Type*} [Group G]

/-- A nontrivial finite solvable group has a nontrivial abelian normal subgroup of prime
exponent. -/
theorem exists_normal_elementary [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (q : ℕ), q.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ ∀ a ∈ N, a ^ q = 1 := by
  classical
  have hsol : ∃ n, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have hn : derivedSeries G (Nat.find hsol) = ⊥ := Nat.find_spec hsol
  have hn0 : Nat.find hsol ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hn
    exact top_ne_bot hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hDne : derivedSeries G m ≠ ⊥ := Nat.find_min hsol (by omega : m < Nat.find hsol)
  have hDcomm : ∀ a ∈ derivedSeries G m, ∀ b ∈ derivedSeries G m, a * b = b * a := by
    intro a ha b hb
    have h : ⁅a, b⁆ ∈ derivedSeries G (m + 1) := by
      rw [derivedSeries_succ]
      exact commutator_mem_commutator ha hb
    rw [← Nat.succ_eq_add_one, ← hm, hn, mem_bot] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp h
  have : Nontrivial (derivedSeries G m) := (nontrivial_iff_ne_bot _).mpr hDne
  have hcard : Nat.card (derivedSeries G m) ≠ 1 := (Finite.one_lt_card).ne'
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hqd
  let N : Subgroup G :=
    { carrier := {a | a ∈ derivedSeries G m ∧ a ^ q = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hDcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  refine ⟨N, q, hq, ?_, ?_, fun a ha b hb => hDcomm a ha.1 b hb.1, fun a ha => ha.2⟩
  · refine ⟨fun a ha g => ⟨(derivedSeries_normal G m).conj_mem a ha.1 g, ?_⟩⟩
    rw [conj_pow, ha.2, mul_one, mul_inv_cancel]
  · intro hbot
    have hxq : (x : G) ^ q = 1 := by
      have h := pow_orderOf_eq_one x
      rw [hx] at h
      exact_mod_cast congrArg Subtype.val h
    have hxN : (x : G) ∈ N := ⟨x.2, hxq⟩
    rw [hbot, mem_bot, OneMemClass.coe_eq_one] at hxN
    rw [hxN, orderOf_one] at hx
    exact hq.one_lt.ne hx

/-- Two complements of an abelian normal subgroup of order prime to its index are conjugate. -/
theorem exists_conj_of_isComplement' [Finite G] {N K₁ K₂ : Subgroup G} [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hcop : (Nat.card N).Coprime N.index)
    (h₁ : N.IsComplement' K₁) (h₂ : N.IsComplement' K₂) :
    ∃ v ∈ N, K₁.map (MulAut.conj v).toMonoidHom = K₂ := by
  classical
  let : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  have : Fintype K₁ := Fintype.ofFinite K₁
  -- for `g ∈ K₁` choose `c g ∈ N` with `c g * g ∈ K₂`
  have hex : ∀ g : K₁, ∃ c : N, (c : G) * g ∈ K₂ := by
    intro g
    obtain ⟨⟨n, k⟩, hnk⟩ := h₂.2 (g : G)
    refine ⟨(⟨n, n.2⟩ : N)⁻¹, ?_⟩
    have : ((n : G))⁻¹ * (g : G) = k := by
      rw [← hnk]; simp
    simp only [InvMemClass.coe_inv]
    rw [this]
    exact k.2
  choose c hc using hex
  have huniq : ∀ (g : K₁) (d : N), (d : G) * g ∈ K₂ → d = c g := by
    intro g d hd
    have hmem : (d : G) * (c g : G)⁻¹ ∈ K₂ := by
      have h := mul_mem hd (inv_mem (hc g))
      simpa [mul_assoc] using h
    have hN : (d : G) * (c g : G)⁻¹ ∈ N := mul_mem d.2 (inv_mem (c g).2)
    have h1 : (d : G) * (c g : G)⁻¹ = 1 :=
      mem_bot.mp (h₂.disjoint.le_bot ⟨hN, hmem⟩)
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  -- conjugation by an element of `G`, as an endomorphism of `N`
  let φ : G → N →* N := fun g =>
    { toFun := fun n => ⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n n.2 g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hφ : ∀ (g : G) (n : N), (φ g n : G) = g * n * g⁻¹ := fun _ _ => rfl
  have hcocycle : ∀ g g' : K₁, c (g * g') = c g * φ g (c g') := by
    intro g g'
    refine (huniq (g * g') _ ?_).symm
    have h := mul_mem (hc g) (hc g')
    have e : ((c g * φ g (c g') : N) : G) * ((g * g' : K₁) : G) =
        ((c g : G) * g) * ((c g' : G) * g') := by
      simp [hφ, mul_assoc]
    rw [e]
    exact h
  let U : N := ∏ g' : K₁, c g'
  have hcard : Nat.card K₁ = N.index := h₁.symm.index_eq_card.symm
  have hpow : ∀ g : K₁, c g ^ N.index * φ g U = U := by
    intro g
    have h : ∏ g' : K₁, c (g * g') = U :=
      Equiv.prod_comp (Equiv.mulLeft g) (fun g' => c g')
    simp only [hcocycle] at h
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard, ← map_prod] at h
    exact h
  obtain ⟨v, hv⟩ : ∃ v : N, v ^ N.index = U :=
    ⟨(powCoprime hcop).symm U, (powCoprime hcop).apply_symm_apply U⟩
  have hcv : ∀ g : K₁, c g = v * (φ g v)⁻¹ := by
    intro g
    apply (powCoprime hcop).injective
    rw [powCoprime_apply, powCoprime_apply, mul_pow, inv_pow, ← map_pow, hv,
      eq_mul_inv_iff_mul_eq]
    exact hpow g
  have hle : K₁.map (MulAut.conj (v : G)).toMonoidHom ≤ K₂ := by
    rintro x ⟨g, hg, rfl⟩
    have h := hc ⟨g, hg⟩
    have e : (c ⟨g, hg⟩ : G) * g = (v : G) * g * (v : G)⁻¹ := by
      rw [hcv ⟨g, hg⟩]
      simp [hφ, mul_assoc]
    rw [e] at h
    simpa using h
  refine ⟨v, v.2, eq_of_le_of_card_ge hle (le_of_eq ?_)⟩
  rw [card_map_of_injective (f := (MulAut.conj (v : G)).toMonoidHom)
    (MulAut.conj (v : G)).injective, ← h₁.symm.index_eq_card, ← h₂.symm.index_eq_card]

end AbelianNormal

section Existence

variable (p : ℕ) [Fact p.Prime]

/-- **Hall, existence**: a finite solvable group has a `p'`-Hall subgroup. -/
theorem exists_isHallPrime (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, IsHallPrime p H := by
  have hp : p.Prime := Fact.out
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · refine ⟨⊤, ?_, 0, by simp⟩
      rw [card_top, Nat.card_of_subsingleton (1 : G)]
      exact hp.not_dvd_one
    obtain ⟨N, q, hq, hN, hNne, hab, hexp⟩ := exists_normal_elementary (G := G)
    have hlt : Nat.card (G ⧸ N) < n := by
      have h1 : 1 < Nat.card N := (one_lt_card_iff_ne_bot N).mpr hNne
      rw [← hn, ← N.card_mul_index, ← index_eq_card]
      exact lt_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) h1
    obtain ⟨Hbar, hH1, k, hk⟩ := ih _ hlt (G ⧸ N) rfl
    have hindex : (Hbar.comap (QuotientGroup.mk' N)).index = p ^ k := by
      rw [index_comap_of_surjective Hbar (QuotientGroup.mk'_surjective N), hk]
    have hNH : N ≤ Hbar.comap (QuotientGroup.mk' N) := QuotientGroup.le_comap_mk' N Hbar
    have hcardH := card_comap_mk' N Hbar
    have : Fact q.Prime := ⟨hq⟩
    have hNq : IsPGroup q N := fun a =>
      ⟨1, by rw [pow_one]; exact Subtype.ext (by simpa using hexp a a.2)⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hNq
    by_cases hpq : q = p
    · -- `N` is a `p`-group: take a Schur–Zassenhaus complement inside the preimage
      set H := Hbar.comap (QuotientGroup.mk' N) with hHdef
      have hc : Nat.card (N.subgroupOf H) = Nat.card N :=
        Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv
      have hidx : (N.subgroupOf H).index = Nat.card Hbar := by
        have h1 := (N.subgroupOf H).card_mul_index
        rw [hc, hcardH] at h1
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
      have hcop : (Nat.card (N.subgroupOf H)).Coprime (N.subgroupOf H).index := by
        rw [hc, hidx, ha, hpq]
        exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hH1)
      obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime hcop
      have hKcard : Nat.card K = Nat.card Hbar := hK.symm.index_eq_card.symm.trans hidx
      have hKindex : K.index = Nat.card N := hK.index_eq_card.trans hc
      refine ⟨K.map H.subtype, ?_, a + k, ?_⟩
      · rw [card_map_of_injective (f := H.subtype) H.subtype_injective, hKcard]
        exact hH1
      · rw [index_map_subtype, hKindex, hindex, ha, hpq, pow_add]
    · refine ⟨Hbar.comap (QuotientGroup.mk' N), ?_, k, hindex⟩
      rw [hcardH, ha]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)).symm
      · exact hH1 h

end Existence

section Containment

variable (p : ℕ) [Fact p.Prime]

/-- **Hall, containment**: every subgroup of order prime to `p` of a finite solvable group lies in
a conjugate of any given `p'`-Hall subgroup. -/
theorem exists_le_conj_of_not_dvd (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (H U : Subgroup G) (hH : IsHallPrime p H) (hU : ¬ p ∣ Nat.card U) :
    ∃ g : G, U ≤ H.map (MulAut.conj g).toMonoidHom := by
  have hp : p.Prime := Fact.out
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · refine ⟨1, fun x _ => ?_⟩
      rw [Subsingleton.elim x 1]
      exact one_mem _
    obtain ⟨N, q, hq, hN, hNne, hab, hexp⟩ := exists_normal_elementary (G := G)
    have hlt : Nat.card (G ⧸ N) < n := by
      have h1 : 1 < Nat.card N := (one_lt_card_iff_ne_bot N).mpr hNne
      rw [← hn, ← N.card_mul_index, ← index_eq_card]
      exact lt_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) h1
    set π := QuotientGroup.mk' N with hπ
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    have hHbar : IsHallPrime p (H.map π) := by
      refine ⟨fun h => hH.not_dvd (h.trans (card_map_dvd H π)), ?_⟩
      obtain ⟨k, hk⟩ := hH.index_pow
      have h := index_map_dvd H hsurj
      rw [hk] at h
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h
      exact ⟨j, hj⟩
    obtain ⟨gbar, hg⟩ := ih _ hlt (G ⧸ N) (H.map π) (U.map π) hHbar
      (fun h => hU (h.trans (card_map_dvd U π))) rfl
    obtain ⟨g0, rfl⟩ := hsurj gbar
    set H' := H.map (MulAut.conj g0).toMonoidHom with hH'def
    have hH' : IsHallPrime p H' := hH.conj g0
    have hmap : H'.map π = (H.map π).map (MulAut.conj (π g0)).toMonoidHom := by
      rw [hH'def, map_map, map_map]
      congr 1
    have hUH : U.map π ≤ H'.map π := hmap ▸ hg
    have : Fact q.Prime := ⟨hq⟩
    have hNq : IsPGroup q N := fun a =>
      ⟨1, by rw [pow_one]; exact Subtype.ext (by simpa using hexp a a.2)⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hNq
    have hsup : (H'.map π).comap π = H' ⊔ N := by
      rw [comap_map_eq, hπ, QuotientGroup.ker_mk']
    have hUsup : U ≤ H' ⊔ N := hsup ▸ map_le_iff_le_comap.mp hUH
    by_cases hpq : q = p
    swap
    · -- `N` has order prime to `p`, so it already lies in `H'`
      have hnd : ¬ p ∣ Nat.card (H' ⊔ N : Subgroup G) := by
        rw [← hsup, hπ, card_comap_mk', ← hπ, ha]
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with h | h
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)).symm
        · exact hH'.not_dvd (h.trans (card_map_dvd H' _))
      obtain ⟨k, hk⟩ := hH'.index_pow
      have hdvd : Nat.card (H' ⊔ N : Subgroup G) ∣ Nat.card H' := by
        have h1 : Nat.card (H' ⊔ N : Subgroup G) ∣ Nat.card H' * p ^ k := by
          rw [← hk, card_mul_index]
          exact card_subgroup_dvd_card _
        exact (Nat.Coprime.pow_right k
          (hp.coprime_iff_not_dvd.mpr hnd).symm).dvd_of_dvd_mul_right h1
      have heq : H' = H' ⊔ N :=
        eq_of_le_of_card_ge le_sup_left (Nat.le_of_dvd Nat.card_pos hdvd)
      exact ⟨g0, hUsup.trans (le_of_eq heq.symm)⟩
    · -- `N` is a `p`-group: two complements of `N` in `U ⊔ N` are conjugate
      set L : Subgroup G := U ⊔ N with hL
      have hNL : N ≤ L := le_sup_right
      have hUL : U ≤ L := le_sup_left
      set V : Subgroup G := H' ⊓ L with hV
      have hVL : V ≤ L := inf_le_right
      have hcopN : ∀ W : Subgroup G, ¬ p ∣ Nat.card W → (Nat.card N).Coprime (Nat.card W) := by
        intro W hW
        rw [ha, hpq]
        exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hW)
      have hdisj : ∀ W : Subgroup G, ¬ p ∣ Nat.card W → Disjoint N W := fun W hW =>
        disjoint_of_coprime_natCard (hcopN W hW)
      have hVnd : ¬ p ∣ Nat.card V := fun h =>
        hH'.not_dvd (h.trans (card_dvd_of_le inf_le_left))
      have hcardmap : ∀ W : Subgroup G, ¬ p ∣ Nat.card W → Nat.card (W.map π) = Nat.card W := by
        intro W hW
        have hinj : Function.Injective (π.comp W.subtype) := by
          rw [injective_iff_map_eq_one]
          intro w hw
          have hwN : (w : G) ∈ N := (QuotientGroup.eq_one_iff _).mp hw
          exact Subtype.ext (mem_bot.mp ((hdisj W hW).le_bot ⟨hwN, w.2⟩))
        have h := card_map_of_injective (K := (⊤ : Subgroup W)) hinj
        rw [← map_map, ← MonoidHom.range_eq_map, range_subtype, card_top] at h
        exact h
      have hVmap : V.map π = U.map π := by
        apply le_antisymm
        · rintro y ⟨x, hx, rfl⟩
          have hxL : x ∈ L := hx.2
          have hLmap : L.map π = U.map π := by
            rw [hL, Subgroup.map_sup]
            have : N.map π = ⊥ := by
              rw [Subgroup.map_eq_bot_iff, hπ, QuotientGroup.ker_mk']
            rw [this, sup_bot_eq]
          exact hLmap ▸ mem_map_of_mem π hxL
        · rintro y ⟨u, hu, rfl⟩
          obtain ⟨h, hh, hhu⟩ := hUH (mem_map_of_mem π hu)
          have hmemN : h⁻¹ * u ∈ N := QuotientGroup.eq.mp hhu
          have hhL : h ∈ L := by
            have e : h = u * (h⁻¹ * u)⁻¹ := by group
            rw [e]
            exact mul_mem (hUL hu) (inv_mem (hNL hmemN))
          exact ⟨h, ⟨hh, hhL⟩, hhu⟩
      have hcardVU : Nat.card V = Nat.card U := by
        rw [← hcardmap V hVnd, ← hcardmap U hU, hVmap]
      have hcardL : Nat.card L = Nat.card N * Nat.card U := by
        have hLc : L = (U.map π).comap π := by
          rw [comap_map_eq, hπ, QuotientGroup.ker_mk']
        rw [hLc, hπ, card_comap_mk', ← hπ, hcardmap U hU]
      have hsub : ∀ W : Subgroup G, W ≤ L → Nat.card (W.subgroupOf L) = Nat.card W :=
        fun W hW => Nat.card_congr (subgroupOfEquivOfLe hW).toEquiv
      have hcompl : ∀ W : Subgroup G, W ≤ L → ¬ p ∣ Nat.card W → Nat.card W = Nat.card U →
          (N.subgroupOf L).IsComplement' (W.subgroupOf L) := by
        intro W hW hnd hcw
        apply isComplement'_of_coprime
        · rw [hsub N hNL, hsub W hW, hcw, hcardL]
        · rw [hsub N hNL, hsub W hW]
          exact hcopN W hnd
      have hab' : ∀ x ∈ N.subgroupOf L, ∀ y ∈ N.subgroupOf L, x * y = y * x :=
        fun x hx y hy => Subtype.ext (hab _ hx _ hy)
      have hcop' : (Nat.card (N.subgroupOf L)).Coprime (N.subgroupOf L).index := by
        rw [(hcompl U hUL hU rfl).symm.index_eq_card, hsub N hNL, hsub U hUL]
        exact hcopN U hU
      obtain ⟨l, _, hl⟩ := exists_conj_of_isComplement' hab' hcop'
        (hcompl V hVL hVnd hcardVU) (hcompl U hUL hU rfl)
      refine ⟨(l : G) * g0, fun u hu => ?_⟩
      have hmem : (⟨u, hUL hu⟩ : L) ∈ U.subgroupOf L := hu
      rw [← hl] at hmem
      obtain ⟨v, hv, hvu⟩ := hmem
      rw [← map_conj_map_conj, ← hH'def]
      exact ⟨(v : G), hv.1, congrArg Subtype.val hvu⟩

end Containment

end CosetCSP
