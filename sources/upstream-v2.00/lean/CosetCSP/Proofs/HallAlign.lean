/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.HallSolvable

/-!
# Simultaneous alignment of Sylow and Hall subgroups in a product of solvable groups
-/

namespace CosetCSP

open Subgroup

universe u

variable (p : ℕ) [Fact p.Prime]

section Factor

variable {G : Type*} [Group G] [Finite G]

/-- A Sylow `p`-subgroup and a `p'`-Hall subgroup are complements. -/
theorem isComplement'_sylow_hall (P : Sylow p G) {R : Subgroup G} (hR : IsHallPrime p R) :
    (P : Subgroup G).IsComplement' R := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := hR.index_pow
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card R) := by
    rw [ha]
    exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hR.not_dvd)
  apply isComplement'_of_coprime _ hcop
  have hP := (P : Subgroup G).card_mul_index
  have hRc := R.card_mul_index
  rw [hn] at hRc
  -- the `p`-power `p ^ n` is the order of `P`
  have h1 : p ^ n ∣ Nat.card (P : Subgroup G) := by
    have h : p ^ n ∣ Nat.card (P : Subgroup G) * (P : Subgroup G).index := by
      rw [hP, ← hRc]
      exact dvd_mul_left _ _
    exact (Nat.Coprime.pow_left n
      (hp.coprime_iff_not_dvd.mpr P.not_dvd_index)).dvd_of_dvd_mul_right h
  have h2 : Nat.card (P : Subgroup G) ∣ p ^ n := by
    have h : Nat.card (P : Subgroup G) ∣ Nat.card R * p ^ n := by
      rw [hRc, ← hP]
      exact dvd_mul_right _ _
    exact hcop.dvd_of_dvd_mul_left h
  rw [Nat.dvd_antisymm h2 h1, mul_comm]
  exact hRc

/-- Every element is the product of an element of the Sylow subgroup and one of the Hall
subgroup. -/
theorem exists_mul_eq_of_sylow_hall (P : Sylow p G) {R : Subgroup G} (hR : IsHallPrime p R)
    (g : G) : ∃ a ∈ (P : Subgroup G), ∃ b ∈ R, a * b = g := by
  obtain ⟨⟨a, b⟩, h⟩ := (isComplement'_sylow_hall p P hR).2 g
  exact ⟨a, a.2, b, b.2, h⟩

/-- A subgroup of order prime to `p` that contains a `p'`-Hall subgroup equals it. -/
theorem IsHallPrime.eq_of_le {R U : Subgroup G} (hR : IsHallPrime p R) (hle : R ≤ U)
    (hU : ¬ p ∣ Nat.card U) : R = U := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := hR.index_pow
  have h : Nat.card U ∣ Nat.card R * p ^ n := by
    rw [← hn, card_mul_index]
    exact card_subgroup_dvd_card U
  have hdvd : Nat.card U ∣ Nat.card R :=
    (Nat.Coprime.pow_right n (hp.coprime_iff_not_dvd.mpr hU).symm).dvd_of_dvd_mul_right h
  exact eq_of_le_of_card_ge hle (Nat.le_of_dvd Nat.card_pos hdvd)

end Factor

section Image

variable {G K : Type*} [Group G] [Group K]

/-- The image of a `p'`-Hall subgroup under a surjective homomorphism is a `p'`-Hall subgroup. -/
theorem IsHallPrime.map {R : Subgroup G} (hR : IsHallPrime p R) (f : G →* K)
    (hf : Function.Surjective f) : IsHallPrime p (R.map f) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h => hR.not_dvd (h.trans (card_map_dvd R f)), ?_⟩
  obtain ⟨n, hn⟩ := hR.index_pow
  have h := index_map_dvd R hf
  rw [hn] at h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h
  exact ⟨j, hj⟩

/-- The intersection of a `p'`-Hall subgroup with a normal subgroup `N` is a `p'`-Hall subgroup
of `N`. -/
theorem IsHallPrime.subgroupOf [Finite G] {R : Subgroup G} (hR : IsHallPrime p R)
    (N : Subgroup G) [N.Normal] : IsHallPrime p (R.subgroupOf N) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h => hR.not_dvd (h.trans ?_), ?_⟩
  · have e : (R.subgroupOf N).map N.subtype = R ⊓ N := subgroupOf_map_subtype R N
    have h : Nat.card (R.subgroupOf N) = Nat.card (R ⊓ N : Subgroup G) := by
      rw [← e, card_map_of_injective (f := N.subtype) N.subtype_injective]
    rw [h]
    exact card_dvd_of_le inf_le_left
  · obtain ⟨n, hn⟩ := hR.index_pow
    -- `|R| * [N : N ∩ R] = |R N|`, which divides `|G| = |R| * p ^ n`
    have hcm : ∀ H K : Subgroup G, Nat.card (H ⊓ K : Subgroup G) * H.relIndex K = Nat.card K := by
      intro H K
      rw [← inf_relIndex_right H K,
        ← Nat.card_congr (subgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)).toEquiv]
      exact ((H ⊓ K).subgroupOf K).card_mul_index
    have h1 := hcm R N
    have h2 := hcm N R
    have h3 := hcm N (R ⊔ N)
    rw [inf_comm] at h2
    rw [inf_of_le_left (le_sup_right : N ≤ R ⊔ N), relIndex_sup_right] at h3
    have key : Nat.card R * R.relIndex N = Nat.card (R ⊔ N : Subgroup G) := by
      rw [← h3, ← h1, ← h2]
      ring
    have h : R.relIndex N ∣ p ^ n := by
      refine Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α := R)) ?_
      rw [key, ← hn, card_mul_index]
      exact card_subgroup_dvd_card _
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨j, hj⟩

end Image

section Pi

/-- A finite product of solvable groups is solvable. -/
theorem isSolvable_pi_of_finite {ι : Type*} [Finite ι] (L : ι → Type*) [∀ x, Group (L x)]
    [∀ x, Group.IsSolvable (L x)] : Group.IsSolvable (∀ x, L x) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hle : ∀ (n : ℕ) (x : ι) (g : ∀ x, L x), g ∈ derivedSeries (∀ x, L x) n →
      g x ∈ derivedSeries (L x) n := fun n x g hg =>
    map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom L x) n
      (mem_map_of_mem (Pi.evalMonoidHom L x) hg)
  have h : ∀ x, ∃ n, derivedSeries (L x) n = ⊥ := fun x => Group.IsSolvable.solvable
  choose n hn using h
  refine ⟨⟨Finset.univ.sup n, ?_⟩⟩
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  funext x
  have h1 := derivedSeries_antitone (L x) (Finset.le_sup (f := n) (Finset.mem_univ x))
    (hle _ x g hg)
  rw [hn x, mem_bot] at h1
  exact h1

variable {ι : Type u} [Finite ι] (L : ι → Type u) [∀ x, Group (L x)] [∀ x, Finite (L x)]
  [∀ x, Group.IsSolvable (L x)]

/-- **Hall simultaneous alignment.** For a subgroup `H` of a finite product of finite solvable
groups, some conjugate `H'` of `H` factors coordinatewise: its elements that lie in the chosen
Sylow subgroups form a Sylow `p`-subgroup of `H'`, and its elements that lie in the chosen
`p'`-Hall subgroups form a `p'`-Hall subgroup of `H'`. -/
theorem exists_conj_aligned (Q : ∀ x, Sylow p (L x)) (R : ∀ x, Subgroup (L x))
    (hR : ∀ x, IsHallPrime p (R x)) (H : Subgroup (∀ x, L x)) :
    ∃ g : (∀ x, L x),
      let H' := H.map (MulAut.conj g).toMonoidHom
      let A := (H' ⊓ Subgroup.pi Set.univ (fun x => (Q x : Subgroup (L x)))).subgroupOf H'
      let B := (H' ⊓ Subgroup.pi Set.univ R).subgroupOf H'
      IsPGroup p A ∧ ¬ p ∣ A.index ∧ IsHallPrime p B := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hp : p.Prime := Fact.out
  have : Group.IsSolvable (∀ x, L x) := isSolvable_pi_of_finite L
  obtain ⟨P0⟩ : Nonempty (Sylow p H) := inferInstance
  obtain ⟨R0, hR0⟩ := exists_isHallPrime p H
  -- coordinatewise conjugators
  have hco : ∀ x, ∃ g : L x,
      (∀ h ∈ (P0 : Subgroup H), g * (h : ∀ x, L x) x * g⁻¹ ∈ (Q x : Subgroup (L x))) ∧
      (∀ h ∈ R0, g * (h : ∀ x, L x) x * g⁻¹ ∈ R x) := by
    intro x
    set πx : H →* L x := (Pi.evalMonoidHom L x).comp H.subtype with hπx
    obtain ⟨S, hS⟩ := (P0.isPGroup'.map πx).exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (L x) S (Q x)
    have haP : ∀ h ∈ (P0 : Subgroup H), a * πx h * a⁻¹ ∈ (Q x : Subgroup (L x)) := by
      intro h hh
      have hmem : πx h ∈ (S : Subgroup (L x)) := hS (mem_map_of_mem πx hh)
      have : a * πx h * a⁻¹ ∈ ((a • S : Sylow p (L x)) : Subgroup (L x)) := by
        rw [Sylow.coe_subgroup_smul]
        exact Subgroup.smul_mem_pointwise_smul (πx h) (MulAut.conj a) (S : Subgroup (L x)) hmem
      rwa [ha] at this
    obtain ⟨c, hc⟩ := exists_le_conj_of_not_dvd p (L x) (R x) (R0.map πx) (hR x)
      (fun h => hR0.not_dvd (h.trans (card_map_dvd R0 πx)))
    set b : L x := c⁻¹ with hb
    have hbR : ∀ h ∈ R0, b * πx h * b⁻¹ ∈ R x := by
      intro h hh
      obtain ⟨r, hr, e⟩ := hc (mem_map_of_mem πx hh)
      have : πx h = c * r * c⁻¹ := e.symm
      rw [this, hb]
      simpa [mul_assoc] using hr
    obtain ⟨q, hq, r, hr, hqr⟩ := exists_mul_eq_of_sylow_hall p (Q x) (hR x) (a * b⁻¹)
    refine ⟨q⁻¹ * a, fun h hh => ?_, fun h hh => ?_⟩
    · have := mul_mem (mul_mem (inv_mem hq) (haP h hh)) hq
      have e : q⁻¹ * (a * πx h * a⁻¹) * q = q⁻¹ * a * πx h * (q⁻¹ * a)⁻¹ := by group
      rw [e] at this
      exact this
    · have hg : q⁻¹ * a = r * b := by
        have : a = q * r * b := by rw [hqr]; group
        rw [this]; group
      have := mul_mem (mul_mem hr (hbR h hh)) (inv_mem hr)
      have e : r * (b * πx h * b⁻¹) * r⁻¹ = r * b * πx h * (r * b)⁻¹ := by group
      rw [e, ← hg] at this
      exact this
  choose g hgQ hgR using hco
  refine ⟨g, ?_⟩
  intro H' A B
  -- the conjugation as an isomorphism `H ≃* H'`
  let e : H ≃* H' := (MulAut.conj g).subgroupMap H
  have hecoe : ∀ (h : H) (x : ι), (e h : ∀ x, L x) x = g x * (h : ∀ x, L x) x * (g x)⁻¹ :=
    fun h x => rfl
  have hPA : (P0 : Subgroup H).map e.toMonoidHom ≤ A := by
    rintro y ⟨h, hh, rfl⟩
    refine ⟨(e h).2, fun x _ => ?_⟩
    change (e h : ∀ x, L x) x ∈ (Q x : Subgroup (L x))
    rw [hecoe]
    exact hgQ x h hh
  have hRB : R0.map e.toMonoidHom ≤ B := by
    rintro y ⟨h, hh, rfl⟩
    refine ⟨(e h).2, fun x _ => ?_⟩
    change (e h : ∀ x, L x) x ∈ R x
    rw [hecoe]
    exact hgR x h hh
  have hAp : IsPGroup p A := by
    intro a
    have hx : ∀ x, ∃ k : ℕ, ((a : H') : ∀ x, L x) x ^ p ^ k = 1 := by
      intro x
      have hmem : ((a : H') : ∀ x, L x) x ∈ (Q x : Subgroup (L x)) := a.2.2 x (Set.mem_univ x)
      obtain ⟨k, hk⟩ := (Q x).isPGroup' ⟨_, hmem⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    choose k hk using hx
    refine ⟨Finset.univ.sup k, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have hle : k x ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ x)
    obtain ⟨d, hd⟩ := pow_dvd_pow p hle
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, Pi.pow_apply, Pi.one_apply]
    rw [hd, pow_mul, hk x, one_pow]
  refine ⟨hAp, fun h => ?_, ?_⟩
  · have h1 : p ∣ ((P0 : Subgroup H).map e.toMonoidHom).index :=
      h.trans (index_dvd_of_le hPA)
    rw [show ((P0 : Subgroup H).map e.toMonoidHom).index = (P0 : Subgroup H).index from
      index_map_equiv _ e] at h1
    exact P0.not_dvd_index h1
  · refine ⟨?_, ?_⟩
    · intro hdvd
      have : Fintype B := Fintype.ofFinite B
      obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' p hdvd
      have hbx : ∀ x, orderOf (((b : H') : ∀ x, L x) x) = 1 := by
        intro x
        have hmem : ((b : H') : ∀ x, L x) x ∈ R x := b.2.2 x (Set.mem_univ x)
        have h1 : orderOf (((b : H') : ∀ x, L x) x) ∣ p := by
          rw [← hb]
          exact orderOf_map_dvd (((Pi.evalMonoidHom L x).comp H'.subtype).comp B.subtype) b
        rcases hp.eq_one_or_self_of_dvd _ h1 with h2 | h2
        · exact h2
        · exfalso
          apply (hR x).not_dvd
          have h3 := orderOf_dvd_natCard (⟨_, hmem⟩ : R x)
          rwa [orderOf_mk, h2] at h3
      have hb1 : b = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        exact orderOf_eq_one_iff.mp (hbx x)
      rw [hb1, orderOf_one] at hb
      exact hp.one_lt.ne hb
    · obtain ⟨n, hn⟩ := hR0.index_pow
      have h1 : B.index ∣ (R0.map e.toMonoidHom).index := index_dvd_of_le hRB
      rw [show (R0.map e.toMonoidHom).index = R0.index from index_map_equiv _ e, hn] at h1
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp h1
      exact ⟨j, hj⟩

end Pi

end CosetCSP
