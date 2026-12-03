/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Descent
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.ExactLift

/-!
# Central lifting (Proposition 3.2) and dual-socle vanishing (Lemma 3.3)

Both follow from the descent to the `p`-parts. In Proposition 3.2 the subgroups `Z x` are central,
the cocycle is a homomorphism, and the descent is applied to `H̄` itself. In Lemma 3.3 the variable
`x₁` is pinned and the descent is applied to the elements of `H̄` with trivial coordinate at `x₁`.
-/

open scoped Pointwise

namespace CosetCSP

namespace ShiftedForm

variable {p : ℕ} (D : ShiftedForm p)

/-- A tuple that satisfies a constraint lies over `H̄`. -/
theorem exists_Hbar_of_mem_rel (c : D.J.C) {t : D.J.Local (D.J.scope c)} (ht : t ∈ D.J.rel c) :
    ∃ n ∈ D.Hbar, ∀ x : D.J.scope c, D.π x.1 (t x) = n x.1 := by
  rw [D.rel_eq c, Set.mem_smul_set_iff_inv_smul_mem] at ht
  have hmem : (fun x : D.J.scope c => D.π x.1
        (((fun x : D.J.scope c => D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)))⁻¹ • t) x)) ∈
      (fun (h : ∀ x, D.Q x) (x : D.J.scope c) => h x.1) '' (D.Hbar : Set (∀ x, D.Q x)) := by
    rw [← D.proj_Hc c]
    exact ⟨_, ht, rfl⟩
  obtain ⟨n, hn, e⟩ := hmem
  refine ⟨n, hn, fun x => ?_⟩
  have h1 : D.π x.1 (D.ι x.1 (Multiplicative.ofAdd (D.zstar c x))) = 1 := by
    have h : D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) ∈ (D.π x.1).ker := by
      rw [← D.range_ι]
      exact ⟨_, rfl⟩
    exact h
  have h2 : n x.1 = D.π x.1
      ((D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)))⁻¹ * t x) := congrFun e x
  rw [h2, map_mul, map_inv, h1, inv_one, one_mul]

/-- An element of the product of the quotient groups that agrees with an element of `H̄` on every
set of at most `r` variables lies in `H̄`. -/
theorem mem_Hbar_of_locally [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)] {r : ℕ}
    (hr : D.J.Arity r) (S : D.J.Family)
    (hsol : (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    (q : ∀ x, D.Q x)
    (hq : ∀ T : Finset D.J.X, T.card ≤ r → ∃ n ∈ D.Hbar, ∀ x ∈ T, q x = n x) :
    q ∈ D.Hbar := by
  have key : q ∈ (D.J.quotInst D.Q D.π S r).Sol := by
    intro d
    cases d with
    | inl c =>
      obtain ⟨n, hn, h⟩ := hq (D.J.scope c) (hr c)
      have hn' : n ∈ (D.J.quotInst D.Q D.π S r).Sol := by
        rw [hsol]
        exact hn
      have e : (fun x : D.J.scope c => q x.1) = fun x : D.J.scope c => n x.1 :=
        funext fun x => h x.1 x.2
      change (fun x : D.J.scope c => q x.1) ∈ D.J.mapLocal (fun x => D.π x) (D.J.scope c) ''
        S (D.J.scope c)
      rw [e]
      exact hn' (Sum.inl c)
    | inr U =>
      obtain ⟨n, hn, h⟩ := hq U.1 U.2
      have hn' : n ∈ (D.J.quotInst D.Q D.π S r).Sol := by
        rw [hsol]
        exact hn
      have e : (fun x : U.1 => q x.1) = fun x : U.1 => n x.1 := funext fun x => h x.1 x.2
      change (fun x : U.1 => q x.1) ∈ D.J.mapLocal (fun x => D.π x) U.1 '' S U.1
      rw [e]
      exact hn' (Sum.inr U)
  rw [hsol] at key
  exact key

end ShiftedForm

/-- The order of a `p`-subgroup of a group of order at most `L` is `p ^ e` with `e ≤ L`. -/
theorem exists_exponent_le (p : ℕ) [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q] {P : Subgroup Q}
    (hP : IsPGroup p P) {L : ℕ} (hL : Nat.card Q ≤ L) : ∃ e ≤ L, Nat.card P = p ^ e := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hP
  refine ⟨e, ?_, he⟩
  have h1 : p ^ e ≤ L := by
    rw [← he]
    exact (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card P)).trans hL
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans h1

theorem prop_3_2_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (_hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ] (Z : Subgroup Γ)
    [Z.Normal] (hZc : Z ≤ Subgroup.center Γ) (hZp : ∀ z ∈ Z, z ^ p = 1)
    (hΓ : ∃ i, Nonempty (Γ ⧸ Z ≃* G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  set L : ℕ := (∑ i, Nat.card (G i)) + Nat.card Γ with hLdef
  have hLG : ∀ i, Nat.card (G i) ≤ L := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (Nat.card (G j))) (Finset.mem_univ i)).trans
      (Nat.le_add_right _ _)
  obtain ⟨ks, hks⟩ := hsolve r hr
  obtain ⟨kd, hkd, hdesc⟩ := descent p L r
  set k : ℕ := max kd (ks + r) with hk
  have hrk : r ≤ k := hkd.trans (le_max_left _ _)
  refine ⟨k, hrk, fun J hJ hO hrJ hacc => ?_⟩
  classical
  -- the central subgroups of the domain groups
  let Zx : ∀ x, Subgroup (J.K x) := fun x =>
    if h : Nonempty (J.K x ≃* Γ) then Z.comap h.some.toMonoidHom else ⊥
  have hZpos : ∀ x (h : Nonempty (J.K x ≃* Γ)), Zx x = Z.comap h.some.toMonoidHom :=
    fun x h => dif_pos h
  have hZneg : ∀ x, ¬ Nonempty (J.K x ≃* Γ) → Zx x = ⊥ := fun x h => dif_neg h
  have hcent : ∀ x, Zx x ≤ Subgroup.center (J.K x) := by
    intro x a ha
    by_cases h : Nonempty (J.K x ≃* Γ)
    · rw [hZpos x h] at ha
      refine Subgroup.mem_center_iff.mpr fun b => h.some.injective ?_
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp (hZc ha) (h.some b)
    · rw [hZneg x h, Subgroup.mem_bot] at ha
      rw [ha]
      exact one_mem _
  have : ∀ x, (Zx x).Normal := fun x =>
    ⟨fun a ha b => by
      have e : b * a * b⁻¹ = a := by
        rw [Subgroup.mem_center_iff.mp (hcent x ha) b, mul_inv_cancel_right]
      rwa [e]⟩
  have : ∀ x, DecidableEq (J.K x ⧸ Zx x) := fun _ => Classical.decEq _
  have : ∀ x, Fintype (J.K x ⧸ Zx x) := fun _ => Fintype.ofFinite _
  have hZcomm : ∀ x, ∀ a ∈ Zx x, ∀ b ∈ Zx x, a * b = b * a := fun x a ha b _ =>
    (Subgroup.mem_center_iff.mp (hcent x ha) b).symm
  have hZxp : ∀ x, ∀ a ∈ Zx x, a ^ p = 1 := by
    intro x a ha
    by_cases h : Nonempty (J.K x ≃* Γ)
    · rw [hZpos x h] at ha
      refine h.some.injective ?_
      rw [map_pow, map_one]
      exact hZp _ ha
    · rw [hZneg x h, Subgroup.mem_bot] at ha
      rw [ha, one_pow]
  have hquot : ∀ x, familyClass G (J.K x ⧸ Zx x) := by
    intro x
    by_cases h : Nonempty (J.K x ≃* Γ)
    · obtain ⟨i, ⟨f⟩⟩ := hΓ
      have hmap : (Zx x).map (h.some : J.K x →* Γ) = Z := by
        rw [hZpos x h]
        exact Subgroup.map_comap_eq_self_of_surjective h.some.surjective Z
      exact ⟨i, ⟨(QuotientGroup.congr (Zx x) Z h.some hmap).trans f⟩⟩
    · obtain ⟨i, ⟨f⟩⟩ := (hO x).resolve_right h
      exact ⟨i, ⟨((QuotientGroup.quotientMulEquivOfEq (hZneg x h)).trans
        QuotientGroup.quotientBot).trans f⟩⟩
  have hsolv : ∀ x, Group.IsSolvable (J.K x) := by
    intro x
    rcases hO x with ⟨i, ⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact solvable_of_solvable_injective (f := f.toMonoidHom) f.injective
    · exact solvable_of_solvable_injective (f := f.toMonoidHom) f.injective
  -- the standard shifted form
  have hlift := exactLift_quot (familyClass G) r ks k hr hks (le_max_right _ _) J hJ hrJ hacc
    Zx hquot
  obtain ⟨D, _, _, S, e, κ, g, harity, hS, hne, hrel, hscope, hsol, hfrom, _, _, _, hx⟩ :=
    exists_normalization p J r k hrJ hr hrk (J.cohFixpoint k)
      (def_2_2_fixpoint_isCohFamily_proved J k) hacc
      (fun U hU a ha b hb c hc => MaltsevClosure.cohFixpoint_maltsev hJ k U hU ha hb hc)
      Zx hZcomm hZxp hlift
  suffices h : D.J.Sol.Nonempty by
    obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, _⟩ := hfrom y hy
    exact ⟨z, hz⟩
  -- the quotient groups
  have hfinQ : ∀ x, Finite (D.Q x) := fun x => Finite.of_surjective (D.π x) (D.π_surjective x)
  have hQ : ∀ x, Group.IsSolvable (D.Q x) ∧ Nat.card (D.Q x) ≤ L := by
    intro x
    obtain ⟨_, f, hf, _⟩ := hx x
    have := hsolv (e x)
    refine ⟨solvable_of_solvable_injective hf, ?_⟩
    obtain ⟨i, ⟨φ⟩⟩ := hquot (e x)
    exact (Nat.card_le_card_of_injective f hf).trans
      ((Nat.card_congr φ.toEquiv).le.trans (hLG i))
  have : ∀ x, Group.IsSolvable (D.Q x) := fun x => (hQ x).1
  -- `H̄` acts trivially
  have htriv : ∀ x (q : D.Q x) (a : D.A x), q • a = a := by
    intro x q a
    obtain ⟨hκ, _, _, _, hrange, _⟩ := hx x
    obtain ⟨y, rfl⟩ := D.π_surjective x q
    refine Multiplicative.ofAdd.injective (D.ι_injective x ?_)
    rw [D.ι_smul]
    have hmem : κ x (D.ι x (Multiplicative.ofAdd a)) ∈ Zx (e x) := by
      rw [← hrange]
      exact ⟨_, rfl⟩
    have hcomm : y * D.ι x (Multiplicative.ofAdd a) = D.ι x (Multiplicative.ofAdd a) * y := by
      refine hκ ?_
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp (hcent _ hmem) (κ x y)
    rw [hcomm, mul_inv_cancel_right]
  obtain ⟨Φ, hΦ, hcoc, hiff⟩ := prop_2_5_2_proved p D D.Vcok D.cokModel
  refine hiff.mpr ?_
  have hact : ∀ (h : D.Hbar) (v : D.Vcok), h • v = v := by
    intro h v
    obtain ⟨a, rfl⟩ := D.cokModel.q_surjective v
    rw [← D.cokModel.q_act]
    exact congrArg _ (funext fun c => funext fun x => htriv x.1 _ _)
  have hadd : ∀ g h : D.Hbar, Φ (g * h) = Φ g + Φ h := by
    intro g h
    have h1 : Φ (g * h) = g • Φ h + Φ g := hcoc g h
    rw [h1, hact, add_comm]
  have h1Φ : Φ 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    exact left_eq_add.mp h
  obtain ⟨Qp, Rr, hQp, hRr, hQR, hsplit⟩ := exists_split p D.Q D.Hbar
  -- the values of the cocycle at the `p`-elements
  let Wg : AddSubgroup D.Vcok :=
    { carrier := {v | ∃ h : D.Hbar, (∀ x, (h : ∀ x, D.Q x) x ∈ Qp x) ∧ Φ h = v}
      zero_mem' := ⟨1, fun x => one_mem _, h1Φ⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, fun x => mul_mem (hg x) (hh x), hadd g h⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, fun x => inv_mem (hg x), ?_⟩
        have h := hadd g g⁻¹
        rw [mul_inv_cancel, h1Φ] at h
        exact (neg_eq_of_add_eq_zero_right h.symm).symm }
  set W : Submodule (ZMod p) D.Vcok := AddSubgroup.toZModSubmodule p Wg with hW
  by_cases hc : D.cstar D.cokModel ∈ W
  · obtain ⟨h, _, hh⟩ := (show D.cstar D.cokModel ∈ Wg from hc)
    exact ⟨h, hh⟩
  exfalso
  obtain ⟨lam, hlam, hlamW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hlam0 : ∀ v ∈ W, lam v = 0 := by
    intro v hv
    have h : lam v ∈ W.map lam := ⟨v, hv, rfl⟩
    rwa [hlamW, Submodule.mem_bot] at h
  obtain ⟨w, hw⟩ : ∃ w : D.J.Weights, D.J.IsAffineSol k S w := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨w, hw, _⟩ := hS.exists_pinned ∅ (by simp) t ht
    exact ⟨w, hw⟩
  refine hlam (hdesc k (le_max_left _ _) D harity D.Vcok D.cokModel Φ hΦ Qp Rr
    (fun x => exists_exponent_le p (hQp x) (hQ x).2) hRr hQR D.Hbar le_rfl hsplit lam
    (fun h _ v => by rw [hact])
    (fun h _ hh => hlam0 _ (show Φ h ∈ Wg from ⟨h, hh, rfl⟩))
    {U : Finset D.J.X // U.card ≤ r} Subtype.val (fun U => U.2) ?_ S w
    hS.toIsConsistentFamily hw ?_ ?_)
  · intro q _ hq
    refine D.mem_Hbar_of_locally harity S hsol q fun T hT => ?_
    obtain ⟨n, hn, _, h⟩ := hq ⟨T, hT⟩
    exact ⟨n, hn, h⟩
  · rintro ⟨U, hU⟩ t ht
    obtain ⟨c, rfl⟩ := hscope U hU
    rw [← hrel c] at ht
    exact D.exists_Hbar_of_mem_rel c ht
  · intro c t ht
    rw [← hrel c] at ht
    exact D.exists_Hbar_of_mem_rel c ht

open ExactLiftAux in
/-- Lemma 3.3 with the printed bound: `k₀` is a width with which `Coh_k` solves the instances of
arity `r` over the family, `kNS` a width for the expectation clause of Theorem 2.4(1) over the
Sylow `p`-subgroups, and every `k ≥ max (k₀ + r) kNS + 1` serves. -/
theorem lem_3_3_bound_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (r : ℕ) (hr : 1 ≤ r) (P : ∀ i, Sylow p (G i))
    (k₀ kNS : ℕ) (h₀ : CohSolves (familyClass G) r k₀)
    (hNS : ∀ J : Instance, J.IsCoset →
      J.Over (familyClass fun i => ((P i : Subgroup (G i)))) → J.Arity r → J.Sol.Nonempty →
      ∀ (E : Type) [Fintype E] (T : E → Finset J.X) (f : ∀ e, J.Local (T e) → ZMod p),
        (∀ e, (T e).card ≤ r) → (∀ y ∈ J.Sol, ∑ e, f e (J.proj (T e) y) = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily kNS S → J.IsAffineSol kNS S w →
          ∑ e, ∑ t : J.Local (T e), (w (T e) t : ZMod p) * f e t = 0) :
    ∀ k : ℕ, max (k₀ + r) kNS + 1 ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.Arity r → (∀ x, familyClass G (D.Q x)) →
        ∀ S : D.J.Family, D.J.IsCohFamily k S → (S ∅).Nonempty →
        (∀ c, D.J.rel c = S (D.J.scope c)) →
        (∀ U : Finset D.J.X, U.card ≤ r →
          ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U))) →
        (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
        ∀ x₁ : D.J.X,
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W := by
  intro k hk D _ _ harity hQfam S hS _ hrel hcos hsol V _ _ _ M Φ hΦ W _ x₁ htriv hΦ1
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hnd : kNS ≤ n := by omega
  have hns : k₀ + r ≤ n := by omega
  have hrk : r ≤ n + 1 := by omega
  have hfinQ : ∀ x, Finite (D.Q x) := fun x => inferInstance
  have : ∀ x, Group.IsSolvable (D.Q x) := by
    intro x
    obtain ⟨i, ⟨f⟩⟩ := hQfam x
    exact solvable_of_solvable_injective (f := f.toMonoidHom) f.injective
  -- pin `x₁` at a value over `1`
  have hx1 : ({x₁} : Finset D.J.X).card ≤ r := by simpa using hr
  have h1sol : (1 : ∀ x, D.Q x) ∈ (D.J.quotInst D.Q D.π S r).Sol := by
    rw [hsol]
    exact one_mem D.Hbar
  obtain ⟨s, hs, hsπ⟩ := h1sol (Sum.inr ⟨{x₁}, hx1⟩)
  set s1 : D.J.K x₁ := s ⟨x₁, Finset.mem_singleton_self x₁⟩ with hs1
  have hπs1 : D.π x₁ s1 = 1 := congrFun hsπ ⟨x₁, Finset.mem_singleton_self x₁⟩
  set S1 := PinningAux.sliceFamily D.J x₁ s1 S with hS1def
  have hS1 : (D.J.pin x₁ s1).IsCohFamily n S1 := PinningAux.slice_isCoh D.J x₁ s1 hS
  have hsub1 : ∀ U : Finset D.J.X, U.card ≤ n → S1 U ⊆ S U := by
    rintro U hU t ⟨u, hu, rfl, _⟩
    refine hS.restrict_mem _ U (Finset.subset_insert x₁ U) ?_ u hu
    exact (Finset.card_insert_le x₁ U).trans (Nat.succ_le_succ hU)
  have hpin1 : ∀ U : Finset D.J.X, ∀ t ∈ S1 U, ∀ hx : x₁ ∈ U, t ⟨x₁, hx⟩ = s1 := by
    rintro U t ⟨u, _, rfl, hux⟩ _
    exact hux
  have hS1ne : (S1 ∅).Nonempty := by
    have hU : (insert x₁ (∅ : Finset D.J.X)) ⊆ {x₁} := by simp
    have hmem := hS.restrict_mem {x₁} _ hU (hx1.trans hrk) s hs
    exact ⟨_, _, hmem, rfl, rfl⟩
  -- exact lifting for the pinned quotient instance
  let 𝒞 : Instance → Prop := fun I => I.IsCoset ∧ I.Over (familyClass G) ∧ I.Arity r
  have hJbc : (D.J.quotInst D.Q D.π S r).IsCoset := by
    intro d
    cases d with
    | inl c =>
      obtain ⟨H, g, h⟩ : ∃ (H : Subgroup (D.J.Local (D.J.scope c)))
          (g : D.J.Local (D.J.scope c)), S (D.J.scope c) = g • (H : Set _) :=
        ⟨D.Hc c, _, (hrel c).symm.trans (D.rel_eq c)⟩
      exact ⟨_, _, QuotientPush.image_coset
        (QuotientPush.mapHom (J := D.J) D.π (D.J.scope c)) _ H g h⟩
    | inr U =>
      obtain ⟨H, g, h⟩ := hcos U.1 U.2
      exact ⟨_, _, QuotientPush.image_coset (QuotientPush.mapHom (J := D.J) D.π U.1) _ H g h⟩
  have hJbC : 𝒞 (D.J.quotInst D.Q D.π S r) :=
    ⟨hJbc, hQfam, quotInst_arity harity D.Q D.π S⟩
  have hpin𝒞 : ∀ I : Instance, 𝒞 I → ∀ (x : I.X) (a : I.K x), 𝒞 (I.pin x a) :=
    fun I hI x a => ⟨pin_isCoset hI.1 x a, hI.2.1, pin_arity hr hI.2.2 x a⟩
  have hlocal : ∀ T : Finset D.J.X, T.card ≤ r → ∀ t ∈ S1 T,
      ∃ h ∈ D.Hbar, h x₁ = 1 ∧ ∀ x : T, D.π x.1 (t x) = h x.1 := by
    intro T hT t ht
    have hS1D : D.J.IsCohFamily n S1 :=
      { subset_localSol := fun U hU => (hsub1 U hU).trans
          (hS.subset_localSol U (hU.trans (Nat.le_succ n)))
        restrict_mem := hS1.restrict_mem
        exists_extension := hS1.exists_extension
        exists_pinned := fun U₀ hU₀ s₀ hs₀ => by
          obtain ⟨w, hw, hp⟩ := hS1.exists_pinned U₀ hU₀ s₀ hs₀
          exact ⟨w, ⟨hw.support, hw.sum_one, hw.marginal⟩, hp⟩ }
    have himg : (D.J.quotInst D.Q D.π S1 r).IsCohFamily n
        (fun U => D.J.mapLocal (fun x => D.π x) U '' S1 U) :=
      QuotientPush.image_isCohFamily (J := D.J) D.π hS1D r
    have himg' : ((D.J.quotInst D.Q D.π S r).pin x₁ (1 : D.Q x₁)).IsCohFamily n
        (fun U => D.J.mapLocal (fun x => D.π x) U '' S1 U) :=
      { subset_localSol := fun U hU => by
          rintro _ ⟨u, hu, rfl⟩ d h
          cases d with
          | none =>
            have hxU : x₁ ∈ U := h (Finset.mem_singleton_self x₁)
            change D.π x₁ (u ⟨x₁, hxU⟩) = 1
            rw [hpin1 U u hu hxU, hπs1]
          | some d =>
            cases d with
            | inl c =>
              exact ⟨_, hsub1 _ ((harity c).trans (by omega))
                (hS1.restrict_mem U (D.J.scope c) h hU u hu), rfl⟩
            | inr V =>
              exact ⟨_, hsub1 _ (V.2.trans (by omega))
                (hS1.restrict_mem U V.1 h hU u hu), rfl⟩
        restrict_mem := himg.restrict_mem
        exists_extension := himg.exists_extension
        exists_pinned := fun U₀ hU₀ s₀ hs₀ => by
          obtain ⟨w, hw, hp⟩ := himg.exists_pinned U₀ hU₀ s₀ hs₀
          exact ⟨w, ⟨hw.support, hw.sum_one, hw.marginal⟩, hp⟩ }
    have h := thm_2_3_3_family_proved 𝒞 hpin𝒞 k₀ r
      (fun I hI hacc => h₀.2 I hI.1 hI.2.1 hI.2.2 hacc)
      ((D.J.quotInst D.Q D.π S r).pin x₁ (1 : D.Q x₁))
      (hpin𝒞 _ hJbC x₁ (1 : D.Q x₁)) _ (PinningAux.cohFamily_mono _ hns himg') T hT
    obtain ⟨y, hy, hyT⟩ := h ⟨t, ht, rfl⟩
    have hyJb : y ∈ (D.J.quotInst D.Q D.π S r).Sol := fun d => hy (some d)
    have hy1 : y x₁ = (1 : D.Q x₁) := hy none
    rw [hsol] at hyJb
    exact ⟨y, hyJb, hy1, fun x => (congrFun hyT x).symm⟩
  by_contra hc
  obtain ⟨lam, hlam, hlamW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  have hlam0 : ∀ v ∈ W, lam v = 0 := by
    intro v hv
    have h : lam v ∈ W.map lam := ⟨v, hv, rfl⟩
    rwa [hlamW, Submodule.mem_bot] at h
  obtain ⟨Qp, Rr, hQp, hRr, hQR, hsplit⟩ := exists_split p D.Q D.Hbar
  -- the elements of `H̄` with trivial coordinate at `x₁`
  let N : Subgroup (∀ x, D.Q x) := D.Hbar ⊓ (Pi.evalMonoidHom (fun x => D.Q x) x₁).ker
  have hNsplit : ∀ n ∈ N, ∃ a ∈ N, ∃ b ∈ N, n = a * b ∧ (∀ x, a x ∈ Qp x) ∧
      ∀ x, b x ∈ Rr x := by
    rintro m ⟨hm, hm1⟩
    obtain ⟨a, ha, b, hb, e, haQ, hbR⟩ := hsplit m hm
    have h1 : a x₁ * b x₁ = 1 := by
      have h : m x₁ = 1 := hm1
      rwa [e] at h
    have hdisj : Disjoint (Qp x₁) (Rr x₁) := by
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hQp x₁)
      exact Subgroup.disjoint_of_coprime_natCard
        (by rw [hj]; exact Nat.Coprime.pow_left j (hRr x₁).symm)
    have h2 : a x₁ = (b x₁)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h3 : a x₁ = 1 :=
      Subgroup.disjoint_def.mp hdisj (haQ x₁) (h2 ▸ inv_mem (hbR x₁))
    have h4 : b x₁ = 1 := by
      rwa [h3, one_mul] at h1
    exact ⟨a, ⟨ha, h3⟩, b, ⟨hb, h4⟩, e, haQ, hbR⟩
  have hS1c : D.J.IsConsistentFamily n S1 :=
    { subset_localSol := fun U hU => (hsub1 U hU).trans
        (hS.subset_localSol U (hU.trans (Nat.le_succ n)))
      restrict_mem := hS1.restrict_mem
      exists_extension := hS1.exists_extension }
  obtain ⟨w, hw⟩ : ∃ w : D.J.Weights, D.J.IsAffineSol n S1 w := by
    obtain ⟨t, ht⟩ := hS1ne
    obtain ⟨w, hw, _⟩ := hS1.exists_pinned ∅ (by simp) t ht
    exact ⟨w, ⟨hw.support, hw.sum_one, hw.marginal⟩⟩
  have hlocN : ∀ T : Finset D.J.X, T.card ≤ r → ∀ t ∈ S1 T,
      ∃ m ∈ N, ∀ x : T, D.π x.1 (t x) = m x.1 := by
    intro T hT t ht
    obtain ⟨h, hh, hh1, e⟩ := hlocal T hT t ht
    exact ⟨h, ⟨hh, hh1⟩, e⟩
  -- `Qp x` is a Sylow `p`-subgroup of `Q x`, hence isomorphic to the chosen one
  have hQpP : ∀ x, familyClass (fun i => ((P i : Subgroup (G i)))) (Qp x) := by
    intro x
    obtain ⟨i, ⟨f⟩⟩ := hQfam x
    have hd : Disjoint (Qp x) (Rr x) := by
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hQp x)
      exact Subgroup.disjoint_of_coprime_natCard
        (by rw [hj]; exact Nat.Coprime.pow_left j (hRr x).symm)
    have hu : (Qp x : Set (D.Q x)) * (Rr x : Set (D.Q x)) = Set.univ :=
      Set.eq_univ_of_forall fun u => by
        obtain ⟨a, ha, b, hb, e⟩ := hQR x u
        exact ⟨a, ha, b, hb, e.symm⟩
    have hidx : (Qp x).index = Nat.card (Rr x) :=
      (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hd hu).symm.index_eq_card
    have h1 : IsPGroup p ((Qp x).map (f : D.Q x →* G i)) := (hQp x).map _
    have h2 : ¬ p ∣ ((Qp x).map (f : D.Q x →* G i)).index := by
      rw [Subgroup.index_map_equiv, hidx]
      exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp (hRr x).symm
    have : Finite (Sylow p (G i)) := inferInstance
    exact ⟨i, ⟨(f.subgroupMap (Qp x)).trans (Sylow.equiv (h1.toSylow h2) (P i))⟩⟩
  refine hlam (descent_of_width p r kNS _ hNS n (by omega) hnd D harity V M Φ hΦ Qp Rr
    hQp hQpP hRr hQR N inf_le_left hNsplit lam
    (fun h hh v => ?_) (fun h hh _ => hlam0 _ (hΦ1 h hh.2))
    {U : Finset D.J.X // U.card ≤ r} Subtype.val (fun U => U.2) ?_ S1 w hS1c hw
    (fun U => hlocN U.1 U.2) (fun c => hlocN _ (harity c)))
  · have h1 := hlam0 _ (htriv h hh.2 v)
    rwa [map_sub, sub_eq_zero] at h1
  · intro q _ hq
    refine ⟨D.mem_Hbar_of_locally harity S hsol q fun T hT => ?_, ?_⟩
    · obtain ⟨m, hm, _, h⟩ := hq ⟨T, hT⟩
      exact ⟨m, hm.1, h⟩
    · obtain ⟨m, hm, _, h⟩ := hq ⟨{x₁}, hx1⟩
      change q x₁ = 1
      rw [h x₁ (Finset.mem_singleton_self x₁)]
      exact hm.2

theorem lem_3_3_proved (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (_hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.Arity r → (∀ x, familyClass G (D.Q x)) →
        ∀ S : D.J.Family, D.J.IsCohFamily k S → (S ∅).Nonempty →
        (∀ c, D.J.rel c = S (D.J.scope c)) →
        (∀ U : Finset D.J.X, U.card ≤ r →
          ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U))) →
        (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
        ∀ x₁ : D.J.X,
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W := by
  obtain ⟨k₀, h₀⟩ := hsolve r hr
  have P : ∀ i, Sylow p (G i) := fun _ => Classical.arbitrary _
  obtain ⟨kNS, _, hNS⟩ := thm_2_4_1_expectation_proved p
    (fun i => ((P i : Subgroup (G i)))) (fun i => (P i).isPGroup') r hr
  exact ⟨max (k₀ + r) kNS + 1, lem_3_3_bound_proved p G r hr P k₀ kNS h₀ hNS⟩

end CosetCSP
