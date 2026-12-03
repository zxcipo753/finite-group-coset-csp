/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Shifted
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.Fixpoint
import CosetCSP.Proofs.MaltsevClosure

/-!
# The normalizations of Proposition 2.5(2)

First the translation of an instance by an assignment, followed by the restriction of its domains
to subgroups. Then the standard shifted form: for abelian normal subgroups `Z x` of exponent `p`
with exact pinning-lifting for the refined quotient instance, the translate of the instance by a
lift of a quotient solution, restricted to the preimages of the images of the quotient solutions,
is in standard shifted form.
-/

open scoped Pointwise

namespace CosetCSP

namespace Instance

variable (J : Instance)

/-! ## Translation and restriction -/

/-- The instance with domains `H x`, with constraint scopes `scope'`, in which a tuple satisfies a
constraint when its translate by `g` lies in the set of `S` on the scope. -/
@[reducible] noncomputable def shift (g : J.Assignment) (H : ∀ x, Subgroup (J.K x)) (C' : Type)
    [Fintype C'] (scope' : C' → Finset J.X) (S : J.Family) : Instance where
  X := J.X
  fintypeX := J.fintypeX
  decEqX := J.decEqX
  K x := H x
  groupK _ := inferInstance
  fintypeK _ := Fintype.ofFinite _
  decEqK _ := Subtype.instDecidableEq
  C := C'
  scope := scope'
  rel c := {t | (fun v : scope' c => g v.1 * (t v : J.K v.1)) ∈ S (scope' c)}

variable (g : J.Assignment) (H : ∀ x, Subgroup (J.K x))

/-- The tuple of `J` that a tuple of the translated instance stands for. -/
def unshift (U : Finset J.X) (t : ∀ v : U, H v.1) : J.Local U := fun v => g v.1 * (t v).1

theorem unshift_injective (U : Finset J.X) : Function.Injective (J.unshift g H U) :=
  fun _ _ h => funext fun v => Subtype.ext (mul_left_cancel (congrFun h v))

theorem unshift_mul_inv_mul (U : Finset J.X) (a b c : ∀ v : U, H v.1) :
    J.unshift g H U (a * b⁻¹ * c) =
      J.unshift g H U a * (J.unshift g H U b)⁻¹ * J.unshift g H U c := by
  funext v
  change g v.1 * ((a v).1 * (b v).1⁻¹ * (c v).1) =
    g v.1 * (a v).1 * (g v.1 * (b v).1)⁻¹ * (g v.1 * (c v).1)
  group

/-- The translate of a family. -/
def shiftFamily (S : J.Family) : ∀ U : Finset J.X, Set (∀ v : U, H v.1) :=
  fun U => {t | J.unshift g H U t ∈ S U}

variable {J g H} {C' : Type} [Fintype C'] {scope' : C' → Finset J.X} {S : J.Family} {k : ℕ}

/-- Every tuple of the family comes from a tuple of the translated instance. -/
theorem exists_unshift (hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U,
      (g v.1)⁻¹ * u v ∈ H v.1) {U : Finset J.X} (hU : U.card ≤ k) {u : J.Local U}
    (hu : u ∈ S U) : ∃ t : ∀ v : U, H v.1, J.unshift g H U t = u :=
  ⟨fun v => ⟨_, hmem U hU u hu v⟩, funext fun v => mul_inv_cancel_left (g v.1) (u v)⟩

/-- A sum over the tuples of `J` that is supported on the translated tuples. -/
theorem sum_unshift (U : Finset J.X) {_ : Fintype (∀ v : U, H v.1)} (F : J.Local U → ℤ)
    (hF : ∀ u, u ∉ Set.range (J.unshift g H U) → F u = 0) :
    ∑ t : ∀ v : U, H v.1, F (J.unshift g H U t) = ∑ u, F u :=
  Fintype.sum_of_injective (J.unshift g H U) (J.unshift_injective g H U)
    (fun t => F (J.unshift g H U t)) F hF fun _ => rfl

/-- On a consistent family the marginal condition holds for every tuple. -/
theorem marginal_all' {w : J.Weights} (hS : J.IsConsistentFamily k S) (hw : J.IsAffineSol k S w)
    {U W : Finset J.X} (h : W ⊆ U) (hU : U.card ≤ k) (s : J.Local W) :
    (∑ t : J.Local U, if J.restrict h t = s then w U t else 0) = w W s := by
  by_cases hs : s ∈ S W
  · exact hw.marginal U W h hU s hs
  · rw [hw.support W ((Finset.card_le_card h).trans hU) s hs]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with e
    · exact hw.support U hU t fun ht => hs (e ▸ hS.restrict_mem U W h hU t ht)
    · rfl

theorem shiftFamily_isCohFamily (hS : J.IsCohFamily k S)
    (hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U, (g v.1)⁻¹ * u v ∈ H v.1) :
    (J.shift g H C' scope' S).IsCohFamily k (J.shiftFamily g H S) where
  subset_localSol U hU t ht c h := by
    change J.unshift g H (scope' c) ((J.shift g H C' scope' S).restrict h t) ∈ S (scope' c)
    exact hS.restrict_mem U (scope' c) h hU (J.unshift g H U t) ht
  restrict_mem U W h hU t ht := by
    change J.unshift g H W ((J.shift g H C' scope' S).restrict h t) ∈ S W
    exact hS.restrict_mem U W h hU (J.unshift g H U t) ht
  exists_extension U W h hU s hs := by
    obtain ⟨u, hu, e⟩ := hS.exists_extension U W h hU _ hs
    obtain ⟨t, ht⟩ := exists_unshift hmem hU hu
    refine ⟨t, ?_, J.unshift_injective g H W ?_⟩
    · change J.unshift g H U t ∈ S U
      rw [ht]
      exact hu
    · change J.restrict h (J.unshift g H U t) = _
      rw [ht]
      exact e
  exists_pinned U₀ hU₀ s₀ hs₀ := by
    classical
    obtain ⟨w, hw, hp⟩ := hS.exists_pinned U₀ hU₀ _ hs₀
    refine ⟨fun U t => w U (J.unshift g H U t), ⟨?_, ?_, ?_⟩, fun t => ?_⟩
    · intro U hU t ht
      exact hw.support U hU _ ht
    · intro U hU
      rw [← Finset.sum_image (f := w U) (g := J.unshift g H U)
        (fun a _ b _ h => J.unshift_injective g H U h), ← hw.sum_one U hU]
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      refine hw.support U hU u fun h => hu ?_
      obtain ⟨t, ht⟩ := exists_unshift hmem hU h
      exact Finset.mem_image.mpr ⟨t, by simp, ht⟩
    · intro U W h hU s _
      change _ = w W (J.unshift g H W s)
      obtain ⟨u0, hu0⟩ : ∃ u0, u0 = J.unshift g H W s := ⟨_, rfl⟩
      rw [← hu0]
      have hmarg := marginal_all' hS.toIsConsistentFamily hw h hU u0
      rw [← hmarg, ← sum_unshift (J := J) (g := g) (H := H) U
        (fun u => if J.restrict h u = u0 then w U u else 0) (fun u hu => by
          have h0 : w U u = 0 :=
            hw.support U hU u fun hm => hu (exists_unshift hmem hU hm)
          simp only [h0, ite_self])]
      refine Finset.sum_congr (by ext; simp) fun t _ => ?_
      refine if_congr ?_ rfl rfl
      rw [hu0]
      exact ⟨fun e => congrArg (J.unshift g H W) e, fun e => J.unshift_injective g H W e⟩
      exact Fintype.ofFinite _
    · change w U₀ (J.unshift g H U₀ t) = _
      rw [hp]
      exact if_congr (J.unshift_injective g H U₀).eq_iff rfl rfl

theorem shiftFamily_nonempty
    (hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U, (g v.1)⁻¹ * u v ∈ H v.1)
    (hne : (S ∅).Nonempty) : (J.shiftFamily g H S ∅).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨t, ht⟩ := exists_unshift hmem (by simp) hu
  refine ⟨t, ?_⟩
  change J.unshift g H ∅ t ∈ S ∅
  rw [ht]
  exact hu

theorem shiftFamily_maltsev
    (hm : ∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U, a * b⁻¹ * c ∈ S U)
    (U : Finset J.X) (hU : U.card ≤ k) :
    ∀ a ∈ J.shiftFamily g H S U, ∀ b ∈ J.shiftFamily g H S U, ∀ c ∈ J.shiftFamily g H S U,
      a * b⁻¹ * c ∈ J.shiftFamily g H S U := by
  intro a ha b hb c hc
  change J.unshift g H U (a * b⁻¹ * c) ∈ S U
  rw [J.unshift_mul_inv_mul]
  exact hm U hU _ ha _ hb _ hc

/-- The translate of a solution of the translated instance is a solution of `J`, if the scope of
every constraint of `J` is a scope of the translated instance. -/
theorem sol_of_shift_sol (hS : J.IsConsistentFamily k S) (hk : ∀ c, (J.scope c).card ≤ k)
    (hcover : ∀ c : J.C, ∃ c' : C', scope' c' = J.scope c)
    {y : ∀ x : J.X, H x} (hy : y ∈ (J.shift g H C' scope' S).Sol) :
    (fun x => g x * (y x : J.K x)) ∈ J.Sol := by
  intro c
  have key : ∀ U : Finset J.X, (∃ c' : C', scope' c' = U) →
      J.proj U (fun x => g x * (y x : J.K x)) ∈ S U := by
    rintro U ⟨c', rfl⟩
    exact hy c'
  exact hS.subset_localSol (J.scope c) (hk c) (key _ (hcover c)) c (Finset.Subset.refl _)

/-- A solution of `J` whose restrictions lie in the family is the translate of a solution of the
translated instance. -/
theorem shift_sol_of_sol
    (hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U, (g v.1)⁻¹ * u v ∈ H v.1)
    (hk1 : 1 ≤ k) (hk : ∀ c', (scope' c').card ≤ k) {z : J.Assignment}
    (hz : ∀ U : Finset J.X, U.card ≤ k → J.proj U z ∈ S U) :
    ∃ y : ∀ x : J.X, H x, y ∈ (J.shift g H C' scope' S).Sol ∧ ∀ x, z x = g x * (y x : J.K x) := by
  have h1 : ∀ x : J.X, (g x)⁻¹ * z x ∈ H x := fun x =>
    hmem {x} (by simpa using hk1) _ (hz {x} (by simpa using hk1))
      ⟨x, Finset.mem_singleton_self x⟩
  refine ⟨fun x => ⟨_, h1 x⟩, fun c' => ?_, fun x => (mul_inv_cancel_left (g x) (z x)).symm⟩
  change (fun v : scope' c' => g v.1 * ((g v.1)⁻¹ * z v.1)) ∈ S (scope' c')
  have e : (fun v : scope' c' => g v.1 * ((g v.1)⁻¹ * z v.1)) = J.proj (scope' c') z :=
    funext fun v => mul_inv_cancel_left (g v.1) (z v.1)
  rw [e]
  exact hz _ (hk c')

/-- Membership in the translated family, read on an equal set of variables. -/
theorem mem_shiftFamily_iff {U U' : Finset J.X} (hU : U' = U) (hsub : ∀ x ∈ U, x ∈ U')
    (s : ∀ v : U, H v.1) :
    s ∈ J.shiftFamily g H S U ↔
      ∃ t ∈ S U', ∀ x : U, t ⟨x.1, hsub x.1 x.2⟩ = g x.1 * (s x).1 := by
  subst hU
  constructor
  · intro h
    exact ⟨_, h, fun _ => rfl⟩
  · rintro ⟨t, ht, e⟩
    have e' : J.unshift g H U' s = t := funext fun x => (e x).symm
    change J.unshift g H U' s ∈ S U'
    rwa [e']

/-- The converse direction of `shiftFamily_isCohFamily`: the tuples of `J` that the tuples of a
`Coh_k`-family of the translated instance stand for form a `Coh_k`-family of `J`, if every
constraint scope of `J` is a scope of the translated instance. -/
theorem unshift_isCohFamily (hS : J.IsConsistentFamily k S) (hk : ∀ c, (J.scope c).card ≤ k)
    (hcover : ∀ c : J.C, ∃ c' : C', scope' c' = J.scope c)
    {T : (J.shift g H C' scope' S).Family} (hT : (J.shift g H C' scope' S).IsCohFamily k T) :
    J.IsCohFamily k (fun U => J.unshift g H U '' T U) where
  subset_localSol U hU := by
    rintro _ ⟨t, ht, rfl⟩ c h
    have key : ∀ (W : Finset J.X) (hW : W ⊆ U), (∃ c' : C', scope' c' = W) →
        J.restrict hW (J.unshift g H U t) ∈ S W := by
      rintro W hW ⟨c', rfl⟩
      exact hT.subset_localSol U hU ht c' hW
    exact hS.subset_localSol (J.scope c) (hk c) (key _ h (hcover c)) c (Finset.Subset.refl _)
  restrict_mem U W h hU := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hT.restrict_mem U W h hU t ht, rfl⟩
  exists_extension U W h hU := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, e⟩ := hT.exists_extension U W h hU s hs
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    subst e
    rfl
  exists_pinned U₀ hU₀ := by
    rintro _ ⟨s₀, hs₀, rfl⟩
    classical
    obtain ⟨w, hw, hp⟩ := hT.exists_pinned U₀ hU₀ s₀ hs₀
    have hw': ∀ (U : Finset J.X) (P : J.Local U → Prop) [DecidablePred P],
        (∑ u : J.Local U, if P u then
            (∑ t : (J.shift g H C' scope' S).Local U,
              if J.unshift g H U t = u then w U t else 0) else 0) =
          ∑ t : (J.shift g H C' scope' S).Local U,
            if P (J.unshift g H U t) then w U t else 0 := by
      intro U P _
      have e : ∀ u : J.Local U, (if P u then
            (∑ t : (J.shift g H C' scope' S).Local U,
              if J.unshift g H U t = u then w U t else 0) else 0) =
          ∑ t : (J.shift g H C' scope' S).Local U,
            if J.unshift g H U t = u then (if P (J.unshift g H U t) then w U t else 0)
              else 0 := by
        intro u
        split_ifs with hu
        · refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : J.unshift g H U t = u
          · rw [if_pos h, if_pos h, if_pos (h ▸ hu)]
          · rw [if_neg h, if_neg h]
        · refine (Finset.sum_eq_zero fun t _ => ?_).symm
          by_cases h : J.unshift g H U t = u
          · rw [if_pos h, if_neg (h ▸ hu)]
          · rw [if_neg h]
      rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    refine ⟨fun U u => ∑ t : (J.shift g H C' scope' S).Local U,
      if J.unshift g H U t = u then w U t else 0, ⟨?_, ?_, ?_⟩, fun u => ?_⟩
    · intro U hU u hu
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · exact hw.support U hU t fun ht => hu ⟨t, ht, h⟩
      · rfl
    · intro U hU
      have h := hw' U (fun _ => True)
      simp only [if_true] at h
      convert h.trans (show _ = (1 : ℤ) by convert hw.sum_one U hU)
    · intro U W h hU s _
      refine (hw' U (fun u => J.restrict h u = s)).trans ?_
      have e : (∑ t : (J.shift g H C' scope' S).Local U,
            if J.restrict h (J.unshift g H U t) = s then w U t else 0) =
          ∑ v : (J.shift g H C' scope' S).Local W,
            if J.unshift g H W v = s then
              (∑ t : (J.shift g H C' scope' S).Local U,
                if (J.shift g H C' scope' S).restrict h t = v then w U t else 0) else 0 := by
        have e' : ∀ v : (J.shift g H C' scope' S).Local W,
            (if J.unshift g H W v = s then
              (∑ t : (J.shift g H C' scope' S).Local U,
                if (J.shift g H C' scope' S).restrict h t = v then w U t else 0) else 0) =
            ∑ t : (J.shift g H C' scope' S).Local U,
              if (J.shift g H C' scope' S).restrict h t = v then
                (if J.restrict h (J.unshift g H U t) = s then w U t else 0) else 0 := by
          intro v
          split_ifs with hv
          · refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : (J.shift g H C' scope' S).restrict h t = v
            · have : J.restrict h (J.unshift g H U t) = s := by
                rw [← hv, ← ht]
                rfl
              rw [if_pos ht, if_pos ht, if_pos this]
            · rw [if_neg ht, if_neg ht]
          · refine (Finset.sum_eq_zero fun t _ => ?_).symm
            by_cases ht : (J.shift g H C' scope' S).restrict h t = v
            · have : J.restrict h (J.unshift g H U t) ≠ s := by
                intro hc
                refine hv ?_
                rw [← hc, ← ht]
                rfl
              rw [if_pos ht, if_neg this]
            · rw [if_neg ht]
        rw [Finset.sum_congr rfl fun v _ => e' v, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      rw [e]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · convert marginal_all' (J := J.shift g H C' scope' S) hT.toIsConsistentFamily hw h hU v
      · rfl
    · have e : ∀ t : (J.shift g H C' scope' S).Local U₀,
          (if J.unshift g H U₀ t = u then w U₀ t else 0) =
            if t = s₀ then (if u = J.unshift g H U₀ s₀ then (1 : ℤ) else 0) else 0 := by
        intro t
        rw [hp t]
        by_cases ht : t = s₀
        · subst ht
          simp only [if_true, eq_comm]
        · simp [ht]
      change (∑ t : (J.shift g H C' scope' S).Local U₀,
        if J.unshift g H U₀ t = u then w U₀ t else 0) = _
      rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

end Instance

/-! ## Conjugation on an abelian normal subgroup -/

/-- The action of `G ⧸ N` on an abelian normal subgroup `N` by conjugation. -/
noncomputable def conjQuot {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : G ⧸ N →* MulAut N :=
  QuotientGroup.lift N MulAut.conjNormal fun z hz => by
    rw [MonoidHom.mem_ker]
    refine MulEquiv.ext fun w => Subtype.ext ?_
    change z * (w : G) * z⁻¹ = (w : G)
    rw [hN z hz w w.2, mul_inv_cancel_right]

/-! ## The standard shifted form -/

/-- The normalizations of Proposition 2.5(2), for a `Coh_k`-family whose sets are closed under
`a b⁻¹ c`. -/
theorem exists_normalization (p : ℕ) [Fact p.Prime] (J : Instance) (r k : ℕ) (hr : J.Arity r)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (S : J.Family) (hS : J.IsCohFamily k S) (hne : (S ∅).Nonempty)
    (hm : ∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U, a * b⁻¹ * c ∈ S U)
    (Z : ∀ x, Subgroup (J.K x)) [∀ x, (Z x).Normal] [∀ x, Fintype (J.K x ⧸ Z x)]
    [∀ x, DecidableEq (J.K x ⧸ Z x)]
    (hZcomm : ∀ x, ∀ a ∈ Z x, ∀ b ∈ Z x, a * b = b * a) (hZp : ∀ x, ∀ a ∈ Z x, a ^ p = 1)
    (hlift : ∀ T : Finset J.X, T.card ≤ r →
      J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T =
        (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x)) S r).proj T ''
          (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x)) S r).Sol) :
    ∃ (D : ShiftedForm p) (_ : ∀ x, Fintype (D.Q x)) (_ : ∀ x, DecidableEq (D.Q x))
      (S' : D.J.Family) (e : D.J.X ≃ J.X) (κ : ∀ x, D.J.K x →* J.K (e x)) (g : J.Assignment),
      D.J.Arity r ∧ D.J.IsCohFamily k S' ∧ (S' ∅).Nonempty ∧
      (∀ c, D.J.rel c = S' (D.J.scope c)) ∧
      (∀ U : Finset D.J.X, U.card ≤ r → ∃ c, D.J.scope c = U) ∧
      (D.J.quotInst D.Q D.π S' r).Sol = (D.Hbar : Set (∀ x, D.Q x)) ∧
      (∀ y ∈ D.J.Sol, ∃ z ∈ J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      ((∀ z ∈ J.Sol, ∀ U : Finset J.X, U.card ≤ k → J.proj U z ∈ S U) →
        ∀ z ∈ J.Sol, ∃ y ∈ D.J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      (∀ U : Finset D.J.X, U.card ≤ k → ∀ s : D.J.Local U, s ∈ S' U ↔
        ∃ t ∈ S (U.map e.toEmbedding),
          ∀ x : U, t ⟨e x, Finset.mem_map_of_mem e.toEmbedding x.2⟩ = g (e x) * κ x (s x)) ∧
      (∀ T : D.J.Family, D.J.IsCohFamily k T → ∃ T₀ : J.Family, J.IsCohFamily k T₀ ∧
        ∀ U : Finset D.J.X, U.card ≤ k → ∀ s ∈ T U, ∃ t ∈ T₀ (U.map e.toEmbedding),
          ∀ x : U, t ⟨e x, Finset.mem_map_of_mem e.toEmbedding x.2⟩ = g (e x) * κ x (s x)) ∧
      ∀ x : D.J.X, Function.Injective (κ x) ∧ ∃ f : D.Q x →* J.K (e x) ⧸ Z (e x),
        Function.Injective f ∧
        (∀ y, QuotientGroup.mk' (Z (e x)) (κ x y) = f (D.π x y)) ∧
        ((κ x).comp (D.ι x)).range = Z (e x) ∧
        ∀ q : J.K (e x) ⧸ Z (e x),
          q ∈ f.range ↔ ∃ t ∈ S {e x},
            QuotientGroup.mk' (Z (e x)) (t ⟨e x, Finset.mem_singleton_self (e x)⟩) =
              QuotientGroup.mk' (Z (e x)) (g (e x)) * q := by
  classical
  obtain ⟨Sb, hlift', hSbc⟩ : ∃ Sb : Set (∀ x, J.K x ⧸ Z x),
      (∀ T : Finset J.X, T.card ≤ r →
        J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T =
          (fun (y : ∀ x, J.K x ⧸ Z x) (v : T) => y v.1) '' Sb) ∧
      (∀ y : ∀ x, J.K x ⧸ Z x, y ∈ Sb ↔
        (∀ c : J.C, (fun v : J.scope c => y v.1) ∈
          J.mapLocal (fun x => QuotientGroup.mk' (Z x)) (J.scope c) '' S (J.scope c)) ∧
        ∀ V : {U : Finset J.X // U.card ≤ r}, (fun v : V.1 => y v.1) ∈
          J.mapLocal (fun x => QuotientGroup.mk' (Z x)) V.1 '' S V.1) :=
    ⟨(J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x)) S r).Sol, hlift,
      fun y => ⟨fun h => ⟨fun c => h (Sum.inl c), fun V => h (Sum.inr V)⟩, fun h d => by
        cases d with
        | inl d => exact h.1 d
        | inr V => exact h.2 V⟩⟩
  -- a quotient solution and a lift of it
  have hSolne : Sb.Nonempty := by
    have h1 : (J.mapLocal (fun x => QuotientGroup.mk' (Z x)) ∅ '' S ∅).Nonempty := hne.image _
    rw [hlift' ∅ (by simp)] at h1
    exact h1.of_image
  obtain ⟨gbar, hgbar⟩ := hSolne
  choose g hg using fun x => QuotientGroup.mk'_surjective (Z x) (gbar x)
  -- the quotient solutions form a coset
  have hSolm : ∀ a ∈ Sb, ∀ b ∈ Sb, ∀ c ∈ Sb, a * b⁻¹ * c ∈ Sb := by
    intro a ha b hb c hc
    have key : ∀ T : Finset J.X, T.card ≤ k →
        (fun v : T => a v.1) ∈ J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T →
        (fun v : T => b v.1) ∈ J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T →
        (fun v : T => c v.1) ∈ J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T →
        (fun v : T => (a * b⁻¹ * c) v.1) ∈
          J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T := by
      rintro T hT ⟨u₁, h₁, e₁⟩ ⟨u₂, h₂, e₂⟩ ⟨u₃, h₃, e₃⟩
      refine ⟨_, hm T hT u₁ h₁ u₂ h₂ u₃ h₃, funext fun v => ?_⟩
      change QuotientGroup.mk' (Z v.1) (u₁ v * (u₂ v)⁻¹ * u₃ v) = a v.1 * (b v.1)⁻¹ * c v.1
      rw [map_mul, map_mul, map_inv]
      exact congrArg₂ (· * ·)
        (congrArg₂ (fun s t => s * t⁻¹) (congrFun e₁ v) (congrFun e₂ v)) (congrFun e₃ v)
    rw [hSbc] at ha hb hc ⊢
    exact ⟨fun d => key _ ((hr d).trans hrk) (ha.1 d) (hb.1 d) (hc.1 d),
      fun V => key _ (V.2.trans hrk) (ha.2 V) (hb.2 V) (hc.2 V)⟩
  let M : Subgroup (∀ x, J.K x ⧸ Z x) :=
    { carrier := {m | gbar * m ∈ Sb}
      one_mem' := by
        change gbar * 1 ∈ Sb
        rw [mul_one]
        exact hgbar
      mul_mem' := fun {a b} ha hb => by
        have h := hSolm _ ha _ hgbar _ hb
        have e : gbar * a * gbar⁻¹ * (gbar * b) = gbar * (a * b) := by group
        rw [e] at h
        exact h
      inv_mem' := fun {a} ha => by
        have h := hSolm _ hgbar _ ha _ hgbar
        have e : gbar * (gbar * a)⁻¹ * gbar = gbar * a⁻¹ := by group
        rw [e] at h
        exact h }
  -- exact lifting, in terms of the subgroup `M`
  have hP : ∀ T : Finset J.X, T.card ≤ r → ∀ s : ∀ v : T, J.K v.1 ⧸ Z v.1,
      s ∈ J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T ↔
        ∃ m ∈ M, ∀ v : T, s v = gbar v.1 * m v.1 := by
    intro T hT s
    rw [hlift' T hT]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨gbar⁻¹ * y, ?_, fun v => ?_⟩
      · change gbar * (gbar⁻¹ * y) ∈ Sb
        rw [mul_inv_cancel_left]
        exact hy
      · exact (mul_inv_cancel_left (gbar v.1) (y v.1)).symm
    · rintro ⟨m, hmM, h⟩
      exact ⟨_, hmM, funext fun v => (h v).symm⟩
  let Q : ∀ x, Subgroup (J.K x ⧸ Z x) := fun x =>
    M.map (Pi.evalMonoidHom (fun x => J.K x ⧸ Z x) x)
  let Kp : ∀ x, Subgroup (J.K x) := fun x => (Q x).comap (QuotientGroup.mk' (Z x))
  have hmem : ∀ U : Finset J.X, U.card ≤ k → ∀ u ∈ S U, ∀ v : U, (g v.1)⁻¹ * u v ∈ Kp v.1 := by
    intro U hU u hu v
    have hsub : ({v.1} : Finset J.X) ⊆ U := by simp
    have h1 := hS.restrict_mem U {v.1} hsub hU u hu
    obtain ⟨m, hmM, h⟩ := (hP {v.1} (by simpa using hr1) _).mp ⟨_, h1, rfl⟩
    have h2 : QuotientGroup.mk' (Z v.1) (u v) = gbar v.1 * m v.1 :=
      h ⟨v.1, Finset.mem_singleton_self v.1⟩
    refine ⟨m, hmM, ?_⟩
    change m v.1 = QuotientGroup.mk' (Z v.1) ((g v.1)⁻¹ * u v)
    rw [map_mul, map_inv, hg, h2, inv_mul_cancel_left]
  let C' : Type := J.C ⊕ {U : Finset J.X // U.card ≤ r}
  let scope' : C' → Finset J.X := Sum.elim J.scope Subtype.val
  have hscope : ∀ c : C', (scope' c).card ≤ r := by
    rintro (c | U)
    · exact hr c
    · exact U.2
  set J' := J.shift g Kp C' scope' S with hJ'
  set S' := J.shiftFamily g Kp S with hS'def
  have hS' : J'.IsCohFamily k S' := Instance.shiftFamily_isCohFamily hS hmem
  -- translated tuples and their images in the quotient
  have himg : ∀ (T : Finset J.X), T.card ≤ r → ∀ q : ∀ v : T, J.K v.1 ⧸ Z v.1,
      (∃ m ∈ M, ∀ v : T, q v = m v.1) →
        ∃ t : ∀ v : T, Kp v.1, J.unshift g Kp T t ∈ S T ∧
          ∀ v : T, QuotientGroup.mk' (Z v.1) (t v).1 = q v := by
    rintro T hT q ⟨m, hmM, hq⟩
    obtain ⟨u, hu, e⟩ := (hP T hT (fun v => gbar v.1 * m v.1)).mpr ⟨m, hmM, fun _ => rfl⟩
    obtain ⟨t, ht⟩ := Instance.exists_unshift hmem (hT.trans hrk) hu
    refine ⟨t, by rw [ht]; exact hu, fun v => ?_⟩
    have h1 : g v.1 * (t v).1 = u v := congrFun ht v
    have h2 : QuotientGroup.mk' (Z v.1) (u v) = gbar v.1 * m v.1 := congrFun e v
    rw [← h1, map_mul, hg] at h2
    rw [hq v]
    exact mul_left_cancel h2
  have hofimg : ∀ (T : Finset J.X), T.card ≤ r → ∀ t : ∀ v : T, Kp v.1,
      J.unshift g Kp T t ∈ S T →
        ∃ m ∈ M, ∀ v : T, QuotientGroup.mk' (Z v.1) (t v).1 = m v.1 := by
    intro T hT t ht
    obtain ⟨m, hmM, h⟩ := (hP T hT _).mp ⟨_, ht, rfl⟩
    refine ⟨m, hmM, fun v => ?_⟩
    have h1 : QuotientGroup.mk' (Z v.1) (g v.1 * (t v).1) = gbar v.1 * m v.1 := h v
    rw [map_mul, hg] at h1
    exact mul_left_cancel h1
  -- the constraints of the translated instance
  have hrelm : ∀ c : C', ∀ a ∈ J'.rel c, ∀ b ∈ J'.rel c, ∀ d ∈ J'.rel c,
      a * b⁻¹ * d ∈ J'.rel c := fun c =>
    Instance.shiftFamily_maltsev hm (scope' c) ((hscope c).trans hrk)
  have hzero : ∀ c : C', ∃ t ∈ J'.rel c, ∀ v : scope' c,
      QuotientGroup.mk' (Z v.1) (t v).1 = 1 := by
    intro c
    obtain ⟨t, ht, h⟩ := himg (scope' c) (hscope c) 1 ⟨1, M.one_mem, fun _ => rfl⟩
    exact ⟨t, ht, h⟩
  choose t0 ht0 ht01 using hzero
  have ht0Z : ∀ (c : C') (v : scope' c), (t0 c v).1 ∈ Z v.1 := fun c v =>
    (QuotientGroup.eq_one_iff _).mp (ht01 c v)
  letI : ∀ x, CommGroup (Z x) := fun x =>
    { (inferInstance : Group (Z x)) with
      mul_comm := fun a b => Subtype.ext (hZcomm x a a.2 b b.2) }
  have hZ1 : ∀ x, ∀ z : J.K x, z ∈ Z x → QuotientGroup.mk' (Z x) z = 1 := fun x z hz =>
    (QuotientGroup.eq_one_iff z).mpr hz
  have hιmem : ∀ x (z : Z x), (z : J.K x) ∈ Kp x := by
    intro x z
    change QuotientGroup.mk' (Z x) (z : J.K x) ∈ Q x
    rw [hZ1 x z z.2]
    exact one_mem _
  let D : ShiftedForm p :=
    { J := J'
      Q := fun x => Q x
      groupQ := fun x => (Q x).toGroup
      π := fun x => (QuotientGroup.mk' (Z x)).subgroupComap (Q x)
      π_surjective := fun x =>
        MonoidHom.subgroupComap_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective _)
      A := fun x => Additive (Z x)
      addCommGroupA := fun x => inferInstance
      moduleA := fun x => AddCommGroup.zmodModule fun a =>
        show Additive.ofMul (a.toMul ^ p) = 0 from
          congrArg Additive.ofMul (Subtype.ext (hZp x _ a.toMul.2))
      actionA := fun x =>
        { smul := fun q a => Additive.ofMul (conjQuot (Z x) (hZcomm x) q.1 a.toMul)
          one_smul := fun a => by
            change Additive.ofMul (conjQuot (Z x) (hZcomm x) 1 a.toMul) = a
            rw [map_one]
            rfl
          mul_smul := fun q q' a => by
            change Additive.ofMul (conjQuot (Z x) (hZcomm x) (q.1 * q'.1) a.toMul) =
              Additive.ofMul (conjQuot (Z x) (hZcomm x) q.1
                (conjQuot (Z x) (hZcomm x) q'.1 a.toMul))
            rw [map_mul]
            rfl
          smul_zero := fun q => by
            change Additive.ofMul (conjQuot (Z x) (hZcomm x) q.1 1) = Additive.ofMul 1
            rw [map_one]
          smul_add := fun q a b => by
            change Additive.ofMul (conjQuot (Z x) (hZcomm x) q.1 (a.toMul * b.toMul)) =
              Additive.ofMul (conjQuot (Z x) (hZcomm x) q.1 a.toMul *
                conjQuot (Z x) (hZcomm x) q.1 b.toMul)
            rw [map_mul] }
      ι := fun x => MonoidHom.mk'
        (fun a => (⟨(a.toAdd.toMul : J.K x), hιmem x a.toAdd.toMul⟩ : Kp x))
        fun _ _ => rfl
      ι_injective := fun x a b h => by
        have h1 : (a.toAdd.toMul : J.K x) = (b.toAdd.toMul : J.K x) :=
          congrArg (fun z : Kp x => (z : J.K x)) h
        exact Subtype.ext h1
      range_ι := fun x => by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          exact Subtype.ext (hZ1 x _ a.toAdd.toMul.2)
        · intro h
          have h1 : QuotientGroup.mk' (Z x) (y : J.K x) = 1 :=
            congrArg (fun z : Q x => (z : J.K x ⧸ Z x)) h
          have h2 : (y : J.K x) ∈ Z x := (QuotientGroup.eq_one_iff _).mp h1
          exact ⟨Multiplicative.ofAdd (Additive.ofMul ⟨_, h2⟩), Subtype.ext rfl⟩
      ι_smul := fun x y a => Subtype.ext rfl
      Hc := fun c =>
        { carrier := {h | t0 c * h ∈ J'.rel c}
          one_mem' := by
            change t0 c * 1 ∈ J'.rel c
            rw [mul_one]
            exact ht0 c
          mul_mem' := fun {a b} ha hb => by
            have h := hrelm c _ ha _ (ht0 c) _ hb
            have e : t0 c * a * (t0 c)⁻¹ * (t0 c * b) = t0 c * (a * b) := by group
            rw [e] at h
            exact h
          inv_mem' := fun {a} ha => by
            have h := hrelm c _ (ht0 c) _ ha _ (ht0 c)
            have e : t0 c * (t0 c * a)⁻¹ * t0 c = t0 c * a⁻¹ := by group
            rw [e] at h
            exact h }
      zstar := fun c v => Additive.ofMul ⟨(t0 c v).1, ht0Z c v⟩
      rel_eq := fun c => by
        refine Set.ext fun t => ?_
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        change t ∈ J'.rel c ↔ t0 c * ((t0 c)⁻¹ * t) ∈ J'.rel c
        rw [mul_inv_cancel_left]
      Hbar := M.comap (MonoidHom.pi fun x =>
        (Q x).subtype.comp (Pi.evalMonoidHom (fun x => Q x) x))
      Hbar_surjective := fun x q => by
        obtain ⟨m, hmM, e⟩ := q.2
        exact ⟨⟨fun y => ⟨m y, m, hmM, rfl⟩, hmM⟩, Subtype.ext e⟩
      proj_Hc := fun c => by
        refine Set.ext fun s => ?_
        constructor
        · rintro ⟨h, hh, rfl⟩
          obtain ⟨m, hmM, e⟩ := hofimg (scope' c) (hscope c) (t0 c * h) hh
          refine ⟨fun y => ⟨m y, m, hmM, rfl⟩, hmM, funext fun v => Subtype.ext ?_⟩
          have h1 := e v
          change QuotientGroup.mk' (Z v.1) ((t0 c v).1 * (h v).1) = m v.1 at h1
          rw [map_mul, ht01, one_mul] at h1
          exact h1.symm
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨t, ht, e⟩ := himg (scope' c) (hscope c) (fun v => (y v.1).1)
            ⟨_, hy, fun _ => rfl⟩
          refine ⟨(t0 c)⁻¹ * t, ?_, funext fun v => Subtype.ext ?_⟩
          · change t0 c * ((t0 c)⁻¹ * t) ∈ J'.rel c
            rw [mul_inv_cancel_left]
            exact ht
          · change QuotientGroup.mk' (Z v.1) (((t0 c v).1)⁻¹ * (t v).1) = (y v.1).1
            rw [map_mul, map_inv, ht01, inv_one, one_mul]
            exact e v
      sol_mem := fun y hy => by
        change gbar * (fun x => QuotientGroup.mk' (Z x) (y x).1) ∈ Sb
        have key : ∀ c : C', J.mapLocal (fun x => QuotientGroup.mk' (Z x)) (scope' c)
              (J.unshift g Kp (scope' c) (J'.proj (scope' c) y)) =
            fun v => gbar v.1 * QuotientGroup.mk' (Z v.1) (y v.1).1 := fun c =>
          funext fun v => by
            change QuotientGroup.mk' (Z v.1) (g v.1 * (y v.1).1) = _
            rw [map_mul, hg]
        rw [hSbc]
        exact ⟨fun d => ⟨_, hy (Sum.inl d), key (Sum.inl d)⟩,
          fun V => ⟨_, hy (Sum.inr V), key (Sum.inr V)⟩⟩ }
  refine ⟨D, fun x => (inferInstance : Fintype (Q x)), fun x => (inferInstance : DecidableEq (Q x)),
    S', Equiv.refl _, fun x => (Kp x).subtype, g, hscope, hS',
    Instance.shiftFamily_nonempty hmem hne, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    exact ⟨Sum.inr ⟨U, hU⟩, rfl⟩
  · -- the refined quotient instance of the translated family
    refine Set.ext fun h => ?_
    have hiff : ∀ T : Finset J.X, T.card ≤ r →
        ((fun v : T => (h : ∀ x, Q x) v.1) ∈ D.J.mapLocal (fun x => D.π x) T '' S' T ↔
          (fun v : T => gbar v.1 * ((h : ∀ x, Q x) v.1).1) ∈
            J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' S T) := by
      intro T hT
      constructor
      · rintro ⟨t, ht, e⟩
        refine ⟨_, ht, funext fun v => ?_⟩
        have h1 : QuotientGroup.mk' (Z v.1) (t v).1 = ((h : ∀ x, Q x) v.1).1 :=
          congrArg (fun z : Q v.1 => (z : J.K v.1 ⧸ Z v.1)) (congrFun e v)
        change QuotientGroup.mk' (Z v.1) (g v.1 * (t v).1) = _
        rw [map_mul, hg, h1]
      · intro h1
        obtain ⟨m, hmM, e⟩ := (hP T hT _).mp h1
        obtain ⟨t, ht, e'⟩ := himg T hT (fun v => ((h : ∀ x, Q x) v.1).1)
          ⟨m, hmM, fun v => mul_left_cancel (e v)⟩
        exact ⟨t, ht, funext fun v => Subtype.ext (e' v)⟩
    constructor
    · intro hh
      change gbar * (fun x : J.X => (show Q x from h x).1) ∈ Sb
      rw [hSbc]
      exact ⟨fun d => (hiff _ (hr d)).mp (hh (Sum.inr ⟨J.scope d, hr d⟩)),
        fun V => (hiff _ V.2).mp (hh (Sum.inr V))⟩
    · intro hh d
      have key : ∀ T : Finset J.X, T.card ≤ r →
          (fun v : T => (h : ∀ x, Q x) v.1) ∈ D.J.mapLocal (fun x => D.π x) T '' S' T :=
        fun T hT => (hiff T hT).mpr ((hP T hT _).mpr ⟨_, hh, fun _ => rfl⟩)
      cases d with
      | inl d => exact key _ (hscope d)
      | inr V => exact key _ V.2
  · intro y hy
    exact ⟨_, Instance.sol_of_shift_sol hS.toIsConsistentFamily (fun c => (hr c).trans hrk)
      (fun c => ⟨Sum.inl c, rfl⟩) hy, fun _ => rfl⟩
  · intro hsound z hz
    exact Instance.shift_sol_of_sol hmem (hr1.trans hrk) (fun c => (hscope c).trans hrk)
      (hsound z hz)
  · intro U _ s
    have hmap : U.map (Equiv.refl J.X).toEmbedding = U := by
      rw [Equiv.refl_toEmbedding]
      exact Finset.map_refl
    exact Instance.mem_shiftFamily_iff (J := J) (g := g) (H := Kp) (S := S) hmap
      (fun x hx => Finset.mem_map_of_mem (Equiv.refl J.X).toEmbedding hx) s
  · intro T hT
    refine ⟨fun U => J.unshift g Kp U '' T U,
      Instance.unshift_isCohFamily (J := J) (g := g) (H := Kp) (S := S) hS.toIsConsistentFamily
        (fun c => (hr c).trans hrk) (fun c => ⟨Sum.inl c, rfl⟩) hT, fun U _ s hs => ?_⟩
    have hmap : U.map (Equiv.refl J.X).toEmbedding = U := by
      rw [Equiv.refl_toEmbedding]
      exact Finset.map_refl
    have key : ∀ U' : Finset J.X, U' = U → ∀ hsub : ∀ x ∈ U, x ∈ U',
        ∃ t ∈ J.unshift g Kp U' '' T U',
          ∀ x : U, t ⟨x.1, hsub x.1 x.2⟩ = g x.1 * (s x).1 := by
      intro U' hU'
      subst hU'
      exact fun _ => ⟨_, ⟨s, hs, rfl⟩, fun _ => rfl⟩
    exact key _ hmap fun x hx => Finset.mem_map_of_mem (Equiv.refl J.X).toEmbedding hx
  · intro x
    refine ⟨Subtype.val_injective, (Q x).subtype, Subtype.val_injective, fun _ => rfl, ?_,
      fun (q : J.K x ⧸ Z x) => ?_⟩
    · refine Subgroup.ext fun z => ?_
      constructor
      · rintro ⟨a, rfl⟩
        exact a.toAdd.toMul.2
      · intro hz
        exact ⟨Multiplicative.ofAdd (Additive.ofMul ⟨z, hz⟩), rfl⟩
    · have hx : ({x} : Finset J.X).card ≤ r := by simpa using hr1
      change q ∈ (Q x).subtype.range ↔ ∃ t ∈ S {x},
        QuotientGroup.mk' (Z x) (t ⟨x, Finset.mem_singleton_self x⟩) =
          QuotientGroup.mk' (Z x) (g x) * q
      rw [Subgroup.range_subtype, hg x]
      constructor
      · rintro ⟨m, hmM, rfl⟩
        obtain ⟨u, hu, e⟩ := (hP {x} hx (fun v => gbar v.1 * m v.1)).mpr
          ⟨m, hmM, fun _ => rfl⟩
        exact ⟨u, hu, congrFun e ⟨x, Finset.mem_singleton_self x⟩⟩
      · rintro ⟨t, ht, e⟩
        obtain ⟨m, hmM, h⟩ := (hP {x} hx _).mp ⟨t, ht, rfl⟩
        have h1 : QuotientGroup.mk' (Z x) (t ⟨x, Finset.mem_singleton_self x⟩) =
            gbar x * m x := h ⟨x, Finset.mem_singleton_self x⟩
        exact ⟨m, hmM, mul_left_cancel (h1.symm.trans e)⟩

/-- Proposition 2.5(2), the normalizations. -/
theorem prop_2_5_2_normalization_proved (p : ℕ) [Fact p.Prime] (J : Instance) (hJ : J.IsCoset)
    (r k : ℕ) (hr : J.Arity r) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hacc : J.Accepts k)
    (Z : ∀ x, Subgroup (J.K x)) [∀ x, (Z x).Normal] [∀ x, Fintype (J.K x ⧸ Z x)]
    [∀ x, DecidableEq (J.K x ⧸ Z x)]
    (hZcomm : ∀ x, ∀ a ∈ Z x, ∀ b ∈ Z x, a * b = b * a) (hZp : ∀ x, ∀ a ∈ Z x, a ^ p = 1)
    (hlift : ∀ T : Finset J.X, T.card ≤ r →
      J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' J.cohFixpoint k T =
        (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).proj T ''
          (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).Sol) :
    ∃ (D : ShiftedForm p) (_ : ∀ x, Fintype (D.Q x)) (_ : ∀ x, DecidableEq (D.Q x))
      (S : D.J.Family) (e : D.J.X ≃ J.X) (κ : ∀ x, D.J.K x →* J.K (e x)) (g : J.Assignment),
      D.J.Arity r ∧ D.J.IsCohFamily k S ∧
      (∀ U : Finset D.J.X, U.card ≤ k → D.J.cohFixpoint k U = S U) ∧ (S ∅).Nonempty ∧
      (∀ c, D.J.rel c = S (D.J.scope c)) ∧
      (∀ U : Finset D.J.X, U.card ≤ r → ∃ c, D.J.scope c = U) ∧
      (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) ∧
      (D.J.Sol.Nonempty ↔ J.Sol.Nonempty) ∧
      (∀ y ∈ D.J.Sol, ∃ z ∈ J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      (∀ z ∈ J.Sol, ∃ y ∈ D.J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      (∀ U : Finset D.J.X, U.card ≤ k → ∀ s : D.J.Local U, s ∈ S U ↔
        ∃ t ∈ J.cohFixpoint k (U.map e.toEmbedding),
          ∀ x : U, t ⟨e x, Finset.mem_map_of_mem e.toEmbedding x.2⟩ = g (e x) * κ x (s x)) ∧
      ∀ x : D.J.X, Function.Injective (κ x) ∧ ∃ f : D.Q x →* J.K (e x) ⧸ Z (e x),
        Function.Injective f ∧
        (∀ y, QuotientGroup.mk' (Z (e x)) (κ x y) = f (D.π x y)) ∧
        ((κ x).comp (D.ι x)).range = Z (e x) ∧
        ∀ q : J.K (e x) ⧸ Z (e x),
          q ∈ f.range ↔ ∃ t ∈ J.cohFixpoint k {e x},
            QuotientGroup.mk' (Z (e x)) (t ⟨e x, Finset.mem_singleton_self (e x)⟩) =
              QuotientGroup.mk' (Z (e x)) (g (e x)) * q := by
  obtain ⟨D, i1, i2, S, e, κ, g, h1, h2, h3, h4, h5, h6, hfrom, hto, hmemS, hback, hx⟩ :=
    exists_normalization p J r k hr hr1 hrk (J.cohFixpoint k)
      (def_2_2_fixpoint_isCohFamily_proved J k) hacc
      (fun U hU a ha b hb c hc => MaltsevClosure.cohFixpoint_maltsev hJ k U hU ha hb hc)
      Z hZcomm hZp hlift
  have hto' := hto fun z hz U hU => def_2_2_sound_fixpoint_proved J k z hz U hU
  have hfix : ∀ U : Finset D.J.X, U.card ≤ k → D.J.cohFixpoint k U = S U := by
    intro U hU
    refine Set.ext fun s => ⟨?_, fun hs => ⟨hU, S, h2, hs⟩⟩
    rintro ⟨-, T, hT, hs⟩
    obtain ⟨T₀, hT₀, h⟩ := hback T hT
    obtain ⟨t, ht, ht'⟩ := h U hU s hs
    exact (hmemS U hU s).mpr ⟨t, ⟨(Finset.card_map _).trans_le hU, T₀, hT₀, ht⟩, ht'⟩
  refine ⟨D, i1, i2, S, e, κ, g, h1, h2, hfix, h3, h4, h5, h6, ⟨?_, ?_⟩, hfrom, hto', hmemS,
    hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := hfrom y hy
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, _⟩ := hto' z hz
    exact ⟨y, hy⟩

end CosetCSP
