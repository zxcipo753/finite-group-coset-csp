/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PowerProducts

/-!
# Coset constraint systems over finite `p`-groups

For `p`-groups of bounded order and bounded arity, either the constant `1` follows from the
constraints on boundedly many variables, or there is a map from all assignments to solutions which
changes local functions only by local consequences of the constraints. The proof is an induction
along central subgroups of exponent `p`.
-/

namespace CosetCSP

universe u v w

section Tame

variable {X : Type*} {p : ℕ} [Fact p.Prime] {K : X → Type*} [∀ x, Group (K x)]
  {ι : Type*} {r : ℕ}

/-- `π` changes local functions only by local consequences of the constraints. -/
def Tame (p : ℕ) [Fact p.Prime] (T : CosetSystem K ι r) (π : (∀ x, K x) → ∀ x, K x)
    (δ κ : ℕ → ℕ) : Prop :=
  ∀ s, ∀ f ∈ Loc p K s, f ∘ π ∈ Loc p K (δ s) ∧ f ∘ π - f ∈ Der p T (κ s)

/-- It is enough to check functions of at most `s` variables. -/
theorem Tame.of_dependsOn {T : CosetSystem K ι r} {π : (∀ x, K x) → ∀ x, K x} {δ κ : ℕ → ℕ}
    (h : ∀ (s : ℕ) (U : Finset X), U.card ≤ s → ∀ f : (∀ x, K x) → ZMod p,
      DependsOn f (U : Set X) → f ∘ π ∈ Loc p K (δ s) ∧ f ∘ π - f ∈ Der p T (κ s)) :
    Tame p T π δ κ := by
  intro s f hf
  unfold Loc at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, hd⟩ := hf
    exact h s U hU f hd
  | zero =>
    have e : (0 : (∀ x, K x) → ZMod p) ∘ π = 0 := rfl
    rw [e, sub_self]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add f g _ _ ihf ihg =>
    have e : (f + g) ∘ π = f ∘ π + g ∘ π := rfl
    rw [e]
    refine ⟨Submodule.add_mem _ ihf.1 ihg.1, ?_⟩
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ ihf.2 ihg.2
  | smul c f _ ih =>
    have e : (c • f) ∘ π = c • (f ∘ π) := rfl
    rw [e, ← smul_sub]
    exact ⟨Submodule.smul_mem _ c ih.1, Submodule.smul_mem _ c ih.2⟩

theorem Tame.comp {T : CosetSystem K ι r} {ρ τ : (∀ x, K x) → ∀ x, K x}
    {δ₁ κ₁ δ₂ κ₂ : ℕ → ℕ} (hρ : Tame p T ρ δ₁ κ₁) (hτ : Tame p T τ δ₂ κ₂) :
    Tame p T (ρ ∘ τ) (fun s => δ₂ (δ₁ s)) (fun s => κ₂ (δ₁ s) + κ₁ s) := by
  intro s f hf
  have h1 := hρ s f hf
  have h2 := hτ (δ₁ s) _ h1.1
  refine ⟨h2.1, ?_⟩
  have e : f ∘ (ρ ∘ τ) - f = ((f ∘ ρ) ∘ τ - f ∘ ρ) + (f ∘ ρ - f) := by
    rw [sub_add_sub_cancel]
    rfl
  rw [e]
  exact Submodule.add_mem _ (der_mono (Nat.le_add_right _ _) h2.2)
    (der_mono (Nat.le_add_left _ _) h1.2)

theorem Tame.id (T : CosetSystem K ι r) : Tame p T _root_.id (fun s => s) (fun _ => 0) :=
  fun s f hf => ⟨hf, by
    have e : f ∘ _root_.id - f = 0 := sub_self f
    rw [e]
    exact Submodule.zero_mem _⟩

end Tame

section Translate

variable {X : Type*} [DecidableEq X] {p : ℕ} [Fact p.Prime] {K : X → Type*} [∀ x, Group (K x)]
  [∀ x, Finite (K x)] {ι : Type*} {r : ℕ} {T : CosetSystem K ι r} {β : Type*}

/-- Translating by a product of powers whose exponents are local consequences of the constraints
is tame. -/
theorem tame_translate {d k L : ℕ} (hK : ∀ x, ∃ e ≤ L, Nat.card (K x) = p ^ e)
    (h : β → ∀ x, K x) (α : β → (∀ x, K x) → ZMod p) (hα : ∀ i, α i ∈ Loc p K d)
    (hαD : ∀ i, α i ∈ Der p T k) (l : List β) :
    Tame p T (fun σ => σ * powProd h α l σ)
      (fun s => s * (p ^ L * ((p - 1) * d)) + s)
      (fun s => k + (p - 1) * d + p ^ L * ((p - 1) * d) + s * (p ^ L * ((p - 1) * d)) + s) := by
  classical
  apply Tame.of_dependsOn
  intro s U hU f hf
  have hp : p.Prime := Fact.out
  set b := p ^ L * ((p - 1) * d) with hb
  have : ∀ x, Fintype (K x) := fun x => Fintype.ofFinite (K x)
  -- the value of the product at `x`
  have happly : ∀ σ x, powProd h α l σ x = powProd (fun i => h i x) α l σ := by
    intro σ x
    unfold powProd
    change (Pi.evalMonoidHom K x) (l.map fun i => h i ^ (α i σ).val).prod = _
    rw [map_list_prod, List.map_map]
    rfl
  let I : (∀ y : U, K y) → U → (∀ x, K x) → ZMod p := fun a y σ =>
    if powProd (fun i => h i y) α l σ = a y then 1 else 0
  let J : (∀ y : U, K y) → U → (∀ x, K x) → ZMod p := fun a y _ => if (1 : K y) = a y then 1 else 0
  let ext : (∀ y : U, K y) → ∀ x, K x := fun a x => if hx : x ∈ U then a ⟨x, hx⟩ else 1
  let F : (∀ y : U, K y) → (∀ x, K x) → ZMod p := fun a σ => f (σ * ext a)
  have hF : ∀ a, F a ∈ Loc p K s := by
    intro a
    refine mem_loc_of_dependsOn U hU fun σ τ hστ => hf fun x hx => ?_
    simp only [Pi.mul_apply, hστ x hx]
  have hI : ∀ a y, I a y ∈ Loc p K b := by
    intro a y
    obtain ⟨e, he, hcard⟩ := hK y
    exact loc_mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos he))
      (indicator_powProd_mem_loc (fun i => h i y) α hcard hα l (a y))
  have hJ : ∀ a y, J a y ∈ Loc p K b := fun a y => const_mem_loc _ _
  have hIJ : ∀ a y, I a y - J a y ∈ Der p T (k + (p - 1) * d + b) := by
    intro a y
    obtain ⟨e, he, hcard⟩ := hK y
    exact der_mono (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos he)) _)
      (indicator_powProd_sub_mem_der (fun i => h i y) α hcard hα hαD l (a y))
  have hsum : ∀ (c : ∀ y : U, K y) (σ : ∀ x, K x),
      ∑ a : (∀ y : U, K y), (∏ y : U, if c y = a y then (1 : ZMod p) else 0) * F a σ =
        F c σ := by
    intro c σ
    rw [Finset.sum_eq_single c]
    · simp
    · intro a _ ha
      obtain ⟨y, hy⟩ := Function.ne_iff.mp ha
      rw [Finset.prod_eq_zero (Finset.mem_univ y) (if_neg (Ne.symm hy)), zero_mul]
    · simp
  have e1 : f ∘ (fun σ => σ * powProd h α l σ) = ∑ a, (∏ y, I a y) * F a := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Finset.prod_apply, I]
    rw [hsum (fun y => powProd (fun i => h i y) α l σ) σ]
    refine hf fun x hx => ?_
    have hx' : x ∈ U := hx
    simp only [Pi.mul_apply, ext, dif_pos hx', happly]
  have e2 : f = ∑ a, (∏ y, J a y) * F a := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Finset.prod_apply, J]
    rw [hsum (fun _ => 1) σ]
    refine hf fun x hx => ?_
    have hx' : x ∈ U := hx
    simp only [Pi.mul_apply, ext, dif_pos hx', mul_one]
  have hcardU : (Finset.univ : Finset U).card ≤ s := by simpa using hU
  constructor
  · rw [e1]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact mul_mem_loc (loc_mono (Nat.mul_le_mul_right b hcardU)
      (prod_mem_loc Finset.univ (I a) fun y _ => hI a y)) (hF a)
  · have e3 : f ∘ (fun σ => σ * powProd h α l σ) - f =
        ∑ a, (∏ y, I a y - ∏ y, J a y) * F a := by
      conv_lhs => rw [e1]; arg 2; rw [e2]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (sub_mul _ _ _).symm
    rw [e3]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine der_mono ?_ (der_mul_mem (prod_sub_prod_mem_der (T := T) Finset.univ (I a) (J a)
      (fun y _ => hI a y) (fun y _ => hJ a y) fun y _ => hIJ a y) (hF a))
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right b hcardU) _) _

end Translate

section Central

variable (p : ℕ) [Fact p.Prime]

/-- The central elements of exponent `p`. -/
def centralExp (G : Type*) [Group G] : Subgroup G where
  carrier := {z | z ∈ Subgroup.center G ∧ z ^ p = 1}
  one_mem' := ⟨one_mem _, one_pow _⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [(show Commute a b from (Subgroup.mem_center_iff.mp hb.1 a)).mul_pow, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

instance centralExp_normal (G : Type*) [Group G] : (centralExp p G).Normal := by
  refine ⟨fun z hz g => ?_⟩
  rw [Subgroup.mem_center_iff.mp hz.1 g, mul_inv_cancel_right]
  exact hz

/-- Dividing a nontrivial finite `p`-group by its central elements of exponent `p` lowers the
order. -/
theorem card_quotient_centralExp {G : Type*} [Group G] [Finite G] {L : ℕ}
    (hG : ∃ e ≤ L + 1, Nat.card G = p ^ e) :
    ∃ e ≤ L, Nat.card (G ⧸ centralExp p G) = p ^ e := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, he, hcard⟩ := hG
  have hmul := (centralExp p G).card_mul_index
  rw [← Subgroup.index_eq_card]
  have hdvd : (centralExp p G).index ∣ p ^ e := hcard ▸ Dvd.intro_left _ hmul
  obtain ⟨f, hf, hidx⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · exact ⟨f, by omega, hidx⟩
  have hpG : IsPGroup p G := IsPGroup.of_card hcard
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact Nat.one_lt_pow (by omega) hp.one_lt)
  have := hpG.center_nontrivial
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp (hpG.to_subgroup (Subgroup.center G))
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, pow_zero] at hc
    exact (Finite.one_lt_card (α := Subgroup.center G)).ne' hc
  obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (hc ▸ dvd_pow_self p hc0)
  have hzord : orderOf (z0 : G) = p := by rw [Subgroup.orderOf_coe, hz0]
  have hzmem : (z0 : G) ∈ centralExp p G :=
    ⟨z0.2, by rw [← hzord]; exact pow_orderOf_eq_one _⟩
  have hne : (centralExp p G) ≠ ⊥ := by
    intro h
    rw [h, Subgroup.mem_bot] at hzmem
    rw [hzmem, orderOf_one] at hzord
    exact hp.one_lt.ne hzord
  have h1 : 1 < Nat.card (centralExp p G) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
  have hlt : (centralExp p G).index < p ^ e := by
    rw [← hcard, ← hmul]
    exact lt_mul_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h1
  rw [hidx] at hlt
  have : f < e := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  exact ⟨f, by omega, hidx⟩

end Central

section Coordinates

/-- Finitely many vectors of a subspace, with linear coordinates on the whole space that rebuild
every vector of the subspace. -/
theorem exists_spanning_coordinates {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] (R : Submodule (ZMod p) V) :
    ∃ (m : ℕ) (b : Fin m → V) (ℓ : Fin m → V →ₗ[ZMod p] ZMod p),
      (∀ i, b i ∈ R) ∧ ∀ v ∈ R, ∑ i, ℓ i v • b i = v := by
  let bs := Module.finBasis (ZMod p) R
  have hext : ∀ i, ∃ ℓ : V →ₗ[ZMod p] ZMod p, ℓ ∘ₗ R.subtype = bs.coord i :=
    fun i => LinearMap.exists_extend (bs.coord i)
  choose ℓ hℓ using hext
  refine ⟨_, fun i => (bs i : V), ℓ, fun i => (bs i).2, fun v hv => ?_⟩
  have h : ∀ i, ℓ i v = bs.repr ⟨v, hv⟩ i := fun i =>
    LinearMap.congr_fun (hℓ i) ⟨v, hv⟩
  have h6 := congrArg Subtype.val (bs.sum_repr ⟨v, hv⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h6
  simp only [h]
  exact h6

end Coordinates

section Main

/-- The dichotomy for every system over `p`-groups of order at most `p ^ L` and arity at most
`r`. -/
def Dichotomy (p : ℕ) [Fact p.Prime] (L r : ℕ) (δ κ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (K : X → Type v) [∀ x, Group (K x)]
    [∀ x, Finite (K x)] (ι : Type w) [Finite ι] (T : CosetSystem K ι r),
    (∀ x, ∃ e ≤ L, Nat.card (K x) = p ^ e) →
      (1 : (∀ x, K x) → ZMod p) ∈ Der p T k₀ ∨
        ∃ π : (∀ x, K x) → ∀ x, K x, Tame p T π δ κ ∧ ∀ σ c, T.Sat c (π σ)

theorem dichotomy_zero (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Dichotomy.{u, v, w} p 0 r (fun s => s) (fun _ => 0) 0 := by
  intro X _ _ K _ _ ι _ T hK
  have : ∀ x, Subsingleton (K x) := by
    intro x
    obtain ⟨e, he, hcard⟩ := hK x
    obtain rfl : e = 0 := by omega
    exact (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
  refine Or.inr ⟨id, Tame.id T, fun σ c => ?_⟩
  unfold CosetSystem.Sat
  rw [Subsingleton.elim ((T.point c)⁻¹ * id σ) 1]
  exact one_mem _

section Step

variable (p : ℕ) [Fact p.Prime] {X : Type u} [Fintype X] [DecidableEq X] {K : X → Type v}
  [∀ x, Group (K x)] [∀ x, Finite (K x)] {ι : Type w} {r : ℕ}

variable (K) in
/-- The coordinatewise quotient map. -/
def quotMap : (∀ x, K x) →* ∀ x, K x ⧸ centralExp p (K x) :=
  MonoidHom.pi fun x => (QuotientGroup.mk' (centralExp p (K x))).comp (Pi.evalMonoidHom K x)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem quotMap_apply (σ : ∀ x, K x) (x : X) :
    quotMap p K σ x = QuotientGroup.mk (σ x) := rfl

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem mem_ker_quotMap {z : ∀ x, K x} :
    z ∈ (quotMap p K).ker ↔ ∀ x, z x ∈ centralExp p (K x) := by
  rw [MonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun x => QuotientGroup.eq_one_iff (z x)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem ker_quotMap_comm {z : ∀ x, K x} (hz : z ∈ (quotMap p K).ker) (a : ∀ x, K x) :
    a * z = z * a :=
  funext fun x => Subgroup.mem_center_iff.mp ((mem_ker_quotMap p).mp hz x).1 (a x)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem ker_quotMap_pow {z : ∀ x, K x} (hz : z ∈ (quotMap p K).ker) : z ^ p = 1 :=
  funext fun x => ((mem_ker_quotMap p).mp hz x).2

/-- The quotient system. -/
def quotSystem (T : CosetSystem K ι r) :
    CosetSystem (fun x => K x ⧸ centralExp p (K x)) ι r where
  scope := T.scope
  card_scope := T.card_scope
  point c := quotMap p K (T.point c)
  sub c := (T.sub c).map (quotMap p K)
  cyl c a ha := by
    classical
    have hlift : ∀ x, ∃ k : K x, (QuotientGroup.mk k : K x ⧸ centralExp p (K x)) = a x ∧
        (x ∈ T.scope c → k = 1) := by
      intro x
      by_cases hx : x ∈ T.scope c
      · exact ⟨1, (ha x hx).symm, fun _ => rfl⟩
      · obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (a x)
        exact ⟨k, hk, fun h => absurd h hx⟩
    choose k hk1 hk2 using hlift
    exact ⟨k, T.cyl c k fun x hx => hk2 x hx, funext hk1⟩

omit [Fintype X] in
/-- A quotient assignment satisfies a quotient constraint iff the assignment differs from a
satisfying one by a central element. -/
theorem sat_quotSystem (T : CosetSystem K ι r) (c : ι) (σ : ∀ x, K x) :
    (quotSystem p T).Sat c (quotMap p K σ) ↔
      ∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker := by
  change (quotMap p K (T.point c))⁻¹ * quotMap p K σ ∈ (T.sub c).map (quotMap p K) ↔ _
  rw [← map_inv, ← map_mul]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨T.point c * h, by simpa [CosetSystem.Sat] using hh, ?_⟩
    rw [MonoidHom.mem_ker, mul_inv_rev, mul_assoc, map_mul, ← e, ← map_mul, inv_mul_cancel,
      map_one]
  · rintro ⟨y, hy, hz⟩
    refine ⟨(T.point c)⁻¹ * y, hy, ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hz
    rw [map_mul, map_mul, hz]

/-- Lifting a tame map of the quotient system. -/
noncomputable def liftMap
    (πq : (∀ x, K x ⧸ centralExp p (K x)) → ∀ x, K x ⧸ centralExp p (K x))
    (σ : ∀ x, K x) : ∀ x, K x :=
  fun x => (πq (quotMap p K σ) x).out * ((quotMap p K σ x).out⁻¹ * σ x)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem quotMap_liftMap
    (πq : (∀ x, K x ⧸ centralExp p (K x)) → ∀ x, K x ⧸ centralExp p (K x)) (σ : ∀ x, K x) :
    quotMap p K (liftMap p πq σ) = πq (quotMap p K σ) := by
  funext x
  rw [quotMap_apply, liftMap, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.out_eq', QuotientGroup.out_eq', quotMap_apply, inv_mul_cancel, mul_one]

omit [Fintype X] in
theorem comp_quotMap_mem_loc {d : ℕ} {f : (∀ x, K x ⧸ centralExp p (K x)) → ZMod p}
    (hf : f ∈ Loc p (fun x => K x ⧸ centralExp p (K x)) d) :
    f ∘ quotMap p K ∈ Loc p K d := by
  have h : Loc p (fun x => K x ⧸ centralExp p (K x)) d ≤
      (Loc p K d).comap (LinearMap.funLeft (ZMod p) (ZMod p) (quotMap p K)) := by
    conv_lhs => rw [Loc]
    rw [Submodule.span_le]
    rintro g ⟨U, hU, hg⟩
    exact mem_loc_of_dependsOn U hU fun σ τ hστ => hg fun x hx => by
      rw [quotMap_apply, quotMap_apply, hστ x hx]
  exact h hf

omit [Fintype X] in
theorem comp_quotMap_mem_der {T : CosetSystem K ι r} {k : ℕ}
    {f : (∀ x, K x ⧸ centralExp p (K x)) → ZMod p} (hf : f ∈ Der p (quotSystem p T) k) :
    f ∘ quotMap p K ∈ Der p T k := by
  have h : Der p (quotSystem p T) k ≤
      (Der p T k).comap (LinearMap.funLeft (ZMod p) (ZMod p) (quotMap p K)) := by
    conv_lhs => rw [Der]
    rw [Submodule.span_le]
    rintro g ⟨c, U, hs, hU, hg, h0⟩
    refine mem_der_of c U hs hU (fun σ τ hστ => hg fun x hx => by
      rw [quotMap_apply, quotMap_apply, hστ x hx]) fun σ hσ => h0 _ ?_
    exact (sat_quotSystem p T c σ).mpr ⟨σ, hσ, by simp⟩
  exact h hf

omit [Fintype X] in
theorem tame_liftMap {T : CosetSystem K ι r}
    {πq : (∀ x, K x ⧸ centralExp p (K x)) → ∀ x, K x ⧸ centralExp p (K x)} {δ κ : ℕ → ℕ}
    (hπ : Tame p (quotSystem p T) πq δ κ) :
    Tame p T (liftMap p πq) (fun s => δ s + s) (fun s => κ s + s) := by
  classical
  apply Tame.of_dependsOn
  intro s U hU f hf
  have : ∀ x, Fintype (K x ⧸ centralExp p (K x)) := fun x => Fintype.ofFinite _
  let g : (∀ y : U, K y ⧸ centralExp p (K y)) →
      (∀ x, K x ⧸ centralExp p (K x)) → ZMod p :=
    fun a τ => ∏ y : U, if τ y = a y then 1 else 0
  let F : (∀ y : U, K y ⧸ centralExp p (K y)) → (∀ x, K x) → ZMod p := fun a σ =>
    f fun x => if hx : x ∈ U then (a ⟨x, hx⟩).out * ((quotMap p K σ x).out⁻¹ * σ x) else σ x
  have hg : ∀ a, g a ∈ Loc p (fun x => K x ⧸ centralExp p (K x)) s := by
    intro a
    refine mem_loc_of_dependsOn U hU fun τ τ' h => ?_
    simp only [g]
    exact Finset.prod_congr rfl fun y _ => by rw [h y y.2]
  have hF : ∀ a, F a ∈ Loc p K s := by
    intro a
    refine mem_loc_of_dependsOn U hU fun σ τ h => hf fun x hx => ?_
    have hx' : x ∈ U := hx
    simp only [dif_pos hx', quotMap_apply, h x hx]
  have hsum : ∀ (τ : ∀ x, K x ⧸ centralExp p (K x)) (σ : ∀ x, K x),
      ∑ a, g a τ * F a σ = F (fun y => τ y) σ := by
    intro τ σ
    rw [Finset.sum_eq_single (fun y : U => τ y)]
    · simp [g]
    · intro a _ ha
      obtain ⟨y, hy⟩ := Function.ne_iff.mp ha
      have : g a τ = 0 := Finset.prod_eq_zero (Finset.mem_univ y) (if_neg (Ne.symm hy))
      rw [this, zero_mul]
    · simp
  have e1 : f ∘ liftMap p πq = ∑ a, ((g a ∘ πq) ∘ quotMap p K) * F a := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hsum (πq (quotMap p K σ)) σ]
    refine hf fun x hx => ?_
    have hx' : x ∈ U := hx
    simp only [dif_pos hx', liftMap]
  have e2 : f = ∑ a, (g a ∘ quotMap p K) * F a := by
    funext σ
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hsum (quotMap p K σ) σ]
    refine hf fun x hx => ?_
    have hx' : x ∈ U := hx
    simp only [dif_pos hx', quotMap_apply, mul_inv_cancel_left]
  constructor
  · rw [e1]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact mul_mem_loc (comp_quotMap_mem_loc p (hπ s _ (hg a)).1) (hF a)
  · have e3 : f ∘ liftMap p πq - f =
        ∑ a, ((g a ∘ πq - g a) ∘ quotMap p K) * F a := by
      conv_lhs => rw [e1]; arg 2; rw [e2]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (sub_mul _ _ _).symm
    rw [e3]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact der_mul_mem (comp_quotMap_mem_der p (hπ s _ (hg a)).2) (hF a)

instance : CommGroup (quotMap p K).ker :=
  { (inferInstance : Group (quotMap p K).ker) with
    mul_comm := fun a b => Subtype.ext (ker_quotMap_comm p b.2 a) }

/-- The value group of the defect of constraint `c`. -/
abbrev DefectGroup (T : CosetSystem K ι r) (c : ι) : Type _ :=
  Additive ((quotMap p K).ker ⧸ (T.sub c).subgroupOf (quotMap p K).ker)

instance (T : CosetSystem K ι r) (c : ι) : Module (ZMod p) (DefectGroup p T c) :=
  AddCommGroup.zmodModule (n := p) fun v => by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, ← hz, ← QuotientGroup.mk_pow]
    have : z ^ p = 1 := Subtype.ext (ker_quotMap_pow p z.2)
    rw [this, QuotientGroup.mk_one]

variable (T : CosetSystem K ι r)

/-- The class of a central element. -/
def centralClass (c : ι) (z : (quotMap p K).ker) : DefectGroup p T c :=
  Additive.ofMul (QuotientGroup.mk z)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem centralClass_mul (c : ι) (z z' : (quotMap p K).ker) :
    centralClass p T c (z * z') = centralClass p T c z + centralClass p T c z' := rfl

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem centralClass_eq_iff (c : ι) (z z' : (quotMap p K).ker) :
    centralClass p T c z = centralClass p T c z' ↔
      (z : ∀ x, K x)⁻¹ * (z' : ∀ x, K x) ∈ T.sub c := by
  unfold centralClass
  rw [Additive.ofMul.injective.eq_iff, QuotientGroup.eq]
  rfl

/-- The defect of an assignment at constraint `c`: how far it is, centrally, from satisfying it. -/
noncomputable def defect (c : ι) (σ : ∀ x, K x) : DefectGroup p T c :=
  open Classical in
  if h : ∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker then
    centralClass p T c ⟨_, h.choose_spec.2⟩
  else 0

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem defect_eq (c : ι) {σ y : ∀ x, K x} (hy : T.Sat c y)
    (hz : y⁻¹ * σ ∈ (quotMap p K).ker) : defect p T c σ = centralClass p T c ⟨_, hz⟩ := by
  have h : ∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker := ⟨y, hy, hz⟩
  rw [defect, dif_pos h, centralClass_eq_iff]
  obtain ⟨hy', hz'⟩ := h.choose_spec
  set y' := h.choose
  change (y'⁻¹ * σ)⁻¹ * (y⁻¹ * σ) ∈ T.sub c
  have h1 : y'⁻¹ * y ∈ T.sub c := by
    have := mul_mem (inv_mem hy') hy
    simpa [mul_assoc] using this
  -- move the central element across
  have h2 : (y'⁻¹ * σ)⁻¹ * (y⁻¹ * σ) = (y'⁻¹ * y)⁻¹ := by
    have hcz := ker_quotMap_comm p hz (y'⁻¹ * σ)⁻¹
    rw [hcz]
    have hy'' : y = σ * (y⁻¹ * σ)⁻¹ := by group
    have hz2 := ker_quotMap_comm p (inv_mem hz) σ
    group
  rw [h2]
  exact inv_mem h1

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem defect_eq_zero_of_sat (c : ι) {σ : ∀ x, K x} (hσ : T.Sat c σ) : defect p T c σ = 0 := by
  have hz : σ⁻¹ * σ ∈ (quotMap p K).ker := by simp
  rw [defect_eq p T c hσ hz]
  have : (⟨σ⁻¹ * σ, hz⟩ : (quotMap p K).ker) = 1 := Subtype.ext (inv_mul_cancel σ)
  rw [this]
  rfl

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
/-- The defect of constraint `c` depends only on its scope. -/
theorem defect_congr (c : ι) {σ τ : ∀ x, K x} (h : ∀ x ∈ T.scope c, σ x = τ x) :
    defect p T c σ = defect p T c τ := by
  have key : ∀ σ τ : ∀ x, K x, (∀ x ∈ T.scope c, σ x = τ x) →
      (∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker) →
      defect p T c σ = defect p T c τ := by
    intro σ τ h ⟨y, hy, hz⟩
    set a := σ⁻¹ * τ with ha
    have hasub : a ∈ T.sub c := T.cyl c a fun x hx => by simp [ha, h x hx]
    have hτ : τ = σ * a := by rw [ha, mul_inv_cancel_left]
    have e : (y * a)⁻¹ * τ = y⁻¹ * σ := by
      have hc := ker_quotMap_comm p hz a
      rw [hτ, mul_inv_rev, mul_assoc, ← mul_assoc y⁻¹, ← hc, inv_mul_cancel_left]
    have hz' : (y * a)⁻¹ * τ ∈ (quotMap p K).ker := e ▸ hz
    rw [defect_eq p T c hy hz, defect_eq p T c (hy.mul hasub) hz']
    exact congrArg _ (Subtype.ext e.symm)
  by_cases h1 : ∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker
  · exact key σ τ h h1
  by_cases h2 : ∃ y, T.Sat c y ∧ y⁻¹ * τ ∈ (quotMap p K).ker
  · exact (key τ σ (fun x hx => (h x hx).symm) h2).symm
  rw [defect, defect, dif_neg h1, dif_neg h2]

/-- Assignments whose image satisfies the quotient system. -/
def Above (σ : ∀ x, K x) : Prop := ∀ c, ∃ y, T.Sat c y ∧ y⁻¹ * σ ∈ (quotMap p K).ker

/-- Differences of assignments above the quotient solutions. -/
def homGroup : Subgroup (∀ x, K x) := ⨅ c, T.sub c ⊔ (quotMap p K).ker

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem mem_homGroup {h : ∀ x, K x} :
    h ∈ homGroup p T ↔ ∀ c, ∃ k ∈ T.sub c, ∃ z ∈ (quotMap p K).ker, k * z = h := by
  rw [homGroup, Subgroup.mem_iInf]
  exact forall_congr' fun c => Subgroup.mem_sup_of_normal_right

/-- The change of the defect under an element of `homGroup`. -/
noncomputable def defectShift (c : ι) (h : homGroup p T) : DefectGroup p T c :=
  centralClass p T c
    ⟨((mem_homGroup p T).mp h.2 c).choose_spec.2.choose,
      ((mem_homGroup p T).mp h.2 c).choose_spec.2.choose_spec.1⟩

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem defect_mul {σ : ∀ x, K x} (hσ : Above p T σ) (h : homGroup p T) (c : ι) :
    defect p T c (σ * h) = defect p T c σ + defectShift p T c h ∧
      ∃ y, T.Sat c y ∧ y⁻¹ * (σ * h) ∈ (quotMap p K).ker := by
  obtain ⟨y, hy, hz⟩ := hσ c
  set k := ((mem_homGroup p T).mp h.2 c).choose with hk
  have hksub : k ∈ T.sub c := ((mem_homGroup p T).mp h.2 c).choose_spec.1
  set z := ((mem_homGroup p T).mp h.2 c).choose_spec.2.choose with hzdef
  have hzker : z ∈ (quotMap p K).ker :=
    ((mem_homGroup p T).mp h.2 c).choose_spec.2.choose_spec.1
  have hkz : k * z = (h : ∀ x, K x) :=
    ((mem_homGroup p T).mp h.2 c).choose_spec.2.choose_spec.2
  have e : (y * k)⁻¹ * (σ * h) = (y⁻¹ * σ) * z := by
    have hc := ker_quotMap_comm p hz k
    rw [← hkz, mul_inv_rev]
    calc k⁻¹ * y⁻¹ * (σ * (k * z)) = k⁻¹ * ((y⁻¹ * σ) * k) * z := by group
      _ = k⁻¹ * (k * (y⁻¹ * σ)) * z := by rw [← hc]
      _ = (y⁻¹ * σ) * z := by group
  have hmem : (y * k)⁻¹ * (σ * h) ∈ (quotMap p K).ker := e ▸ mul_mem hz hzker
  refine ⟨?_, y * k, hy.mul hksub, hmem⟩
  rw [defect_eq p T c (hy.mul hksub) hmem, defect_eq p T c hy hz, defectShift,
    ← centralClass_mul]
  exact congrArg _ (Subtype.ext e)

omit [Fintype X] [DecidableEq X] [∀ x, Finite (K x)] in
theorem defectShift_mul (c : ι) (h h' : homGroup p T) :
    defectShift p T c (h * h') = defectShift p T c h + defectShift p T c h' := by
  obtain ⟨k, hk, z, hz, e⟩ := (mem_homGroup p T).mp h.2 c
  obtain ⟨k', hk', z', hz', e'⟩ := (mem_homGroup p T).mp h'.2 c
  -- any decomposition computes the shift
  have key : ∀ (g : homGroup p T) (k z : ∀ x, K x), k ∈ T.sub c →
      ∀ hz : z ∈ (quotMap p K).ker, k * z = g → defectShift p T c g = centralClass p T c ⟨z, hz⟩ := by
    intro g k z hk hz e
    set k0 := ((mem_homGroup p T).mp g.2 c).choose with hk0
    have hk0sub : k0 ∈ T.sub c := ((mem_homGroup p T).mp g.2 c).choose_spec.1
    set z0 := ((mem_homGroup p T).mp g.2 c).choose_spec.2.choose with hz0
    have hz0ker : z0 ∈ (quotMap p K).ker :=
      ((mem_homGroup p T).mp g.2 c).choose_spec.2.choose_spec.1
    have e0 : k0 * z0 = (g : ∀ x, K x) :=
      ((mem_homGroup p T).mp g.2 c).choose_spec.2.choose_spec.2
    rw [defectShift, centralClass_eq_iff]
    change z0⁻¹ * z ∈ T.sub c
    have : z0⁻¹ * z = (z0⁻¹ * z) := rfl
    have h1 : z = k⁻¹ * (k0 * z0) := by rw [e0, ← e, inv_mul_cancel_left]
    have h2 : z0⁻¹ * z = k⁻¹ * k0 := by
      have hc := ker_quotMap_comm p (inv_mem hz0ker) (k⁻¹ * (k0 * z0))
      rw [h1, ← hc]
      group
    rw [h2]
    exact mul_mem (inv_mem hk) hk0sub
  have hprod : (k * k') * (z * z') = ((h * h' : homGroup p T) : ∀ x, K x) := by
    have hc := ker_quotMap_comm p hz k'
    rw [Subgroup.coe_mul, ← e, ← e']
    calc k * k' * (z * z') = k * (k' * z) * z' := by group
      _ = k * (z * k') * z' := by rw [hc]
      _ = k * z * (k' * z') := by group
  rw [key h k z hk hz e, key h' k' z' hk' hz' e',
    key (h * h') (k * k') (z * z') (mul_mem hk hk') (mul_mem hz hz') hprod, ← centralClass_mul]
  rfl

end Step

theorem dichotomy_succ (p : ℕ) [Fact p.Prime] (L r : ℕ) {δ κ : ℕ → ℕ} {k₀ : ℕ}
    (ih : Dichotomy.{u, v, w} p L r δ κ k₀) :
    ∃ (δ' κ' : ℕ → ℕ) (k₀' : ℕ), Dichotomy.{u, v, w} p (L + 1) r δ' κ' k₀' := by
  set b := p ^ (L + 1) * ((p - 1) * r) with hb
  set κρ : ℕ → ℕ := fun s => r + (p - 1) * r + b + s * b + s with hκρ
  refine ⟨fun s => (s * b + s) + (δ (s * b + s)) , fun s =>
    (κ (s * b + s) + (s * b + s)) + κρ s, max k₀ (max (κ r + r) r), ?_⟩
  intro X _ _ K _ _ ι _ T hK
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hp : p.Prime := Fact.out
  have hKq : ∀ x, ∃ e ≤ L, Nat.card (K x ⧸ centralExp p (K x)) = p ^ e :=
    fun x => card_quotient_centralExp p (hK x)
  rcases ih X (fun x => K x ⧸ centralExp p (K x)) ι (quotSystem p T) hKq with h1 | ⟨πq, hπ, hsat⟩
  · refine Or.inl (der_mono (le_max_left _ _) ?_)
    exact comp_quotMap_mem_der p h1
  set τ := liftMap p πq with hτdef
  have hτ : Tame p T τ (fun s => δ s + s) (fun s => κ s + s) := tame_liftMap p hπ
  have hτA : ∀ σ, Above p T (τ σ) := by
    intro σ c
    rw [← sat_quotSystem, hτdef, quotMap_liftMap]
    exact hsat _ c
  -- the defect as one vector, and its change under `homGroup`
  let D : (∀ x, K x) → ∀ c, DefectGroup p T c := fun σ c => defect p T c σ
  let φ : homGroup p T → ∀ c, DefectGroup p T c := fun h c => defectShift p T c h
  have hφmul : ∀ h h', φ (h * h') = φ h + φ h' := fun h h' =>
    funext fun c => defectShift_mul p T c h h'
  let φm : homGroup p T →* Multiplicative (∀ c, DefectGroup p T c) :=
    MonoidHom.mk' (fun h => Multiplicative.ofAdd (φ h)) fun h h' => by
      rw [hφmul, ofAdd_add]
  have hD : ∀ σ, Above p T σ → ∀ h : homGroup p T, D (σ * h) = D σ + φ h := fun σ hσ h =>
    funext fun c => (defect_mul p T hσ h c).1
  have hAmul : ∀ σ, Above p T σ → ∀ h : homGroup p T, Above p T (σ * h) := fun σ hσ h c =>
    (defect_mul p T hσ h c).2
  let R : AddSubgroup (∀ c, DefectGroup p T c) := Subgroup.toAddSubgroup' φm.range
  let Rm : Submodule (ZMod p) (∀ c, DefectGroup p T c) := AddSubgroup.toZModSubmodule p R
  have hRm : ∀ v, v ∈ Rm ↔ ∃ h, φ h = v := fun v => Iff.rfl
  set σ0 : ∀ x, K x := τ 1 with hσ0
  have hA0 : Above p T σ0 := hτA 1
  have hdiff : ∀ σ, Above p T σ → σ0⁻¹ * σ ∈ homGroup p T := by
    intro σ hσ
    rw [mem_homGroup]
    intro c
    obtain ⟨y, hy, hz⟩ := hσ c
    obtain ⟨y0, hy0, hz0⟩ := hA0 c
    refine ⟨y0⁻¹ * y, ?_, (y0⁻¹ * σ0)⁻¹ * (y⁻¹ * σ), mul_mem (inv_mem hz0) hz, ?_⟩
    · have := mul_mem (inv_mem hy0) hy
      simpa [mul_assoc] using this
    · have hc := ker_quotMap_comm p (inv_mem hz0) (y0⁻¹ * y)
      calc y0⁻¹ * y * ((y0⁻¹ * σ0)⁻¹ * (y⁻¹ * σ))
          = (y0⁻¹ * y * (y0⁻¹ * σ0)⁻¹) * (y⁻¹ * σ) := by group
        _ = ((y0⁻¹ * σ0)⁻¹ * (y0⁻¹ * y)) * (y⁻¹ * σ) := by rw [hc]
        _ = σ0⁻¹ * σ := by group
  have hDA : ∀ σ, Above p T σ → ∃ h, D σ = D σ0 + φ h := by
    intro σ hσ
    refine ⟨⟨_, hdiff σ hσ⟩, ?_⟩
    rw [← hD σ0 hA0]
    exact congrArg D (mul_inv_cancel_left σ0 σ).symm
  -- every linear function of the defect is a local consequence of the constraints
  have hlin : ∀ ℓ : (∀ c, DefectGroup p T c) →ₗ[ZMod p] ZMod p,
      (fun σ => ℓ (D σ)) ∈ Loc p K r ∧ (fun σ => ℓ (D σ)) ∈ Der p T r := by
    intro ℓ
    have e : (fun σ => ℓ (D σ)) =
        ∑ c, fun σ => ℓ (Pi.single c (defect p T c σ)) := by
      funext σ
      rw [Finset.sum_apply, ← map_sum]
      exact congrArg ℓ (Finset.univ_sum_single (D σ)).symm
    have hdep : ∀ c, DependsOn (fun σ => ℓ (Pi.single c (defect p T c σ)))
        (T.scope c : Set X) := fun c σ τ h => by
      simp only
      rw [defect_congr p T c fun x hx => h x hx]
    rw [e]
    refine ⟨Submodule.sum_mem _ fun c _ => ?_, Submodule.sum_mem _ fun c _ => ?_⟩
    · exact mem_loc_of_dependsOn _ (T.card_scope c) (hdep c)
    · refine mem_der_of c _ subset_rfl (T.card_scope c) (hdep c) fun σ hσ => ?_
      rw [defect_eq_zero_of_sat p T c hσ, Pi.single_zero, map_zero]
  by_cases hcase : D σ0 ∈ Rm
  swap
  · -- no solution: a linear function of the defect is a nonzero constant above the quotient
    obtain ⟨ℓ, hℓ0, hℓR⟩ := Submodule.exists_le_ker_of_notMem hcase
    refine Or.inl (der_mono ((le_max_left _ _).trans (le_max_right _ _) :
      κ r + r ≤ max k₀ (max (κ r + r) r)) ?_)
    obtain ⟨hFL, hFD⟩ := hlin ℓ
    have hconst : (fun σ => ℓ (D σ)) ∘ τ = fun _ => ℓ (D σ0) := by
      funext σ
      obtain ⟨h, hh⟩ := hDA (τ σ) (hτA σ)
      have : ℓ (φ h) = 0 := hℓR ((hRm _).mpr ⟨h, rfl⟩)
      simp only [Function.comp_apply, hh, map_add, this, add_zero]
    have hc : (fun _ : (∀ x, K x) => ℓ (D σ0)) ∈ Der p T (κ r + r) := by
      have h := Submodule.add_mem _ (hτ r _ hFL).2 (der_mono (Nat.le_add_left _ _) hFD)
      rwa [sub_add_cancel, hconst] at h
    have e : (1 : (∀ x, K x) → ZMod p) = (ℓ (D σ0))⁻¹ • fun _ => ℓ (D σ0) := by
      funext σ
      simp [inv_mul_cancel₀ hℓ0]
    rw [e]
    exact Submodule.smul_mem _ _ hc
  · -- solvable: move every assignment above the quotient solutions onto a solution
    have : Finite (∀ c, DefectGroup p T c) := by
      have : ∀ c, Finite (DefectGroup p T c) := fun c =>
        (inferInstance : Finite ((quotMap p K).ker ⧸ (T.sub c).subgroupOf (quotMap p K).ker))
      infer_instance
    obtain ⟨m, bs, ℓ, hbs, hrepr⟩ := exists_spanning_coordinates (p := p) Rm
    have hpre : ∀ i, ∃ h, φ h = bs i := fun i => (hRm _).mp (hbs i)
    choose h hh using hpre
    let α : Fin m → (∀ x, K x) → ZMod p := fun i σ => -ℓ i (D σ)
    have hαL : ∀ i, α i ∈ Loc p K r := fun i => Submodule.neg_mem _ (hlin (ℓ i)).1
    have hαD : ∀ i, α i ∈ Der p T r := fun i => Submodule.neg_mem _ (hlin (ℓ i)).2
    set ρ : (∀ x, K x) → ∀ x, K x := fun σ =>
      σ * powProd (fun i => (h i : ∀ x, K x)) α (List.finRange m) σ with hρdef
    have hρ : Tame p T ρ (fun s => s * b + s) κρ :=
      tame_translate (T := T) hK (fun i => (h i : ∀ x, K x)) α hαL hαD (List.finRange m)
    have hsol : ∀ σ, Above p T σ → ∀ c, T.Sat c (ρ σ) := by
      intro σ hσ
      set g : homGroup p T := ((List.finRange m).map fun i => h i ^ (α i σ).val).prod with hg
      have hρg : ρ σ = σ * (g : ∀ x, K x) := by
        have : powProd (fun i => (h i : ∀ x, K x)) α (List.finRange m) σ = (g : ∀ x, K x) := by
          rw [hg, powProd, ← Subgroup.coe_subtype, map_list_prod, List.map_map]
          rfl
        rw [hρdef]
        exact congrArg (σ * ·) this
      have hDmem : -D σ ∈ Rm := by
        obtain ⟨h', hh'⟩ := hDA σ hσ
        rw [hh']
        exact Submodule.neg_mem _ (Submodule.add_mem _ hcase ((hRm _).mpr ⟨h', rfl⟩))
      have hφg : φ g = -D σ := by
        have h1 : φ g = ∑ i, (α i σ).val • φ (h i) := by
          have h2 : φm g = ∏ i, φm (h i) ^ (α i σ).val := by
            rw [hg, map_list_prod, List.map_map, Fin.prod_univ_def]
            exact congrArg List.prod (List.map_congr_left fun i _ => map_pow φm _ _)
          have h3 := congrArg Multiplicative.toAdd h2
          rw [toAdd_prod] at h3
          exact h3
        have h4 : ∑ i, (α i σ).val • φ (h i) = ∑ i, ℓ i (-D σ) • bs i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hh i, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
          simp only [α, map_neg]
        rw [h1, h4]
        exact hrepr _ hDmem
      have hD0 : D (ρ σ) = 0 := by
        rw [hρg, hD σ hσ g, hφg, add_neg_cancel]
      intro c
      have hA := hAmul σ hσ g
      rw [← hρg] at hA
      obtain ⟨y, hy, hz⟩ := hA c
      have h0 : defect p T c (ρ σ) = 0 := congrFun hD0 c
      rw [defect_eq p T c hy hz] at h0
      have h1 : centralClass p T c 1 = centralClass p T c ⟨_, hz⟩ := h0.symm ▸ rfl
      rw [centralClass_eq_iff] at h1
      have h2 : y⁻¹ * ρ σ ∈ T.sub c := by simpa using h1
      have h3 := hy.mul h2
      rwa [mul_inv_cancel_left] at h3
    refine Or.inr ⟨ρ ∘ τ, ?_, fun σ c => hsol (τ σ) (hτA σ) c⟩
    have hcomp := hρ.comp hτ
    intro s f hf
    have h := hcomp s f hf
    refine ⟨loc_mono ?_ h.1, h.2⟩
    exact le_of_eq (Nat.add_comm _ _)

/-- **The dichotomy.** For all `L` and `r` there are bounds, independent of the system, such that
every system over `p`-groups of order at most `p ^ L` with arity at most `r` either derives `1`
locally or has a tame map of all assignments onto solutions. -/
theorem exists_dichotomy (p : ℕ) [Fact p.Prime] (L r : ℕ) :
    ∃ (δ κ : ℕ → ℕ) (k₀ : ℕ), Dichotomy.{u, v, w} p L r δ κ k₀ := by
  induction L with
  | zero => exact ⟨_, _, _, dichotomy_zero p r⟩
  | succ L ih =>
    obtain ⟨δ, κ, k₀, h⟩ := ih
    exact dichotomy_succ p L r h

end Main

end CosetCSP
