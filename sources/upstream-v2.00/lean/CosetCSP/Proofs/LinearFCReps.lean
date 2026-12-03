/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Representation facts for the linear factor-commutativity bounds

The joint eigenspaces of an abelian normal subgroup of order prime to the characteristic, permuted
by the group; and the dimension of an irreducible representation in which all commutators act by
scalars.
-/

open scoped commutatorElement

namespace CosetCSP

namespace LinearFCAux

open Module

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]

/-! ## Joint eigenspaces -/

/-- The joint eigenspace of the character `χ` of `A`. -/
def eig (ρ : Representation k G V) (A : Subgroup G) (χ : A →* kˣ) : Submodule k V where
  carrier := {v | ∀ a : A, ρ a v = (χ a : k) • v}
  zero_mem' a := by rw [map_zero, smul_zero]
  add_mem' hu hv a := by rw [map_add, hu a, hv a, smul_add]
  smul_mem' c v hv a := by rw [map_smul, hv a, smul_comm]

/-- Eigenspaces of distinct characters are independent. -/
theorem eig_independent (ρ : Representation k G V) (A : Subgroup G) (s : Finset (A →* kˣ))
    (w : (A →* kˣ) → V) (hw : ∀ χ ∈ s, w χ ∈ eig ρ A χ) (hs : ∑ χ ∈ s, w χ = 0) :
    ∀ χ ∈ s, w χ = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => exact fun χ h => absurd h (Finset.notMem_empty χ)
  | insert ψ s hψ ih =>
    have hrest : ∀ χ ∈ s, w χ = 0 := by
      intro χ hχ
      obtain ⟨a, ha⟩ : ∃ a : A, χ a ≠ ψ a := by
        by_contra hc
        push Not at hc
        exact hψ (MonoidHom.ext hc ▸ hχ)
      have key := ih (fun φ => ((φ a : k) - (ψ a : k)) • w φ)
        (fun φ hφ => Submodule.smul_mem _ _ (hw φ (Finset.mem_insert_of_mem hφ))) (by
          have h1 := congrArg (ρ a) hs
          rw [map_sum, map_zero, Finset.sum_insert hψ,
            hw ψ (Finset.mem_insert_self _ _) a] at h1
          have h2 : ∑ φ ∈ s, ρ a (w φ) = ∑ φ ∈ s, (φ a : k) • w φ :=
            Finset.sum_congr rfl fun φ hφ => hw φ (Finset.mem_insert_of_mem hφ) a
          have h3 := congrArg ((ψ a : k) • ·) hs
          simp only [smul_zero, Finset.sum_insert hψ, smul_add] at h3
          rw [h2, ← h3, add_right_inj, Finset.smul_sum] at h1
          simp only [sub_smul, Finset.sum_sub_distrib]
          rw [h1, sub_self]) χ hχ
      refine (smul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr fun e => ha ?_)
      exact Units.ext e
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | h
    · rwa [Finset.sum_insert hψ, Finset.sum_eq_zero hrest, add_zero] at hs
    · exact hrest χ h

/-- The joint eigenspaces of an abelian subgroup of order invertible in `k` span the space. -/
theorem eig_span [IsAlgClosed k] [FiniteDimensional k V] [Finite G] (ρ : Representation k G V)
    (A : Subgroup G) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcard : (Nat.card A : k) ≠ 0) : ⨆ χ : A →* kˣ, eig ρ A χ = ⊤ := by
  have := Fintype.ofFinite A
  by_contra hne
  obtain ⟨T, hT⟩ : ∃ T : Submodule k V, T = ⨆ χ : A →* kˣ, eig ρ A χ := ⟨_, rfl⟩
  rw [← hT] at hne
  have hcomm : ∀ (a b : A) (v : V), ρ a (ρ b v) = ρ b (ρ a v) := fun a b v => by
    change (ρ a * ρ b) v = (ρ b * ρ a) v
    rw [← map_mul, ← map_mul, hab a a.2 b b.2]
  have hTinv : ∀ (a : A) (v : V), v ∈ T → ρ a v ∈ T := by
    intro a v hv
    have : T ≤ T.comap (ρ a) := by
      conv_lhs => rw [hT]
      refine iSup_le fun χ u hu => ?_
      change ρ a u ∈ T
      rw [hu a, hT]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem χ hu)
    exact this hv
  -- an invariant complement, by averaging a projection
  obtain ⟨Tc, hTc⟩ := Submodule.exists_isCompl T
  let π : V →ₗ[k] V := T.subtype.comp (Submodule.linearProjOfIsCompl T Tc hTc)
  have hπT : ∀ v, π v ∈ T := fun v => Submodule.coe_mem _
  have hπid : ∀ v ∈ T, π v = v := fun v hv =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hTc ⟨v, hv⟩)
  let av : V →ₗ[k] V := ∑ a : A, (ρ (a⁻¹ : A)).comp (π.comp (ρ a))
  have hav : ∀ v, av v = ∑ a : A, ρ (a⁻¹ : A) (π (ρ a v)) := fun v => by
    simp [av, LinearMap.sum_apply]
  have havT : ∀ v, av v ∈ T := fun v => by
    rw [hav]
    exact sum_mem fun a _ => hTinv _ _ (hπT _)
  have havid : ∀ v ∈ T, av v = (Nat.card A : k) • v := by
    intro v hv
    rw [hav, Finset.sum_congr rfl (g := fun _ => v) fun a _ => ?_, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [hπid _ (hTinv a v hv)]
    change (ρ (a⁻¹ : A) * ρ a) v = v
    rw [← map_mul, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one]
    rfl
  have haveq : ∀ (b : A) (v : V), av (ρ b v) = ρ b (av v) := by
    intro b v
    rw [hav, hav, map_sum, ← Equiv.sum_comp (Equiv.mulRight b) fun a : A =>
      ρ b (ρ (a⁻¹ : A) (π (ρ a v)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_mulRight]
    have e1 : ρ ((a * b : A) : G) v = ρ a (ρ b v) := by
      rw [MulMemClass.coe_mul, map_mul]
      rfl
    have e2 : (b : G) * (((a * b)⁻¹ : A) : G) = ((a⁻¹ : A) : G) := by
      rw [mul_inv_rev, MulMemClass.coe_mul, ← mul_assoc]
      simp
    rw [e1]
    change _ = (ρ b * ρ (((a * b)⁻¹ : A) : G)) (π (ρ a (ρ b v)))
    rw [← map_mul, e2]
  -- the kernel of the average is a non-zero invariant complement
  have hker : LinearMap.ker av ≠ ⊥ := by
    intro h
    apply hne
    refine eq_top_iff.mpr fun v _ => ?_
    have h1 : av ((Nat.card A : k) • v - av v) = 0 := by
      rw [map_sub, map_smul, havid _ (havT v), sub_self]
    have h2 : (Nat.card A : k) • v - av v ∈ LinearMap.ker av := h1
    rw [h, Submodule.mem_bot, sub_eq_zero] at h2
    have h3 : v = (Nat.card A : k)⁻¹ • av v := by
      rw [← h2, inv_smul_smul₀ hcard]
    rw [h3]
    exact T.smul_mem _ (havT v)
  -- a minimal invariant subspace of it consists of joint eigenvectors
  obtain ⟨M, ⟨hMne, hMker, hMinv⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule k V)).has_min
      {M | M ≠ ⊥ ∧ M ≤ LinearMap.ker av ∧ ∀ (a : A), ∀ v ∈ M, ρ a v ∈ M}
      ⟨LinearMap.ker av, hker, le_rfl, fun a v hv => by
        change av (ρ a v) = 0
        rw [haveq, show av v = 0 from hv, map_zero]⟩
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have heig : ∀ a : A, ∃ c : k, ∀ v ∈ M, ρ a v = c • v := by
    intro a
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ a).restrict (hMinv a))
    obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hu
    let M' : Submodule k V := M ⊓ LinearMap.ker (ρ a - c • LinearMap.id)
    have hM' : ∀ v, v ∈ M' ↔ v ∈ M ∧ ρ a v = c • v := fun v => by
      simp [M', sub_eq_zero]
    have hM'ne : M' ≠ ⊥ := by
      intro h
      have : (u : V) ∈ M' := (hM' _).mpr ⟨u.2, congrArg Subtype.val hu⟩
      rw [h, Submodule.mem_bot] at this
      exact hu0 (Subtype.ext this)
    have hM'inv : ∀ (b : A), ∀ v ∈ M', ρ b v ∈ M' := by
      intro b v hv
      rw [hM'] at hv ⊢
      exact ⟨hMinv b v hv.1, by rw [hcomm, hv.2, map_smul]⟩
    have : M' = M := by
      refine eq_of_le_of_not_lt inf_le_left fun hlt => ?_
      exact hmin M' ⟨hM'ne, inf_le_left.trans hMker, hM'inv⟩ hlt
    exact ⟨c, fun v hv => ((hM' v).mp (this.symm ▸ hv)).2⟩
  choose c hc using heig
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hm0 : (m : V) ≠ 0 := fun e => hm (Subtype.ext e)
  have uniq : ∀ x y : k, x • (m : V) = y • (m : V) → x = y := fun x y e =>
    smul_left_injective k hm0 e
  have c1 : c 1 = 1 := uniq _ _ (by
    rw [← hc 1 m m.2, one_smul, OneMemClass.coe_one, map_one]
    rfl)
  have cmul : ∀ a b, c (a * b) = c a * c b := fun a b => uniq _ _ (by
    rw [← hc (a * b) m m.2, MulMemClass.coe_mul, map_mul]
    change ρ a (ρ b (m : V)) = _
    rw [hc b m m.2, map_smul, hc a m m.2, smul_smul, mul_comm])
  let χ0 : A →* k := { toFun := c, map_one' := c1, map_mul' := cmul }
  let χ : A →* kˣ := χ0.toHomUnits
  have hMT : M ≤ T := fun v hv => by
    rw [hT]
    exact Submodule.mem_iSup_of_mem χ fun a => hc a v hv
  have h1 : (m : V) ∈ LinearMap.ker av := hMker m.2
  have h2 : av (m : V) = (Nat.card A : k) • (m : V) := havid _ (hMT m.2)
  rw [show av (m : V) = 0 from h1] at h2
  exact hm0 ((smul_eq_zero.mp h2.symm).resolve_left hcard)

/-- The eigenspaces of a normal abelian subgroup as a finite system of subspaces permuted by the
group. -/
theorem eig_system [IsAlgClosed k] [FiniteDimensional k V] [Finite G] (ρ : Representation k G V)
    (A : Subgroup G) [A.Normal] (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcard : (Nat.card A : k) ≠ 0) :
    ∃ (X : Type) (_ : Finite X) (E : X → Submodule k V) (f : G →* Equiv.Perm X),
      (⨆ x, E x = ⊤) ∧ (∀ x, E x ≠ ⊥) ∧
      (∀ x, ∀ a ∈ A, ∃ c : k, ∀ v ∈ E x, ρ a v = c • v) ∧
      (∀ g x, ∀ v ∈ E x, ρ g v ∈ E (f g x)) ∧ (∀ x, x ∉ (∅ : Set X) → True) ∧
      (∑ᶠ x, finrank k (E x) ≤ finrank k V) ∧
      (∀ s : Set X, ∀ x, x ∉ s → ¬ E x ≤ ⨆ y ∈ s, E y) := by
  classical
  let X := {χ : A →* kˣ // eig ρ A χ ≠ ⊥}
  -- finitely many characters occur
  have hind : ∀ (s : Finset X) (w : X → V), (∀ x ∈ s, w x ∈ eig ρ A x.1) →
      ∑ x ∈ s, w x = 0 → ∀ x ∈ s, w x = 0 := by
    intro s w hw hs x hx
    let w' : (A →* kˣ) → V := fun χ => if h : eig ρ A χ ≠ ⊥ then w ⟨χ, h⟩ else 0
    have hw' : ∀ y : X, w' y.1 = w y := fun y => dif_pos y.2
    have := eig_independent ρ A (s.map ⟨Subtype.val, Subtype.val_injective⟩) w' (by
      intro χ hχ
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hχ
      change w' y.1 ∈ _
      rw [hw']
      exact hw y hy) (by
      rw [Finset.sum_map]
      exact (Finset.sum_congr rfl fun y _ => hw' y).trans hs)
      x.1 (Finset.mem_map_of_mem _ hx)
    rwa [hw'] at this
  have hsum : ∀ s : Finset X, ∑ x ∈ s, finrank k (eig ρ A x.1) ≤ finrank k V := by
    intro s
    let φ : (∀ x : s, eig ρ A x.1.1) →ₗ[k] V :=
      ∑ x : s, (eig ρ A x.1.1).subtype.comp (LinearMap.proj x)
    have hφ : Function.Injective φ := by
      refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun w hw => ?_)
      let w' : X → V := fun x => if h : x ∈ s then (w ⟨x, h⟩ : V) else 0
      have hw' : ∀ x : s, w' x.1 = (w x : V) := fun x => dif_pos x.2
      have h0 : ∑ x ∈ s, w' x = 0 := by
        rw [← Finset.sum_coe_sort s w', Finset.sum_congr rfl fun x _ => hw' x]
        have : φ w = 0 := hw
        simpa [φ, LinearMap.sum_apply] using this
      refine (Submodule.mem_bot k).mpr (funext fun x => Subtype.ext ?_)
      change (w x : V) = 0
      rw [← hw' x]
      exact hind s w' (fun y hy => by
        rw [show w' y = (w ⟨y, hy⟩ : V) from dif_pos hy]
        exact (w ⟨y, hy⟩).2) h0 x.1 x.2
    have h1 := LinearMap.finrank_le_finrank_of_injective hφ
    rw [Module.finrank_pi_fintype] at h1
    rwa [Finset.sum_coe_sort s fun x => finrank k (eig ρ A x.1)] at h1
  have hpos : ∀ x : X, 1 ≤ finrank k (eig ρ A x.1) := fun x =>
    Submodule.one_le_finrank_iff.mpr x.2
  have hfin : Finite X := by
    refine not_infinite_iff_finite.mp fun _ => ?_
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X (finrank k V + 1)
    have h1 : s.card ≤ ∑ x ∈ s, finrank k (eig ρ A x.1) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x _ => hpos x
    have := h1.trans (hsum s)
    omega
  have := Fintype.ofFinite X
  -- the action of the group on the characters
  have hmove : ∀ (g : G) (χ : A →* kˣ), ∀ v ∈ eig ρ A χ,
      ρ g v ∈ eig ρ A (χ.comp (MulAut.conjNormal (H := A) g⁻¹).toMonoidHom) := by
    intro g χ v hv a
    have e : (a : G) * g = g * ((MulAut.conjNormal (H := A) g⁻¹ a : A) : G) := by
      rw [MulAut.conjNormal_apply]
      group
    change (ρ a * ρ g) v = _
    rw [← map_mul, e, map_mul]
    change ρ g (ρ ((MulAut.conjNormal (H := A) g⁻¹ a : A) : G) v) = _
    rw [hv, map_smul]
    rfl
  have hne : ∀ (g : G) (x : X),
      eig ρ A (x.1.comp (MulAut.conjNormal (H := A) g⁻¹).toMonoidHom) ≠ ⊥ := by
    intro g x h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp x.2
    have h1 := hmove g x.1 v hv
    rw [h, Submodule.mem_bot] at h1
    apply hv0
    have h2 := congrArg (ρ g⁻¹) h1
    rw [map_zero] at h2
    change (ρ g⁻¹ * ρ g) v = 0 at h2
    rwa [← map_mul, inv_mul_cancel, map_one] at h2
  let act : G → X → X := fun g x => ⟨_, hne g x⟩
  have act1 : ∀ x, act 1 x = x := fun x => Subtype.ext (MonoidHom.ext fun a => by
    change x.1 (MulAut.conjNormal (H := A) 1⁻¹ a) = x.1 a
    rw [inv_one, map_one, MulAut.one_apply])
  have actm : ∀ g h x, act (g * h) x = act g (act h x) := fun g h x =>
    Subtype.ext (MonoidHom.ext fun a => by
      change x.1 (MulAut.conjNormal (H := A) (g * h)⁻¹ a) =
        x.1 (MulAut.conjNormal (H := A) h⁻¹ (MulAut.conjNormal (H := A) g⁻¹ a))
      rw [mul_inv_rev, map_mul, MulAut.mul_apply])
  let f : G →* Equiv.Perm X :=
    { toFun := fun g =>
        { toFun := act g
          invFun := act g⁻¹
          left_inv := fun x => by rw [← actm, inv_mul_cancel, act1]
          right_inv := fun x => by rw [← actm, mul_inv_cancel, act1] }
      map_one' := Equiv.ext act1
      map_mul' := fun g h => Equiv.ext (actm g h) }
  refine ⟨X, hfin, fun x => eig ρ A x.1, f, ?_, fun x => x.2, fun x a ha => ?_,
    fun g x v hv => hmove g x.1 v hv, fun _ _ => trivial, ?_, fun s x hx hle => ?_⟩
  · refine eq_top_iff.mpr ?_
    rw [← eig_span ρ A hab hcard]
    refine iSup_le fun χ => ?_
    by_cases h : eig ρ A χ = ⊥
    · rw [h]
      exact bot_le
    · exact le_iSup (fun x : X => eig ρ A x.1) ⟨χ, h⟩
  · exact ⟨(x.1 ⟨a, ha⟩ : k), fun v hv => hv ⟨a, ha⟩⟩
  · rw [finsum_eq_sum_of_fintype]
    exact hsum Finset.univ
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp x.2
    have h1 : v ∈ ⨆ y ∈ s.toFinset, eig ρ A y.1 := by
      simp only [Set.mem_toFinset]
      exact hle hv
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp h1
    have hxs : x ∉ s.toFinset := by simpa using hx
    let u : X → V := fun y => if y = x then -v else (w y : V)
    have hu : ∑ y ∈ insert x s.toFinset, u y = 0 := by
      rw [Finset.sum_insert hxs, show u x = -v from ite_eq_left rfl,
        Finset.sum_congr rfl (g := fun y => (w y : V)) fun y hy =>
          ite_eq_right fun e : y = x => hxs (e ▸ hy), hw, neg_add_cancel]
    have := hind (insert x s.toFinset) u (fun y _ => by
      change (if y = x then -v else (w y : V)) ∈ _
      split_ifs with e
      · exact e ▸ neg_mem hv
      · exact (w y).2) hu x (Finset.mem_insert_self _ _)
    rw [show u x = -v from ite_eq_left rfl, neg_eq_zero] at this
    exact hv0 this

/-! ## Irreducible representations with scalar commutators -/

/-- The image of an irreducible representation over an algebraically closed field spans all
endomorphisms. -/
theorem span_range_eq_top [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (σ : Representation k G V)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, σ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Submodule.span k (Set.range σ) = ⊤ := by
  let B : Subalgebra k (Module.End k V) := Algebra.adjoin k (Set.range σ)
  have hσ : ∀ g, σ g ∈ B := fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have : IsSimpleModule B V := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    have h := hirr (W.restrictScalars k) fun g v hv => W.smul_mem ⟨σ g, hσ g⟩ hv
    rcases h with h | h
    · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff k B V).mp h)
    · exact Or.inr ((Submodule.restrictScalars_eq_top_iff k B V).mp h)
  have hB : ∀ T : Module.End k V, T ∈ B := by
    intro T
    let F : Module.End (Module.End B V) V :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun e v => by
          obtain ⟨c, hc⟩ :=
            (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k (A := B) (V := V)).2 e
          have he : ∀ u : V, e • u = c • u := fun u => by
            change e u = c • u
            rw [← hc]
            rfl
          change T (e • v) = e • T v
          rw [he, he, map_smul] }
    classical
    let b := Module.finBasis k V
    obtain ⟨r, hr⟩ := jacobson_density (R := B) F (Finset.univ.image b)
    have : (r : Module.End k V) = T := b.ext fun i =>
      (hr (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm
    exact this ▸ r.2
  have h1 : Subalgebra.toSubmodule B = Submodule.span k (Set.range σ) := by
    change Subalgebra.toSubmodule (Algebra.adjoin k (Set.range σ)) = _
    rw [Algebra.adjoin_eq_span, show (Set.range σ) = (MonoidHom.mrange σ : Set _) from rfl,
      Submonoid.closure_eq]
  rw [← h1]
  exact eq_top_iff.mpr fun T _ => hB T

/-- Let `σ` be an irreducible representation in which every commutator `[y, h]` acts by a scalar,
and let `C` be the normal subgroup of the `h` all of whose commutators act trivially. Then the order
of `H / C` is the square of the dimension. -/
theorem card_quotient_eq_sq {H : Type} [Group H] [Finite H] [IsAlgClosed k]
    [FiniteDimensional k V] [Nontrivial V] (σ : Representation k H V)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, σ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (c : H → H → k) (hc : ∀ y h : H, σ ⁅y, h⁆ = c y h • (1 : Module.End k V))
    (C : Subgroup H) [C.Normal] (hC : ∀ h : H, h ∈ C ↔ ∀ y : H, σ ⁅y, h⁆ = 1) :
    Nat.card (H ⧸ C) = finrank k V ^ 2 := by
  have := Fintype.ofFinite (H ⧸ C)
  have inv : ∀ g : H, σ g⁻¹ * σ g = 1 ∧ σ g * σ g⁻¹ = 1 := fun g => by
    rw [← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one]
    exact ⟨rfl, rfl⟩
  have h10 : (1 : Module.End k V) ≠ 0 := one_ne_zero
  have sc : ∀ x y : k, x • (1 : Module.End k V) = y • 1 → x = y := fun x y e =>
    smul_left_injective k h10 e
  have conj : ∀ y h, σ (y * h * y⁻¹) = c y h • σ h := fun y h => by
    rw [show y * h * y⁻¹ = ⁅y, h⁆ * h by rw [commutatorElement_def]; group, map_mul, hc,
      smul_mul_assoc, one_mul]
  -- the elements of `C` act by scalars
  have hCsc : ∀ z ∈ C, ∃ a : k, σ z = a • (1 : Module.End k V) := by
    intro z hz
    have hcomm : ∀ y v, σ y (σ z v) = σ z (σ y v) := by
      intro y v
      have h2 : y * z = ⁅y, z⁆ * (z * y) := by
        rw [commutatorElement_def]
        group
      have h3 : σ (y * z) = σ (z * y) := by
        rw [h2, map_mul, (hC z).mp hz y, one_mul]
      rw [map_mul, map_mul] at h3
      exact congrArg (fun T : Module.End k V => T v) h3
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (σ z)
    obtain ⟨u, hu, hu0⟩ := ha.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hu
    let W : Submodule k V := LinearMap.ker (σ z - a • LinearMap.id)
    have hW : ∀ v, v ∈ W ↔ σ z v = a • v := fun v => by simp [W, sub_eq_zero]
    have hinv : ∀ g, ∀ v ∈ W, σ g v ∈ W := fun g v hv => by
      rw [hW] at hv ⊢
      rw [← hcomm, hv, map_smul]
    have htop : W = ⊤ := (hirr W hinv).resolve_left fun h => hu0 (by
      have := (hW u).mpr hu
      rwa [h, Submodule.mem_bot] at this)
    exact ⟨a, LinearMap.ext fun v => (hW v).mp (htop ▸ Submodule.mem_top)⟩
  -- representatives of the classes modulo `C`
  let r : H ⧸ C → H := Quotient.out
  have hr : ∀ w : H ⧸ C, (QuotientGroup.mk (r w) : H ⧸ C) = w := fun w => Quotient.out_eq w
  have hunit : ∀ g : H, σ g ≠ 0 := fun g h => h10 (by
    rw [← (inv g).1, h, mul_zero])
  have cmul : ∀ y y' h, c (y * y') h = c y h * c y' h := by
    intro y y' h
    refine sc _ _ ?_
    have e : ⁅y * y', h⁆ = y * ⁅y', h⁆ * y⁻¹ * ⁅y, h⁆ := by
      simp only [commutatorElement_def]
      group
    rw [← hc, e, map_mul, map_mul, map_mul, hc y' h, hc y h, mul_smul_comm, mul_one,
      mul_smul_comm, mul_one, smul_mul_assoc, (inv y).2, smul_smul]
  have c1 : ∀ h, c 1 h = 1 := fun h => sc _ _ (by
    rw [← hc, commutatorElement_one_left, map_one, one_smul])
  let χ : H ⧸ C → (H →* k) := fun w =>
    { toFun := fun y => c y (r w)
      map_one' := c1 _
      map_mul' := fun y y' => cmul y y' _ }
  have c0 : ∀ y h, c y h ≠ 0 := by
    intro y h e
    have h1 := cmul y⁻¹ y h
    rw [inv_mul_cancel, c1, e, mul_zero] at h1
    exact one_ne_zero h1
  have hχ : Function.Injective χ := by
    intro w w' e
    have key : ∀ y, c y (r w) = c y (r w') := fun y => DFunLike.congr_fun e y
    have hmem : r w * (r w')⁻¹ ∈ C := by
      refine (hC _).mpr fun y => ?_
      have h1 := conj y (r w)
      have h2 := conj y (r w')
      have h3 : σ (y * (r w') * y⁻¹)⁻¹ = (c y (r w'))⁻¹ • σ (r w')⁻¹ := by
        have h4 : (c y (r w'))⁻¹ • σ (r w')⁻¹ * σ (y * (r w') * y⁻¹) = 1 := by
          rw [h2, smul_mul_smul_comm, inv_mul_cancel₀ (c0 _ _), one_smul, (inv _).1]
        calc σ (y * (r w') * y⁻¹)⁻¹
            = ((c y (r w'))⁻¹ • σ (r w')⁻¹ * σ (y * (r w') * y⁻¹)) *
                σ (y * (r w') * y⁻¹)⁻¹ := by rw [h4, one_mul]
          _ = _ := by rw [mul_assoc, (inv _).2, mul_one]
      have e1 : ⁅y, r w * (r w')⁻¹⁆ =
          (y * r w * y⁻¹) * (y * r w' * y⁻¹)⁻¹ * (r w * (r w')⁻¹)⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [e1, map_mul, map_mul, h1, h3, smul_mul_smul_comm, key y,
        mul_inv_cancel₀ (c0 _ _), one_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    have := (QuotientGroup.eq (s := C)).mpr
      (show (r w)⁻¹ * r w' ∈ C by
        have h1 := inv_mem hmem
        have h2 := (inferInstance : C.Normal).conj_mem _ h1 (r w)⁻¹
        have e2 : (r w)⁻¹ * (r w * (r w')⁻¹)⁻¹ * ((r w)⁻¹)⁻¹ = (r w)⁻¹ * r w' := by group
        rwa [e2] at h2)
    rwa [hr, hr] at this
  -- the images of the representatives are linearly independent
  have hlin : LinearIndependent k fun w => σ (r w) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha w
    have hy : ∀ y : H, ∑ w, (a w * c y (r w)) • σ (r w) = 0 := by
      intro y
      have h1 := congrArg (fun T => σ y * T * σ y⁻¹) ha
      simp only [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
        smul_mul_assoc] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_smul, ← map_mul, ← map_mul, conj]
    have hind : LinearIndependent k fun w => ((χ w : H →* k) : H → k) :=
      (linearIndependent_monoidHom H k).comp χ hχ
    have hzero : a w • σ (r w) = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => ?_
      have := Fintype.linearIndependent_iff.mp hind (fun w => a w * φ (σ (r w))) (by
        funext y
        have h1 := congrArg φ (hy y)
        rw [map_sum, map_zero] at h1
        rw [Finset.sum_apply, Pi.zero_apply, ← h1]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_smul]
        change a w * φ (σ (r w)) * c y (r w) = (a w * c y (r w)) * φ (σ (r w))
        ring) w
      rw [map_smul]
      exact this
    exact (smul_eq_zero.mp hzero).resolve_right (hunit _)
  -- and they span
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun w => σ (r w)) := by
    rw [← span_range_eq_top σ hirr, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have hz : (r (QuotientGroup.mk h))⁻¹ * h ∈ C := QuotientGroup.eq.mp (hr _)
    obtain ⟨b, hb⟩ := hCsc _ hz
    have e : σ h = b • σ (r (QuotientGroup.mk h)) := by
      rw [show h = r (QuotientGroup.mk h) * ((r (QuotientGroup.mk h))⁻¹ * h) by group, map_mul,
        hb, mul_smul_comm, mul_one,
        show (QuotientGroup.mk (r (QuotientGroup.mk h) * ((r (QuotientGroup.mk h))⁻¹ * h)) :
          H ⧸ C) = QuotientGroup.mk h by rw [mul_inv_cancel_left]]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hb : Basis (H ⧸ C) k (Module.End k V) := Basis.mk hlin hspan
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis hb, Module.finrank_linearMap,
    sq]

end LinearFCAux

end CosetCSP
