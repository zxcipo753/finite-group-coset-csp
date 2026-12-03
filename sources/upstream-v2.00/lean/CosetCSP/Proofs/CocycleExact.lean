/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Shifted
import CosetCSP.Defs.Constructions
import CosetCSP.Proofs.GroupRows

/-!
# The cocycle of an instance in standard shifted form

The module `V_cok` exists; the map `Φ` is well defined, is a 1-cocycle, and takes the value `c*`
exactly when the instance has a solution. Every simple section of `V_cok` is a section of one of
the groups `Z x`, and the action on it has no non-trivial normal `p`-subgroup.
-/

open scoped Pointwise

namespace CosetCSP

/-! ## Submodules preserved by an action -/

section Invariant

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction G V]

/-- The action of `G` preserves the submodule `W`. -/
def Preserved (G : Type*) [Group G] [DistribMulAction G V] (W : Submodule (ZMod p) V) : Prop :=
  ∀ (g : G), ∀ w ∈ W, g • w ∈ W

theorem Preserved.sup {W W' : Submodule (ZMod p) V} (h : Preserved G W) (h' : Preserved G W') :
    Preserved G (W ⊔ W') := by
  intro g w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [smul_add]
  exact Submodule.add_mem_sup (h g a ha) (h' g b hb)

theorem Preserved.inf {W W' : Submodule (ZMod p) V} (h : Preserved G W) (h' : Preserved G W') :
    Preserved G (W ⊓ W') := fun g w hw => ⟨h g w hw.1, h' g w hw.2⟩

theorem Preserved.finsetSup {β : Type*} (s : Finset β) {R : β → Submodule (ZMod p) V}
    (h : ∀ i, Preserved G (R i)) : Preserved G (s.sup R) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g w hw
    simp only [Finset.sup_empty, Submodule.mem_bot] at hw ⊢
    rw [hw, smul_zero]
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (h i).sup ih

/-- If finitely many submodules add up to everything and `W₁ / W₂` is non-zero, some step of the
filtration by their partial sums meets this section. -/
theorem exists_step_meeting {β : Type*} [Finite β] {R : β → Submodule (ZMod p) V}
    (hR : ⨆ i, R i = ⊤) {W₁ W₂ : Submodule (ZMod p) V} (hne : ¬ W₁ ≤ W₂) :
    ∃ (s : Finset β) (i : β), W₁ ⊓ s.sup R ≤ W₂ ∧ ¬ W₁ ⊓ (s.sup R ⊔ R i) ≤ W₂ := by
  classical
  have : Fintype β := Fintype.ofFinite β
  by_contra hcon
  push Not at hcon
  have h : ∀ s : Finset β, W₁ ⊓ s.sup R ≤ W₂ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.sup_insert, sup_comm]
      exact hcon s i ih
  refine hne fun w hw => h Finset.univ ⟨hw, ?_⟩
  rw [Finset.sup_univ_eq_iSup, hR]
  exact Submodule.mem_top

end Invariant

namespace ShiftedForm

variable {p : ℕ} (D : ShiftedForm p)

/-! ## The inclusion of `Z` over a scope -/

theorem incl_add (c : D.J.C) (a b : D.Vloc c) : D.incl c (a + b) = D.incl c a * D.incl c b := by
  funext x
  change D.ι x.1 (Multiplicative.ofAdd (a x + b x)) = _
  rw [ofAdd_add, map_mul]
  rfl

theorem incl_zero (c : D.J.C) : D.incl c 0 = 1 := by
  funext x
  change D.ι x.1 (Multiplicative.ofAdd 0) = 1
  rw [ofAdd_zero, map_one]

theorem incl_neg (c : D.J.C) (a : D.Vloc c) : D.incl c (-a) = (D.incl c a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← D.incl_add, neg_add_cancel, D.incl_zero]

/-- Conjugation by a tuple acts on the tuples of `Z` through its image in the quotient. -/
theorem incl_conj (c : D.J.C) (t : D.J.Local (D.J.scope c)) (g : ∀ x, D.Q x)
    (ht : ∀ x : D.J.scope c, D.π x.1 (t x) = g x.1) (a : D.Vloc c) :
    D.incl c (fun x => g x.1 • a x) = t * D.incl c a * t⁻¹ := by
  funext x
  change D.ι x.1 (Multiplicative.ofAdd (g x.1 • a x)) = _
  rw [← ht x, D.ι_smul]
  rfl

/-- Every element of `H̄` lifts to `H_C` over the scope of `C`. -/
theorem exists_lift_Hc (h : D.Hbar) (c : D.J.C) :
    ∃ t ∈ D.Hc c, ∀ x : D.J.scope c, D.π x.1 (t x) = (h : ∀ x, D.Q x) x.1 := by
  have hmem : (fun x : D.J.scope c => (h : ∀ x, D.Q x) x.1) ∈
      (fun (h : ∀ x, D.Q x) (x : D.J.scope c) => h x.1) '' (D.Hbar : Set (∀ x, D.Q x)) :=
    ⟨_, h.2, rfl⟩
  rw [← D.proj_Hc c] at hmem
  obtain ⟨t, ht, heq⟩ := hmem
  exact ⟨t, ht, fun x => congrFun heq x⟩

/-! ## The module `V_cok` -/

/-- `K_{C,Z}` as an additive subgroup. -/
def KCZgroup (c : D.J.C) : AddSubgroup (D.Vloc c) where
  carrier := D.KCZ c
  add_mem' {a b} ha hb := by
    change D.incl c (a + b) ∈ D.Hc c
    rw [D.incl_add]
    exact mul_mem ha hb
  zero_mem' := by
    change D.incl c 0 ∈ D.Hc c
    rw [D.incl_zero]
    exact one_mem _
  neg_mem' {a} ha := by
    change D.incl c (-a) ∈ D.Hc c
    rw [D.incl_neg]
    exact inv_mem ha

/-- The restrictions of a global element of the product of all `Z x` to the scopes. -/
def stack : (∀ x, D.A x) →+ (∀ c, D.Vloc c) where
  toFun z _ x := z x.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The families that are zero in `V_cok`, as an additive subgroup. -/
def relGroup : AddSubgroup (∀ c, D.Vloc c) :=
  D.stack.range ⊔ AddSubgroup.pi Set.univ D.KCZgroup

theorem mem_relGroup (a : ∀ c, D.Vloc c) : a ∈ D.relGroup ↔ a ∈ D.cokRel := by
  rw [relGroup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨b, ⟨z, rfl⟩, k, hk, rfl⟩
    refine ⟨z, fun c => ?_⟩
    have e : (D.stack z + k) c - (fun x : D.J.scope c => z x.1) = k c :=
      add_sub_cancel_left (D.stack z c) (k c)
    rw [e]
    exact hk c (Set.mem_univ c)
  · rintro ⟨z, hz⟩
    exact ⟨D.stack z, ⟨z, rfl⟩, a - D.stack z, fun c _ => hz c, add_sub_cancel _ _⟩

theorem act_mem_cokRel (h : D.Hbar) {a : ∀ c, D.Vloc c} (ha : a ∈ D.cokRel) :
    D.act (h : ∀ x, D.Q x) a ∈ D.cokRel := by
  obtain ⟨z, hz⟩ := ha
  refine ⟨fun x => (h : ∀ x, D.Q x) x • z x, fun c => ?_⟩
  have e : D.act (h : ∀ x, D.Q x) a c -
        (fun x : D.J.scope c => (h : ∀ x, D.Q x) x.1 • z x.1) =
      fun x : D.J.scope c => (h : ∀ x, D.Q x) x.1 • (a c - fun x : D.J.scope c => z x.1) x := by
    funext x
    simp only [act, Pi.sub_apply, smul_sub]
  rw [e]
  obtain ⟨t, ht, htq⟩ := D.exists_lift_Hc h c
  change D.incl c _ ∈ D.Hc c
  rw [D.incl_conj c t _ htq]
  exact mul_mem (mul_mem ht (hz c)) (inv_mem ht)

/-- The zero families of `V_cok` as a submodule. -/
def relSub : Submodule (ZMod p) (∀ c, D.Vloc c) :=
  AddSubgroup.toZModSubmodule p D.relGroup

theorem mem_relSub (a : ∀ c, D.Vloc c) : a ∈ D.relSub ↔ a ∈ D.cokRel := D.mem_relGroup a

/-- The module `V_cok`. -/
abbrev Vcok : Type := (∀ c, D.Vloc c) ⧸ D.relSub

/-- The action of an element of `H̄` on the families, as a linear map. -/
def actLin (h : D.Hbar) : (∀ c, D.Vloc c) →ₗ[ZMod p] (∀ c, D.Vloc c) :=
  AddMonoidHom.toZModLinearMap p
    { toFun := D.act (h : ∀ x, D.Q x)
      map_zero' := by
        funext c x
        exact smul_zero _
      map_add' := fun a b => by
        funext c x
        exact smul_add _ _ _ }

theorem relSub_le_comap (h : D.Hbar) : D.relSub ≤ D.relSub.comap (D.actLin h) := fun a ha =>
  (D.mem_relSub _).mpr (D.act_mem_cokRel h ((D.mem_relSub a).mp ha))

instance : DistribMulAction D.Hbar D.Vcok where
  smul h v := Submodule.mapQ D.relSub D.relSub (D.actLin h) (D.relSub_le_comap h) v
  one_smul v := by
    induction v using Submodule.Quotient.induction_on with
    | _ a =>
      change Submodule.Quotient.mk (D.act ((1 : D.Hbar) : ∀ x, D.Q x) a) =
        Submodule.Quotient.mk a
      refine congrArg _ (funext fun c => funext fun x => ?_)
      exact one_smul (D.Q x.1) (a c x)
  mul_smul g h v := by
    induction v using Submodule.Quotient.induction_on with
    | _ a =>
      change Submodule.Quotient.mk (D.act ((g * h : D.Hbar) : ∀ x, D.Q x) a) =
        Submodule.Quotient.mk (D.act (g : ∀ x, D.Q x) (D.act (h : ∀ x, D.Q x) a))
      refine congrArg _ (funext fun c => funext fun x => ?_)
      exact mul_smul ((g : ∀ x, D.Q x) x.1) ((h : ∀ x, D.Q x) x.1) (a c x)
  smul_zero h := map_zero (Submodule.mapQ D.relSub D.relSub (D.actLin h) (D.relSub_le_comap h))
  smul_add h := map_add (Submodule.mapQ D.relSub D.relSub (D.actLin h) (D.relSub_le_comap h))

/-- The quotient by the zero families is a model of `V_cok`. -/
def cokModel : D.CokModel D.Vcok where
  q := D.relSub.mkQ
  q_surjective := Submodule.mkQ_surjective _
  q_eq_zero_iff a := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact D.mem_relSub a
  q_act _ _ := rfl

variable {D}

theorem finite_A (x : D.J.X) : Finite (D.A x) :=
  have : Finite (Multiplicative (D.A x)) := Finite.of_injective (D.ι x) (D.ι_injective x)
  Finite.of_equiv _ Multiplicative.toAdd

theorem finite_of_cokModel {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [DistribMulAction D.Hbar V] (M : D.CokModel V) : Finite V := by
  have : ∀ x, Finite (D.A x) := finite_A
  exact Finite.of_surjective M.q M.q_surjective

end ShiftedForm

theorem prop_2_5_2_cokModel_exists_proved (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : DistribMulAction D.Hbar V),
      Nonempty (D.CokModel V) :=
  ⟨D.Vcok, inferInstance, inferInstance, inferInstance, ⟨D.cokModel⟩⟩

theorem prop_2_5_2_proved (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction D.Hbar V] (M : D.CokModel V) :
    ∃ Φ : D.Hbar → V, D.IsCocycleOf M Φ ∧ groupCohomology.IsCocycle₁ Φ ∧
      (D.J.Sol.Nonempty ↔ ∃ h : D.Hbar, Φ h = D.cstar M) := by
  have hlift : ∀ h : D.Hbar, ∃ (y : D.J.Assignment) (d : ∀ c, D.Vloc c),
      (∀ x, D.π x (y x) = (h : ∀ x, D.Q x) x) ∧
        ∀ c, D.incl c (d c) * D.J.proj (D.J.scope c) y ∈ D.Hc c := by
    intro h
    choose y hy using fun x => D.π_surjective x ((h : ∀ x, D.Q x) x)
    have hd : ∀ c, ∃ a : D.Vloc c, D.incl c a * D.J.proj (D.J.scope c) y ∈ D.Hc c := by
      intro c
      obtain ⟨t, ht, htq⟩ := D.exists_lift_Hc h c
      have ha : ∀ x : D.J.scope c, ∃ a : D.A x.1,
          D.ι x.1 (Multiplicative.ofAdd a) = t x * (y x.1)⁻¹ := by
        intro x
        have hk : t x * (y x.1)⁻¹ ∈ (D.π x.1).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, htq x, hy x.1, mul_inv_cancel]
        rw [← D.range_ι] at hk
        obtain ⟨a, ha⟩ := hk
        exact ⟨a.toAdd, ha⟩
      choose a ha using ha
      refine ⟨a, ?_⟩
      have e : D.incl c a * D.J.proj (D.J.scope c) y = t := by
        funext x
        change D.ι x.1 (Multiplicative.ofAdd (a x)) * y x.1 = t x
        rw [ha x, inv_mul_cancel_right]
      rwa [e]
    choose d hd using hd
    exact ⟨y, d, hy, hd⟩
  choose y d hy hd using hlift
  have hΦ : D.IsCocycleOf M (fun h => M.q (d h)) := by
    intro h y' d' hy' hd'
    change M.q (d h) = M.q d'
    rw [← sub_eq_zero, ← map_sub, M.q_eq_zero_iff]
    have hz : ∀ x, ∃ a : D.A x, D.ι x (Multiplicative.ofAdd a) = y' x * (y h x)⁻¹ := by
      intro x
      have hk : y' x * (y h x)⁻¹ ∈ (D.π x).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hy' x, hy h x, mul_inv_cancel]
      rw [← D.range_ι] at hk
      obtain ⟨a, ha⟩ := hk
      exact ⟨a.toAdd, ha⟩
    choose z hz using hz
    refine ⟨z, fun c => ?_⟩
    have hyz : D.J.proj (D.J.scope c) y' =
        D.incl c (fun x => z x.1) * D.J.proj (D.J.scope c) (y h) := by
      funext x
      change y' x.1 = D.ι x.1 (Multiplicative.ofAdd (z x.1)) * y h x.1
      rw [hz, inv_mul_cancel_right]
    have h1 := mul_mem (hd h c) (inv_mem (hd' c))
    rw [hyz] at h1
    have e : D.incl c (d h c) * D.J.proj (D.J.scope c) (y h) *
          (D.incl c (d' c) * (D.incl c (fun x => z x.1) *
            D.J.proj (D.J.scope c) (y h)))⁻¹ =
        D.incl c (d h c - (fun x : D.J.scope c => z x.1) - d' c) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, D.incl_add, D.incl_add, D.incl_neg, D.incl_neg]
      group
    rw [e, sub_right_comm] at h1
    exact h1
  refine ⟨fun h => M.q (d h), hΦ, fun g h => ?_, ?_, ?_⟩
  · have key : M.q (d (g * h)) = M.q (d g + D.act (g : ∀ x, D.Q x) (d h)) := by
      refine hΦ (g * h) (y g * y h) _ (fun x => ?_) (fun c => ?_)
      · rw [Pi.mul_apply, map_mul, hy g x, hy h x]
        rfl
      · have e1 : D.incl c (D.act (g : ∀ x, D.Q x) (d h) c) =
            D.J.proj (D.J.scope c) (y g) * D.incl c (d h c) *
              (D.J.proj (D.J.scope c) (y g))⁻¹ :=
          D.incl_conj c (D.J.proj (D.J.scope c) (y g)) _ (fun x => hy g x.1) (d h c)
        have e2 : D.incl c ((d g + D.act (g : ∀ x, D.Q x) (d h)) c) *
              D.J.proj (D.J.scope c) (y g * y h) =
            (D.incl c (d g c) * D.J.proj (D.J.scope c) (y g)) *
              (D.incl c (d h c) * D.J.proj (D.J.scope c) (y h)) := by
          have e3 : D.J.proj (D.J.scope c) (y g * y h) =
              D.J.proj (D.J.scope c) (y g) * D.J.proj (D.J.scope c) (y h) := rfl
          rw [Pi.add_apply, D.incl_add, e1, e3]
          group
        rw [e2]
        exact mul_mem (hd g c) (hd h c)
    change M.q (d (g * h)) = g • M.q (d h) + M.q (d g)
    rw [key, map_add, M.q_act, add_comm]
  · rintro ⟨y0, hy0⟩
    refine ⟨⟨fun x => D.π x (y0 x), D.sol_mem y0 hy0⟩, ?_⟩
    refine hΦ _ y0 (fun c => - D.zstar c) (fun x => rfl) (fun c => ?_)
    have h1 := hy0 c
    rw [D.rel_eq c, Set.mem_smul_set_iff_inv_smul_mem] at h1
    change D.incl c (-(D.zstar c)) * D.J.proj (D.J.scope c) y0 ∈ D.Hc c
    rw [D.incl_neg]
    exact h1
  · rintro ⟨h, hh⟩
    change M.q (d h) = M.q (fun c => - D.zstar c) at hh
    rw [← sub_eq_zero, ← map_sub, M.q_eq_zero_iff] at hh
    obtain ⟨z, hz⟩ := hh
    refine ⟨fun x => D.ι x (Multiplicative.ofAdd (z x)) * y h x, fun c => ?_⟩
    rw [D.rel_eq c, Set.mem_smul_set_iff_inv_smul_mem]
    change (D.incl c (D.zstar c))⁻¹ *
      (D.incl c (fun x => z x.1) * D.J.proj (D.J.scope c) (y h)) ∈ D.Hc c
    have e : D.incl c (-(D.zstar c) + fun x : D.J.scope c => z x.1) =
        D.incl c (-(d h c - -(D.zstar c) - fun x : D.J.scope c => z x.1)) *
          D.incl c (d h c) := by
      rw [← D.incl_add]
      congr 1
      abel
    rw [← mul_assoc, ← D.incl_neg, ← D.incl_add, e, mul_assoc, D.incl_neg]
    exact mul_mem (inv_mem (hz c)) (hd h c)

/-! ## Proposition 2.5(3) -/

namespace ShiftedForm

variable {p : ℕ} {D : ShiftedForm p} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [DistribMulAction D.Hbar V]

/-- The map of `Z x`, for a variable `x` of the scope of `c`, into `V_cok`. -/
noncomputable def componentMap (M : D.CokModel V) (c : D.J.C) (x : D.J.scope c) :
    D.A x.1 →ₗ[ZMod p] V := by
  classical
  exact M.q ∘ₗ (LinearMap.single (ZMod p) (fun c => D.Vloc c) c) ∘ₗ
    (LinearMap.single (ZMod p) (fun x : D.J.scope c => D.A x.1) x)

theorem componentMap_smul (M : D.CokModel V) (c : D.J.C) (x : D.J.scope c) (h : D.Hbar)
    (a : D.A x.1) :
    componentMap M c x ((h : ∀ x, D.Q x) x.1 • a) = h • componentMap M c x a := by
  classical
  unfold componentMap
  simp only [LinearMap.comp_apply]
  rw [← M.q_act]
  refine congrArg M.q (funext fun c' => ?_)
  simp only [LinearMap.single_apply]
  by_cases hc : c' = c
  · subst hc
    funext x'
    change _ = (h : ∀ x, D.Q x) x'.1 • _
    simp only [Pi.single_eq_same]
    by_cases hx : x' = x
    · subst hx
      simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx, smul_zero]
  · funext x'
    change _ = (h : ∀ x, D.Q x) x'.1 • _
    rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc, Pi.zero_apply, smul_zero]

theorem iSup_range_componentMap (M : D.CokModel V) :
    ⨆ i : Σ c : D.J.C, D.J.scope c, LinearMap.range (componentMap M i.1 i.2) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨a, rfl⟩ := M.q_surjective v
  have e : a = ∑ c : D.J.C, ∑ x : D.J.scope c,
      LinearMap.single (ZMod p) (fun c => D.Vloc c) c
        (LinearMap.single (ZMod p) (fun x : D.J.scope c => D.A x.1) x (a c x)) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← map_sum]
    exact congrArg (Pi.single c) (Finset.univ_sum_single (a c)).symm
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  exact Submodule.mem_iSup_of_mem
    (p := fun i : Σ c : D.J.C, D.J.scope c => LinearMap.range (componentMap M i.1 i.2))
    ⟨c, x⟩ ⟨a c x, rfl⟩

end ShiftedForm

theorem prop_2_5_3_proved (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction D.Hbar V] (M : D.CokModel V)
    (W₁ W₂ : Submodule (ZMod p) V)
    (hW₁ : ∀ (h : D.Hbar), ∀ w ∈ W₁, h • w ∈ W₁) (hW₂ : ∀ (h : D.Hbar), ∀ w ∈ W₂, h • w ∈ W₂)
    (hle : W₂ ≤ W₁) (hne : W₂ ≠ W₁)
    (hsimple : ∀ W : Submodule (ZMod p) V, (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
      W₂ ≤ W → W ≤ W₁ → W = W₂ ∨ W = W₁) :
    (∃ x, D.InSupport W₁ W₂ x) ∧
    (∀ x, D.InSupport W₁ W₂ x →
      ∀ h : D.Hbar, (h : ∀ x, D.Q x) x = 1 → ∀ w ∈ W₁, h • w - w ∈ W₂) ∧
    (∀ (N : Subgroup D.Hbar) [N.Normal],
      (N : Set D.Hbar) = {h | ∀ w ∈ W₁, h • w - w ∈ W₂} → pCore p (D.Hbar ⧸ N) = ⊥) := by
  have hnle : ¬ W₁ ≤ W₂ := fun h => hne (le_antisymm hle h)
  refine ⟨?_, ?_, ?_⟩
  · set R : (Σ c : D.J.C, D.J.scope c) → Submodule (ZMod p) V :=
      fun i => LinearMap.range (ShiftedForm.componentMap M i.1 i.2) with hRdef
    have hRinv : ∀ i, Preserved D.Hbar (R i) := by
      rintro i h _ ⟨a, rfl⟩
      exact ⟨_, ShiftedForm.componentMap_smul M i.1 i.2 h a⟩
    obtain ⟨s, ⟨c, x⟩, h1, h2⟩ :=
      exists_step_meeting (ShiftedForm.iSup_range_componentMap M) hnle
    set F := s.sup R with hF
    have hFinv : Preserved D.Hbar F := Preserved.finsetSup s hRinv
    set g := ShiftedForm.componentMap M c x with hg
    have h3 : W₁ ⊓ (F ⊔ R ⟨c, x⟩) ⊔ W₂ = W₁ := by
      have hinv : Preserved D.Hbar (W₁ ⊓ (F ⊔ R ⟨c, x⟩) ⊔ W₂) :=
        (Preserved.inf hW₁ (hFinv.sup (hRinv _))).sup hW₂
      rcases hsimple _ hinv le_sup_right (sup_le inf_le_left hle) with h | h
      · exact absurd (le_sup_left.trans h.le) h2
      · exact h
    have hF2 : Preserved D.Hbar (W₂ ⊔ F) := Preserved.sup hW₂ hFinv
    have hF1 : Preserved D.Hbar (W₁ ⊔ F) := Preserved.sup hW₁ hFinv
    -- the elements of `Z x` that match an element of `W₁`
    let P : Submodule (ZMod p) (W₁ × D.A x.1) :=
      LinearMap.ker ((W₂ ⊔ F).mkQ ∘ₗ
        (W₁.subtype ∘ₗ LinearMap.fst _ _ _ - g ∘ₗ LinearMap.snd _ _ _))
    have hP : ∀ (w : W₁) (a : D.A x.1), (w, a) ∈ P ↔ (w : V) - g a ∈ W₂ ⊔ F := by
      intro w a
      change Submodule.Quotient.mk ((w : V) - g a) = (0 : V ⧸ (W₂ ⊔ F)) ↔ _
      exact Submodule.Quotient.mk_eq_zero _
    have hsurj : LinearMap.range (LinearMap.fst (ZMod p) W₁ (D.A x.1) ∘ₗ P.subtype) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun w => ?_
      have hw : (w : V) ∈ W₁ ⊓ (F ⊔ R ⟨c, x⟩) ⊔ W₂ := by
        rw [h3]
        exact w.2
      obtain ⟨b, hb, w2, hw2, e⟩ := Submodule.mem_sup.mp hw
      obtain ⟨f, hf, r, ⟨a, ha⟩, e'⟩ := Submodule.mem_sup.mp hb.2
      have ha' : g a = r := ha
      have e2 : (w : V) - g a = w2 + f := by
        rw [← e, ← e', ha']
        abel
      refine ⟨⟨(w, a), (hP w a).mpr ?_⟩, rfl⟩
      rw [e2]
      exact Submodule.add_mem_sup hw2 hf
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
    set f : W₁ →ₗ[ZMod p] D.A x.1 :=
      LinearMap.snd (ZMod p) W₁ (D.A x.1) ∘ₗ P.subtype ∘ₗ sec with hfdef
    have hf : ∀ w : W₁, (w : V) - g (f w) ∈ W₂ ⊔ F := by
      intro w
      have h1 : (sec w).1.1 = w := LinearMap.congr_fun hsec w
      have h2 := (hP (sec w).1.1 (sec w).1.2).mp (sec w).2
      rw [h1] at h2
      exact h2
    have hgf : ∀ w : W₁, g (f w) ∈ W₁ ⊔ F := by
      intro w
      have h := Submodule.sub_mem (W₁ ⊔ F) (Submodule.mem_sup_left w.2)
        (sup_le_sup_right hle F (hf w))
      rwa [sub_sub_cancel] at h
    have hUinv : ∀ (T : Submodule (ZMod p) V), Preserved D.Hbar T →
        ∀ (q : D.Q x.1), ∀ u ∈ T.comap g, q • u ∈ T.comap g := by
      intro T hT q u hu
      obtain ⟨h, hh⟩ := D.Hbar_surjective x.1 q
      change g (q • u) ∈ T
      have e : q • u = (h : ∀ x, D.Q x) x.1 • u := by rw [← hh]
      rw [e, hg, ShiftedForm.componentMap_smul]
      exact hT h _ hu
    refine ⟨x.1, (W₁ ⊔ F).comap g, (W₂ ⊔ F).comap g, f,
      Submodule.comap_mono (sup_le_sup_right hle F), hUinv _ hF1, hUinv _ hF2, hgf, ?_, ?_, ?_⟩
    · intro w
      change g (f w) ∈ W₂ ⊔ F ↔ (w : V) ∈ W₂
      constructor
      · intro h
        have hw : (w : V) ∈ W₂ ⊔ F := by
          have h' := Submodule.add_mem _ (hf w) h
          rwa [sub_add_cancel] at h'
        obtain ⟨w2, hw2, b, hb, e⟩ := Submodule.mem_sup.mp hw
        have hbW : b ∈ W₁ := by
          have e' : b = (w : V) - w2 := by rw [← e, add_sub_cancel_left]
          rw [e']
          exact Submodule.sub_mem _ w.2 (hle hw2)
        rw [← e]
        exact Submodule.add_mem _ hw2 (h1 ⟨hbW, hb⟩)
      · intro hw
        have h' := Submodule.sub_mem _ (Submodule.mem_sup_left (T := F) hw) (hf w)
        rwa [sub_sub_cancel] at h'
    · intro u hu
      obtain ⟨w, hw, b, hb, e⟩ := Submodule.mem_sup.mp (show g u ∈ W₁ ⊔ F from hu)
      refine ⟨⟨w, hw⟩, ?_⟩
      change g (f ⟨w, hw⟩ - u) ∈ W₂ ⊔ F
      have e2 : g (f ⟨w, hw⟩ - u) = -(w - g (f ⟨w, hw⟩)) - b := by
        rw [map_sub, ← e]
        abel
      rw [e2]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (hf ⟨w, hw⟩)) (Submodule.mem_sup_right hb)
    · intro h w w' hww
      change g (f w' - (h : ∀ x, D.Q x) x.1 • f w) ∈ W₂ ⊔ F
      have e : g (f w' - (h : ∀ x, D.Q x) x.1 • f w) =
          h • ((w : V) - g (f w)) - ((w' : V) - g (f w')) := by
        rw [map_sub, hg, ShiftedForm.componentMap_smul, smul_sub, hww]
        abel
      rw [e]
      exact Submodule.sub_mem _ (hF2 h _ (hf w)) (hf w')
  · rintro x ⟨U₁, U₂, f, _, _, _, _, hiff, _, heq⟩ h hx w hw
    have h1 := heq h ⟨w, hw⟩ ⟨h • w, hW₁ h w hw⟩ rfl
    rw [hx, one_smul, ← map_sub] at h1
    exact (hiff _).mp h1
  · intro N _ hN
    have hp : p.Prime := Fact.out
    have : Finite V := ShiftedForm.finite_of_cokModel M
    let W₂' : Submodule (ZMod p) W₁ := W₂.comap W₁.subtype
    have hmk : ∀ a b : W₁, (Submodule.Quotient.mk a : W₁ ⧸ W₂') = Submodule.Quotient.mk b ↔
        (a : V) - b ∈ W₂ := fun a b => Submodule.Quotient.eq W₂'
    let act : D.Hbar → W₁ ⧸ W₂' → W₁ ⧸ W₂' := fun h =>
      Quotient.map' (fun w : W₁ => ⟨h • (w : V), hW₁ h w w.2⟩) fun a b hab => by
        rw [Submodule.quotientRel_def] at hab ⊢
        change h • (a : V) - h • (b : V) ∈ W₂
        rw [← smul_sub]
        exact hW₂ h _ hab
    let inst : MulAction D.Hbar (W₁ ⧸ W₂') :=
      { smul := act
        one_smul := fun v => by
          induction v using Submodule.Quotient.induction_on with
          | _ a =>
            exact congrArg Submodule.Quotient.mk (Subtype.ext (one_smul D.Hbar (a : V)))
        mul_smul := fun g h v => by
          induction v using Submodule.Quotient.induction_on with
          | _ a =>
            exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul g h (a : V))) }
    let ρ : D.Hbar →* Equiv.Perm (W₁ ⧸ W₂') := @MulAction.toPermHom D.Hbar _ _ inst
    have hρ : N ≤ ρ.ker := by
      intro n hn
      have hn' : ∀ w ∈ W₁, n • w - w ∈ W₂ := by
        have := (Set.ext_iff.mp hN n).mp hn
        exact this
      refine Equiv.ext fun v => ?_
      induction v using Submodule.Quotient.induction_on with
      | _ a => exact (hmk _ a).mpr (hn' a a.2)
    unfold pCore
    refine iSup_eq_bot.mpr fun ⟨P, hPn, hPp⟩ => ?_
    change P = ⊥
    let M' : Subgroup D.Hbar := P.comap (QuotientGroup.mk' N)
    -- the elements of `W₁` that every element of `P` fixes modulo `W₂`
    let Fix : Submodule (ZMod p) V :=
      { carrier := {w | w ∈ W₁ ∧ ∀ m ∈ M', m • w - w ∈ W₂}
        add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun m hm => by
          rw [smul_add, add_sub_add_comm]
          exact add_mem (ha.2 m hm) (hb.2 m hm)⟩
        zero_mem' := ⟨zero_mem _, fun m _ => by
          rw [smul_zero, sub_zero]
          exact zero_mem _⟩
        smul_mem' := fun z a ha => ⟨Submodule.smul_mem _ z ha.1, fun m hm => by
          have e : m • (z • a) = z • (m • a) :=
            ZMod.map_smul (DistribSMul.toAddMonoidHom V m) z a
          rw [e, ← smul_sub]
          exact Submodule.smul_mem _ z (ha.2 m hm)⟩ }
    have hM' : M'.Normal := Subgroup.Normal.comap hPn _
    have hFinv : ∀ (h : D.Hbar), ∀ w ∈ Fix, h • w ∈ Fix := by
      intro h w hw
      refine ⟨hW₁ h w hw.1, fun m hm => ?_⟩
      have hm' : h⁻¹ * m * h ∈ M' := by
        have := hM'.conj_mem m hm h⁻¹
        rwa [inv_inv] at this
      have e : m • (h • w) - h • w = h • ((h⁻¹ * m * h) • w - w) := by
        rw [smul_sub, ← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]
      rw [e]
      exact hW₂ h _ (hw.2 _ hm')
    have hW₂F : W₂ ≤ Fix := fun w hw => ⟨hle hw, fun m _ => sub_mem (hW₂ m w hw) hw⟩
    have hFix : Fix = W₁ := by
      refine (hsimple Fix hFinv hW₂F fun w hw => hw.1).resolve_left fun heq => ?_
      let ρ' : D.Hbar ⧸ N →* Equiv.Perm (W₁ ⧸ W₂') := QuotientGroup.lift N ρ hρ
      let instP : MulAction P (W₁ ⧸ W₂') := MulAction.compHom _ (ρ'.comp P.subtype)
      have hdvd : p ∣ Nat.card (W₁ ⧸ W₂') := by
        obtain ⟨w, hw, hw2⟩ := SetLike.not_le_iff_exists.mp hnle
        have hne0 : (Submodule.Quotient.mk ⟨w, hw⟩ : W₁ ⧸ W₂') ≠ 0 := fun h =>
          hw2 ((Submodule.Quotient.mk_eq_zero W₂').mp h)
        have hord : addOrderOf (Submodule.Quotient.mk ⟨w, hw⟩ : W₁ ⧸ W₂') = p :=
          addOrderOf_eq_prime (ZModModule.char_nsmul_eq_zero p _) hne0
        have h := addOrderOf_dvd_natCard (Submodule.Quotient.mk ⟨w, hw⟩ : W₁ ⧸ W₂')
        rwa [hord] at h
      have h0 : (0 : W₁ ⧸ W₂') ∈ MulAction.fixedPoints P (W₁ ⧸ W₂') := by
        intro m
        obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective N (m : D.Hbar ⧸ N)
        change ρ' (m : D.Hbar ⧸ N) 0 = 0
        rw [← hh]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (smul_zero h))
      have : Finite (W₁ ⧸ W₂') := Finite.of_surjective W₂'.mkQ (Submodule.mkQ_surjective _)
      obtain ⟨b, hb, hb0⟩ :=
        hPp.exists_fixed_point_of_prime_dvd_card_of_fixed_point (W₁ ⧸ W₂') hdvd h0
      induction b using Submodule.Quotient.induction_on with
      | _ a =>
        have haF : (a : V) ∈ Fix := by
          refine ⟨a.2, fun m hm => ?_⟩
          have h := hb ⟨QuotientGroup.mk' N m, hm⟩
          change ρ' (QuotientGroup.mk' N m) (Submodule.Quotient.mk a) =
            Submodule.Quotient.mk a at h
          exact (hmk _ a).mp h
        rw [heq] at haF
        exact hb0 ((Submodule.Quotient.mk_eq_zero W₂').mpr haF).symm
    refine (Subgroup.eq_bot_iff_forall P).mpr fun m hm => ?_
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N m
    have hmem : h ∈ (N : Set D.Hbar) := by
      rw [hN]
      intro w hw
      have hwF : w ∈ Fix := by
        rw [hFix]
        exact hw
      exact hwF.2 h hm
    exact (QuotientGroup.eq_one_iff h).mpr hmem

theorem lem_3_1_instance_proved (p : ℕ) [Fact p.Prime] (J : Instance) (_hJ : J.IsCoset)
    [∀ x, Group.IsSolvable (J.K x)] (Q R : ∀ x, Subgroup (J.K x))
    (hQ : ∀ x, IsSylowIn p (Q x) ⊤) (hR : ∀ x, IsHallPrimeIn p (R x) ⊤)
    (H : Subgroup J.Assignment) (hH : J.Sol = (H : Set J.Assignment)) :
    ∃ (g : J.Assignment) (P R' : Subgroup J.Assignment),
      (P : Set J.Assignment) * (R' : Set J.Assignment) =
        (H.map (MulAut.conj g).toMonoidHom : Set J.Assignment) ∧
      P ≤ Subgroup.pi Set.univ Q ∧ R' ≤ Subgroup.pi Set.univ R ∧
      IsSylowIn p P (H.map (MulAut.conj g).toMonoidHom) ∧
      IsHallPrimeIn p R' (H.map (MulAut.conj g).toMonoidHom) ∧
      ((J.conj g).restrictDomains Q).Sol =
        {y | (fun x => ((y x : Q x) : J.K x)) ∈ P} := by
  obtain ⟨g, P, R', h1, h2, h3, h4, h5, h6⟩ := lem_3_1_proved p J.K Q R hQ hR H
  refine ⟨g, P, R', h1, h2, h3, h4, h5, ?_⟩
  ext y
  set u : J.Assignment := fun x => (show Q x from y x).1 with hu
  have hpi : u ∈ Subgroup.pi Set.univ Q := fun x _ => (show Q x from y x).2
  have hconj : u ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * u * g ∈ J.Sol := by
    rw [hH, SetLike.mem_coe]
    constructor
    · rintro ⟨v, hv, e⟩
      have e' : g * v * g⁻¹ = u := e
      have e2 : g⁻¹ * u * g = v := by
        rw [← e']
        group
      rwa [e2]
    · intro h
      refine ⟨_, h, ?_⟩
      change g * (g⁻¹ * u * g) * g⁻¹ = u
      group
  change y ∈ ((J.conj g).restrictDomains Q).Sol ↔ u ∈ P
  rw [← h6, Subgroup.mem_inf, and_iff_left hpi, hconj]
  refine forall_congr' fun c => ?_
  change (∃ t ∈ J.rel c, J.proj (J.scope c) g * t * (J.proj (J.scope c) g)⁻¹ =
    J.proj (J.scope c) u) ↔ J.proj (J.scope c) (g⁻¹ * u * g) ∈ J.rel c
  have e : J.proj (J.scope c) (g⁻¹ * u * g) =
      (J.proj (J.scope c) g)⁻¹ * J.proj (J.scope c) u * J.proj (J.scope c) g := rfl
  rw [e]
  constructor
  · rintro ⟨t, ht, h⟩
    have e2 : (J.proj (J.scope c) g)⁻¹ * J.proj (J.scope c) u * J.proj (J.scope c) g = t := by
      rw [← h]
      group
    rwa [e2]
  · intro h
    exact ⟨_, h, by group⟩

end CosetCSP
