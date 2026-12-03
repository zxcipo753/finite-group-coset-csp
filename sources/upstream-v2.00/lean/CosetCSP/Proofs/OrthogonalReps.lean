/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.TensorBound
import CosetCSP.Proofs.PermBounds

/-!
# Families of perfect normal subgroups acting in small dimension

Let `J_i` be perfect normal subgroups of a finite group which generate it and whose pairwise
commutators are solvable. Take as an input that, over an algebraically closed field of
characteristic `p`, such commutators act as `p`-groups in dimension at most `15` (`Core`). Then
the subgroups `J_i`, `J_j` commute on every irreducible representation of that dimension; an
irreducible representation on which `t` of them act non-trivially has dimension at least `2 ^ t`;
and in every representation of dimension `n ≤ 15` at most `n / 2` of them act non-trivially.
-/

namespace CosetCSP

namespace OrthoAux

open scoped commutatorElement

variable {k : Type} [Field k]
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module k V]

/-- `W` is invariant under the representation `ρ`. -/
def Inv (ρ : Representation k G V) (W : Submodule k V) : Prop := ∀ g : G, ∀ w ∈ W, ρ g w ∈ W

/-- Every element of `J` fixes every vector. -/
def Fixes (ρ : Representation k G V) (J : Subgroup G) : Prop := ∀ a ∈ J, ∀ v : V, ρ a v = v

/-- The representation on an invariant subspace. -/
def subRep (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W) :
    Representation k G W where
  toFun g := (ρ g).restrict (h g)
  map_one' := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp [LinearMap.restrict_apply]
  map_mul' g g' := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp [LinearMap.restrict_apply]

@[simp]
theorem subRep_coe (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W) (g : G) (w : W) :
    (subRep ρ W h g w : V) = ρ g w := rfl

/-- The representation on the quotient by an invariant subspace. -/
def quotRep (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W) :
    Representation k G (V ⧸ W) where
  toFun g := W.mapQ W (ρ g) fun w hw => h g w hw
  map_one' := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ v => simp [Submodule.mapQ_apply]
  map_mul' g g' := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ v => simp [Submodule.mapQ_apply]

@[simp]
theorem quotRep_mk (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W) (g : G) (v : V) :
    quotRep ρ W h g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := rfl

theorem fixes_sub_iff (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W)
    (J : Subgroup G) : Fixes (subRep ρ W h) J ↔ ∀ a ∈ J, ∀ w ∈ W, ρ a w = w := by
  constructor
  · intro hf a ha w hw
    exact congrArg Subtype.val (hf a ha ⟨w, hw⟩)
  · intro hf a ha w
    exact Subtype.ext (hf a ha w w.2)

theorem fixes_quot_iff (ρ : Representation k G V) (W : Submodule k V) (h : Inv ρ W)
    (J : Subgroup G) : Fixes (quotRep ρ W h) J ↔ ∀ a ∈ J, ∀ v : V, ρ a v - v ∈ W := by
  constructor
  · intro hf a ha v
    have := hf a ha (Submodule.Quotient.mk v)
    rwa [quotRep_mk, Submodule.Quotient.eq] at this
  · intro hf a ha x
    induction x using Submodule.Quotient.induction_on with
    | _ v => rw [quotRep_mk, Submodule.Quotient.eq]; exact hf a ha v

/-- A perfect group that fixes a subspace pointwise and acts trivially on the quotient acts
trivially, in prime characteristic. -/
theorem fixes_of_filtration (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]
    (ρ : Representation k G V) (J : Subgroup G) (hJ : ⁅J, J⁆ = J) (W : Submodule k V)
    (h1 : ∀ a ∈ J, ∀ w ∈ W, ρ a w = w) (h2 : ∀ a ∈ J, ∀ v : V, ρ a v - v ∈ W) :
    Fixes ρ J := by
  have hpow : ∀ a ∈ J, ∀ (m : ℕ) (v : V), ρ (a ^ m) v = v + (m : k) • (ρ a v - v) := by
    intro a ha m v
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, map_smul,
        h1 a ha _ (h2 a ha v), Nat.cast_succ, add_smul, one_smul]
      abel
  let f : J →* (Module.End k V)ˣ := (MonoidHom.toHomUnits ρ).comp J.subtype
  have hf : IsPGroup p f.range := by
    rintro ⟨_, a, rfl⟩
    refine ⟨1, Subtype.ext (Units.ext (LinearMap.ext fun v => ?_))⟩
    have h := hpow a a.2 p v
    rw [CharP.cast_eq_zero, zero_smul, add_zero, map_pow] at h
    simpa [f] using h
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Group.IsSolvable f.range := by
    have := hf.isNilpotent
    infer_instance
  intro a ha v
  have h := PermBoundAux.trivial_of_perfect_solvable
    (PermBoundAux.perfect_range (PermBoundAux.perfect_type hJ) f) ⟨f ⟨a, ha⟩, _, rfl⟩
  have h' := congrArg (fun u : f.range => ((u : (Module.End k V)ˣ) : Module.End k V) v) h
  simpa [f] using h'

/-- A finite group of operators of `p`-power order on a non-zero space of characteristic `p`
has a non-zero fixed vector. -/
theorem exists_fixed (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G] [Nontrivial V]
    (ρ : Representation k G V) (N : Subgroup G) (hN : ∀ n ∈ N, ∃ e : ℕ, ρ n ^ p ^ e = 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ n ∈ N, ρ n v = v := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let f : N →* (Module.End k V)ˣ := (MonoidHom.toHomUnits ρ).comp N.subtype
  have hf : IsPGroup p f.range := by
    rintro ⟨_, n, rfl⟩
    obtain ⟨e, he⟩ := hN n n.2
    exact ⟨e, Subtype.ext (Units.ext (by simpa [f] using he))⟩
  have hp0 : ∀ x : V, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  let A : AddSubgroup V := AddSubgroup.closure (Set.range fun n : N => ρ n v₀)
  have : Finite A := by
    have : Finite (Set.range fun n : N => ρ n v₀) := (Set.finite_range _).to_subtype
    have : AddGroup.FG A := AddGroup.closure_finite_fg _
    refine AddCommGroup.finite_of_fg_isAddTorsion A fun x => ?_
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p, (Fact.out : p.Prime).pos, Subtype.ext (hp0 x)⟩
  have hstab : ∀ (n : N) (x : V), x ∈ A → ρ n x ∈ A := by
    intro n x hx
    have : A ≤ A.comap (ρ (n : G)).toAddMonoidHom := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨m, rfl⟩
      refine AddSubgroup.subset_closure ⟨n * m, ?_⟩
      simp [Module.End.mul_apply]
    exact this hx
  have hmem : ∀ (u : f.range) (x : V), x ∈ A → (u : (Module.End k V)ˣ).val x ∈ A := by
    rintro ⟨_, n, rfl⟩ x hx
    exact hstab n x hx
  let act : MulAction f.range A :=
    { smul := fun u x => ⟨(u : (Module.End k V)ˣ).val x, hmem u x x.2⟩
      one_smul := fun x => Subtype.ext rfl
      mul_smul := fun _ _ x => Subtype.ext rfl }
  have hv₀A : v₀ ∈ A := AddSubgroup.subset_closure ⟨1, by simp⟩
  have hdvd : p ∣ Nat.card A := by
    have hord : addOrderOf (⟨v₀, hv₀A⟩ : A) = p :=
      addOrderOf_eq_prime (Subtype.ext (hp0 v₀)) fun h => hv₀ (congrArg Subtype.val h)
    have h := addOrderOf_dvd_natCard (⟨v₀, hv₀A⟩ : A)
    rwa [hord] at h
  have h0 : (0 : A) ∈ MulAction.fixedPoints f.range A := fun u =>
    Subtype.ext (map_zero (u : (Module.End k V)ˣ).val)
  obtain ⟨b, hb, hb0⟩ := hf.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hdvd h0
  refine ⟨b, fun h => hb0 (Subtype.ext h.symm), fun n hn => ?_⟩
  exact congrArg Subtype.val (hb ⟨f ⟨n, hn⟩, _, rfl⟩)

/-- The input on pairs: over any representation of dimension at most `15`, the elements of order
prime to `p` of the commutator of such a pair act trivially. -/
def Core (k : Type) [Field k] (G : Type) [Group G] (p : ℕ) : Prop :=
  ∀ J K : Subgroup G, PermBoundAux.Pair J K → ∀ (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V], Module.finrank k V ≤ 15 → ∀ ρ : Representation k G V,
    ∀ g ∈ ⁅J, K⁆, (orderOf g).Coprime p → ρ g = 1

/-- Perfect normal subgroups with solvable pairwise commutators which generate the group. -/
structure Family {ι : Type} (J : ι → Subgroup G) : Prop where
  perf : ∀ i, ⁅J i, J i⁆ = J i
  normal : ∀ i, (J i).Normal
  solv : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup G)
  gen : ⨆ i, J i = ⊤

variable {ι : Type} {J : ι → Subgroup G}

/-- The members of the family which act non-trivially. -/
def active (ρ : Representation k G V) (J : ι → Subgroup G) : Set ι := {i | ¬ Fixes ρ (J i)}

/-- Two members of the family commute on an irreducible representation of dimension at most
`15`. -/
theorem commute_of_irreducible (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]
    (hcore : Core k G p) (hJ : Family J) [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤)
    (hdim : Module.finrank k V ≤ 15) {i j : ι} (hij : i ≠ j) {a b : G} (ha : a ∈ J i)
    (hb : b ∈ J j) : ρ a * ρ b = ρ b * ρ a := by
  have := hJ.normal i
  have := hJ.normal j
  have hpair : PermBoundAux.Pair (J i) (J j) :=
    ⟨hJ.perf i, hJ.perf j, fun k _ x hx => (hJ.normal i).conj_mem x hx k,
      fun x _ y hy => (hJ.normal j).conj_mem y hy x, hJ.solv i j hij⟩
  have hN : ∀ n ∈ ⁅J i, J j⁆, ∃ e : ℕ, ρ n ^ p ^ e = 1 := by
    intro n hn
    have hfin : orderOf n ≠ 0 := (orderOf_pos n).ne'
    obtain ⟨e, m, hm, hnm⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hfin p (Fact.out : p.Prime).ne_one
    refine ⟨e, ?_⟩
    have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hord : orderOf (n ^ p ^ e) = m := by
      rw [orderOf_pow_of_dvd hpe (hnm ▸ dvd_mul_right _ _), hnm,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpe)]
    have := hcore (J i) (J j) hpair V hdim ρ (n ^ p ^ e) (pow_mem hn _) (by
      rw [hord]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm)
    rwa [map_pow] at this
  obtain ⟨v, hv, hfix⟩ := exists_fixed p ρ _ hN
  let F : Submodule k V :=
    { carrier := {w | ∀ n ∈ ⁅J i, J j⁆, ρ n w = w}
      add_mem' := fun hx hy n hn => by rw [map_add, hx n hn, hy n hn]
      zero_mem' := fun n _ => map_zero _
      smul_mem' := fun c x hx n hn => by rw [map_smul, hx n hn] }
  have hF : Inv ρ F := by
    intro g w hw n hn
    have hconj : g⁻¹ * n * g ∈ ⁅J i, J j⁆ := by
      have := (inferInstance : (⁅J i, J j⁆).Normal).conj_mem n hn g⁻¹
      rwa [inv_inv] at this
    have h := congrArg (ρ g) (hw _ hconj)
    rw [← Module.End.mul_apply, ← map_mul] at h
    rw [← Module.End.mul_apply, ← map_mul]
    rwa [show g * (g⁻¹ * n * g) = n * g by group] at h
  have htop : F = ⊤ := (hirr F hF).resolve_left fun h => hv (by
    have : v ∈ F := hfix
    rwa [h, Submodule.mem_bot] at this)
  have hcomm : ρ ⁅a, b⁆ = 1 := by
    refine LinearMap.ext fun w => ?_
    have : w ∈ F := htop ▸ Submodule.mem_top
    exact this _ (Subgroup.commutator_mem_commutator ha hb)
  have h : ⁅a, b⁆ * (b * a) = a * b := by
    rw [commutatorElement_def]
    group
  rw [← map_mul, ← map_mul, ← h, map_mul, hcomm, one_mul]

/-- An irreducible representation of dimension at most `15` on which `t` members of the family
act non-trivially has dimension at least `2 ^ t`. -/
theorem two_pow_active_le [IsAlgClosed k] [Finite ι] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Finite G] (hcore : Core k G p) (hJ : Family J) [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤)
    (hdim : Module.finrank k V ≤ 15) :
    2 ^ (active ρ J).ncard ≤ Module.finrank k V := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  refine TensorBoundAux.two_pow_le_finrank _ V (fun i => ρ '' (J i : Set G)) ?_ ?_ ?_
  · rintro i - j - hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact commute_of_irreducible p hcore hJ ρ hirr hdim hij ha hb
  · intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    by_contra h
    push Not at h
    refine hi fun a ha v => ?_
    have := PermBoundAux.hom_trivial_of_commute (PermBoundAux.perfect_type (hJ.perf i))
      ((MonoidHom.toHomUnits ρ).comp (J i).subtype) (fun x y => Units.ext (by
        simpa using h _ ⟨x, x.2, rfl⟩ _ ⟨y, y.2, rfl⟩)) ⟨a, ha⟩
    have h' := congrArg (fun u : (Module.End k V)ˣ => (u : Module.End k V) v) this
    simpa using h'
  · intro W hW
    refine hirr W fun g => ?_
    let S : Subgroup G :=
      { carrier := {g | (∀ w ∈ W, ρ g w ∈ W) ∧ ∀ w ∈ W, ρ g⁻¹ w ∈ W}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · rw [map_mul]; exact hx.1 _ (hy.1 w hw)
          · rw [mul_inv_rev, map_mul]; exact hy.2 _ (hx.2 w hw)
        inv_mem' := fun {x} hx => ⟨hx.2, by simpa using hx.1⟩ }
    have hS : ⨆ i, J i ≤ S := by
      refine iSup_le fun i a ha => ?_
      by_cases hi : i ∈ active ρ J
      · have hi' : i ∈ (Set.toFinite (active ρ J)).toFinset := (Set.Finite.mem_toFinset _).mpr hi
        exact ⟨fun w hw => hW i hi' _ ⟨a, ha, rfl⟩ w hw,
          fun w hw => hW i hi' _ ⟨a⁻¹, inv_mem ha, rfl⟩ w hw⟩
      · have hfix : Fixes ρ (J i) := not_not.mp hi
        exact ⟨fun w hw => by rwa [hfix a ha], fun w hw => by rwa [hfix _ (inv_mem ha)]⟩
    exact (hS (hJ.gen ▸ Subgroup.mem_top g)).1

theorem two_mul_le_two_pow (t : ℕ) (ht : 1 ≤ t) : 2 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ]
    omega

/-- In a representation of dimension `n ≤ 15` at most `n / 2` members of the family act
non-trivially. -/
theorem two_mul_active_le [IsAlgClosed k] [Finite ι] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Finite G] (hcore : Core k G p) (hJ : Family J) (n : ℕ) (hn : n ≤ 15) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), Module.finrank k V = n → 2 * (active ρ J).ncard ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ hV
    rcases subsingleton_or_nontrivial V with hs | hnt
    · have : active ρ J = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi => hi fun a _ v => Subsingleton.elim _ _
      simp [this]
    by_cases hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤
    · have h := two_pow_active_le p hcore hJ ρ hirr (hV ▸ hn)
      rcases Nat.eq_zero_or_pos (active ρ J).ncard with h0 | h0
      · omega
      · exact (two_mul_le_two_pow _ h0).trans (hV ▸ h)
    push Not at hirr
    obtain ⟨W, hW, hW0, hW1⟩ := hirr
    have hsum := Submodule.finrank_quotient_add_finrank W
    have hWpos : 0 < Module.finrank k W :=
      Nat.pos_of_ne_zero fun h => hW0 (Submodule.finrank_eq_zero.mp h)
    have hWlt : Module.finrank k W < Module.finrank k V := Submodule.finrank_lt hW1
    have h1 := ih (Module.finrank k W) (by omega) (by omega) W (subRep ρ W hW) rfl
    have h2 := ih (Module.finrank k (V ⧸ W)) (by omega) (by omega) (V ⧸ W) (quotRep ρ W hW) rfl
    have hsub : active ρ J ⊆ active (subRep ρ W hW) J ∪ active (quotRep ρ W hW) J := by
      intro i hi
      by_contra h
      rw [Set.mem_union, not_or] at h
      refine hi (fixes_of_filtration p ρ (J i) (hJ.perf i) W ?_ ?_)
      · exact (fixes_sub_iff ρ W hW _).mp (not_not.mp h.1)
      · exact (fixes_quot_iff ρ W hW _).mp (not_not.mp h.2)
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega

end OrthoAux

end CosetCSP
