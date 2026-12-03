/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.MixedFamilies

/-!
# Automorphism groups of small groups which are not simple

* `isSolvable_mulAut_of_isCyclic`: the automorphism group of a cyclic group is solvable.
* `isSolvable_mulAut_of_selfCentralizing`: let `P` be a characteristic subgroup of a finite group
  `G` which contains its centralizer and has at most four non-trivial cyclic subgroups. Then
  `Aut(G)` is solvable.
* `isSolvable_mulAut_of_smallCore`: the same if `P` has odd order at most `9` (then it has at most
  four non-trivial cyclic subgroups), as for the symmetric group of degree three.
* `isSolvable_mulAut_prod_quotient_inner`: for a finite simple group `T` which is not
  commutative, the quotient of `Aut(T × T)` by the inner automorphisms is solvable, given
  Schreier's conjecture.
* `solves_mulAut_cyclic_proved`, `solves_mulAut_smallCore_proved`, `solves_mulAut_prod_proved`:
  the coset instances over these automorphism groups are solved at every arity.
-/

namespace CosetCSP

namespace SmallAutAux

/-! ## Automorphisms which keep every cyclic subgroup -/

/-- Two automorphisms which map every element to a power of itself commute. -/
theorem commute_of_keeps_zpowers {G : Type*} [Group G] (α β : MulAut G)
    (hα : ∀ x, α x ∈ Subgroup.zpowers x) (hβ : ∀ x, β x ∈ Subgroup.zpowers x) :
    α * β = β * α := by
  refine MulEquiv.ext fun x => ?_
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hα x)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hβ x)
  calc α (β x) = α (x ^ b) := by rw [hb]
    _ = (x ^ a) ^ b := by rw [map_zpow, ha]
    _ = (x ^ b) ^ a := by rw [← zpow_mul, ← zpow_mul, mul_comm]
    _ = β (x ^ a) := by rw [map_zpow, hb]
    _ = β (α x) := by rw [ha]

/-! ## A characteristic subgroup which contains its centralizer -/

/-- Restriction of automorphisms to a characteristic subgroup. -/
def restrictAut {G : Type*} [Group G] (P : Subgroup G) [P.Characteristic] :
    MulAut G →* MulAut P where
  toFun α := (α.subgroupMap P).trans
    (MulEquiv.subgroupCongr (Subgroup.characteristic_iff_map_eq.mp inferInstance α))
  map_one' := MulEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext rfl

@[simp] theorem restrictAut_apply {G : Type*} [Group G] (P : Subgroup G) [P.Characteristic]
    (α : MulAut G) (x : P) : (restrictAut P α x : G) = α x := rfl

/-- Two automorphisms which fix every element of a normal subgroup containing its centralizer
commute. -/
theorem commute_of_fixes {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    (hC : Subgroup.centralizer (P : Set G) ≤ P) (α β : MulAut G) (hα : ∀ x ∈ P, α x = x)
    (hβ : ∀ x ∈ P, β x = x) : α * β = β * α := by
  have shift : ∀ γ : MulAut G, (∀ x ∈ P, γ x = x) → ∀ g : G,
      g⁻¹ * γ g ∈ Subgroup.centralizer (P : Set G) := by
    intro γ hγ g
    refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
    have h1 : γ (g * x * g⁻¹) = g * x * g⁻¹ :=
      hγ _ ((inferInstance : P.Normal).conj_mem x hx g)
    rw [map_mul, map_mul, map_inv, hγ x hx] at h1
    calc x * (g⁻¹ * γ g) = g⁻¹ * (g * x * g⁻¹) * γ g := by group
      _ = g⁻¹ * (γ g * x * (γ g)⁻¹) * γ g := by rw [h1]
      _ = g⁻¹ * γ g * x := by group
  refine MulEquiv.ext fun g => ?_
  have hz := shift α hα g
  have hw := shift β hβ g
  have e1 : α g = g * (g⁻¹ * α g) := (mul_inv_cancel_left g (α g)).symm
  have e2 : β g = g * (g⁻¹ * β g) := (mul_inv_cancel_left g (β g)).symm
  have hzw : g⁻¹ * α g * (g⁻¹ * β g) = g⁻¹ * β g * (g⁻¹ * α g) :=
    (Subgroup.mem_centralizer_iff.mp hw _ (hC hz))
  calc α (β g) = α (g * (g⁻¹ * β g)) := by rw [← e2]
    _ = g * (g⁻¹ * α g) * (g⁻¹ * β g) := by rw [map_mul, hα _ (hC hw), ← e1]
    _ = g * (g⁻¹ * β g) * (g⁻¹ * α g) := by rw [mul_assoc, hzw, ← mul_assoc]
    _ = β (g * (g⁻¹ * α g)) := by rw [map_mul, hβ _ (hC hz), ← e2]
    _ = β (α g) := by rw [← e1]

/-- A group of odd order at most `9` has at most four non-trivial cyclic subgroups. -/
theorem card_cyclic_le_four {G : Type*} [Group G] [Finite G] (P : Subgroup G)
    (hodd : Odd (Nat.card P)) (h9 : Nat.card P ≤ 9) :
    Nat.card {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} ≤ 4 := by
  have gen : ∀ C : {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C},
      ∃ g : G, Subgroup.zpowers g = C.1 := by
    intro C
    have := C.2.2.2
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C.1)
    refine ⟨g.1, le_antisymm (Subgroup.zpowers_le.mpr g.2) fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
  choose g hg using gen
  have hmem : ∀ C, g C ∈ P := fun C =>
    C.2.1 ((hg C).le (Subgroup.mem_zpowers (g C)))
  have hne : ∀ C, g C ≠ 1 := fun C e => C.2.2.1 (by rw [← hg C, e, Subgroup.zpowers_one_eq_bot])
  -- a generator is not its own inverse
  have hinv : ∀ C, g C ≠ (g C)⁻¹ := by
    intro C e
    have h2 : orderOf (g C) ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      rw [pow_two]
      nth_rewrite 2 [e]
      exact mul_inv_cancel _)
    have hP : orderOf (g C) ∣ Nat.card P := by
      have := orderOf_dvd_natCard (⟨g C, hmem C⟩ : P)
      rwa [Subgroup.orderOf_mk] at this
    have h1 : orderOf (g C) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
      · exact h
      · rw [h] at hP
        exact absurd (even_iff_two_dvd.mpr hP) (Nat.not_even_iff_odd.mpr hodd)
    exact hne C (orderOf_eq_one_iff.mp h1)
  -- the identity, the generators and their inverses are different elements of `P`
  let sign : Bool → G → G := fun s x => bif s then x⁻¹ else x
  have hz : ∀ (s : Bool) (x : G), Subgroup.zpowers (sign s x) = Subgroup.zpowers x := by
    intro s x
    cases s
    · rfl
    · exact Subgroup.zpowers_inv
  let F : Option ({C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} × Bool) → P := fun o =>
    match o with
    | none => 1
    | some (C, s) => ⟨sign s (g C), by
        cases s
        · exact hmem C
        · exact inv_mem (hmem C)⟩
  have hsne : ∀ C s, sign s (g C) ≠ 1 := by
    intro C s e
    cases s
    · exact hne C e
    · exact hne C (inv_eq_one.mp e)
  have hF : Function.Injective F := by
    rintro (_ | ⟨C, s⟩) (_ | ⟨D, t⟩) e
    · rfl
    · exact absurd (congrArg Subtype.val e).symm (hsne D t)
    · exact absurd (congrArg Subtype.val e) (hsne C s)
    · have e' : sign s (g C) = sign t (g D) := congrArg Subtype.val e
      have hCD : C = D := Subtype.ext (by
        rw [← hg C, ← hg D, ← hz s (g C), ← hz t (g D), e'])
      subst hCD
      have hst : s = t := by
        cases s <;> cases t
        · rfl
        · exact absurd e' (hinv C)
        · exact absurd e'.symm (hinv C)
        · rfl
      rw [hst]
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Finite.card_option, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at hcard
  omega

/-! ## The square of a simple group -/

variable {T : Type} [Group T]

/-- A normal subgroup of `T × T` with an element which is not trivial in one coordinate contains
that factor, if `T` is simple and not commutative. -/
theorem range_le_of_coordinate [IsSimpleGroup T] (hcen : Subgroup.center T = ⊥)
    (M : Subgroup (T × T)) [M.Normal] (i : T →* T × T) (π : T × T →* T)
    (hcomm : ∀ (t : T) (x : T × T),
      i t * x * (i t)⁻¹ * x⁻¹ = i (t * π x * t⁻¹ * (π x)⁻¹))
    (m : T × T) (hm : m ∈ M) (hm1 : π m ≠ 1) : i.range ≤ M := by
  obtain ⟨t, ht⟩ : ∃ t : T, t * π m * t⁻¹ * (π m)⁻¹ ≠ 1 := by
    by_contra h
    refine hm1 ((Subgroup.eq_bot_iff_forall _).mp hcen _ ?_)
    refine Subgroup.mem_center_iff.mpr fun t => ?_
    have h1 : t * π m * t⁻¹ * (π m)⁻¹ = 1 := not_not.mp fun e => h ⟨t, e⟩
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  have h1 : t * π m * t⁻¹ * (π m)⁻¹ ∈ M.comap i := by
    rw [Subgroup.mem_comap, ← hcomm]
    exact mul_mem ((inferInstance : M.Normal).conj_mem m hm (i t)) (inv_mem hm)
  rcases (inferInstance : (M.comap i).Normal).eq_bot_or_eq_top with h | h
  · rw [h, Subgroup.mem_bot] at h1
    exact absurd h1 ht
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ M.comap i := h ▸ Subgroup.mem_top x
    exact hx

/-- A non-trivial normal subgroup of `T × T` contains one of the two factors. -/
theorem factor_le [IsSimpleGroup T] (hcen : Subgroup.center T = ⊥) (M : Subgroup (T × T))
    [M.Normal] (hM : M ≠ ⊥) :
    (MonoidHom.snd T T).ker ≤ M ∨ (MonoidHom.fst T T).ker ≤ M := by
  obtain ⟨m, hm, hm1⟩ : ∃ m ∈ M, m ≠ 1 := by
    by_contra h
    exact hM ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
      not_not.mp fun e => h ⟨x, hx, e⟩)
  by_cases h : m.1 = 1
  · have h2 : m.2 ≠ 1 := fun e => hm1 (Prod.ext h e)
    have h3 := range_le_of_coordinate hcen M (MonoidHom.inr T T) (MonoidHom.snd T T)
      (fun t x => Prod.ext (by simp) (by simp)) m hm h2
    refine Or.inr fun x hx => h3 ⟨x.2, Prod.ext ?_ rfl⟩
    exact (MonoidHom.mem_ker.mp hx).symm
  · have h3 := range_le_of_coordinate hcen M (MonoidHom.inl T T) (MonoidHom.fst T T)
      (fun t x => Prod.ext (by simp) (by simp)) m hm h
    refine Or.inl fun x hx => h3 ⟨x.1, Prod.ext rfl ?_⟩
    exact (MonoidHom.mem_ker.mp hx).symm

theorem card_factor_snd : Nat.card (MonoidHom.snd T T).ker = Nat.card T :=
  Nat.card_congr
    { toFun := fun x => x.1.1
      invFun := fun t => ⟨(t, 1), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.mp x.2).symm)
      right_inv := fun _ => rfl }

theorem card_factor_fst : Nat.card (MonoidHom.fst T T).ker = Nat.card T :=
  Nat.card_congr
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(1, t), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp x.2).symm rfl)
      right_inv := fun _ => rfl }

/-- An automorphism of `T × T` permutes the two factors. -/
theorem factor_map [Finite T] [IsSimpleGroup T] (hcen : Subgroup.center T = ⊥)
    (α : MulAut (T × T)) (M : Subgroup (T × T))
    (hM : M = (MonoidHom.snd T T).ker ∨ M = (MonoidHom.fst T T).ker) :
    M.map α.toMonoidHom = (MonoidHom.snd T T).ker ∨
      M.map α.toMonoidHom = (MonoidHom.fst T T).ker := by
  have hn : M.Normal := by
    rcases hM with rfl | rfl <;> infer_instance
  have hcard : Nat.card M = Nat.card T := by
    rcases hM with rfl | rfl
    · exact card_factor_snd
    · exact card_factor_fst
  have : (M.map α.toMonoidHom).Normal := hn.map _ α.surjective
  have hcard' : Nat.card (M.map α.toMonoidHom) = Nat.card T :=
    (Nat.card_congr (M.equivMapOfInjective α.toMonoidHom α.injective).toEquiv).symm.trans hcard
  have hne : M.map α.toMonoidHom ≠ ⊥ := by
    intro e
    rw [e, Subgroup.card_bot] at hcard'
    exact (Finite.one_lt_card (α := T)).ne hcard'
  rcases factor_le hcen _ hne with h | h
  · exact Or.inl (Subgroup.eq_of_le_of_card_ge h
      (hcard'.trans card_factor_snd.symm).le).symm
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge h
      (hcard'.trans card_factor_fst.symm).le).symm

end SmallAutAux

open SmallAutAux

/-! ## Solvable automorphism groups -/

/-- The automorphism group of a cyclic group is solvable. -/
theorem isSolvable_mulAut_of_isCyclic (G : Type) [Group G] [IsCyclic G] :
    Group.IsSolvable (MulAut G) := by
  have keeps : ∀ (α : MulAut G) (x : G), α x ∈ Subgroup.zpowers x := by
    intro α x
    obtain ⟨m, hm⟩ := α.toMonoidHom.map_cyclic
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, (hm x).symm⟩
  exact Group.isSolvable_of_comm fun α β => commute_of_keeps_zpowers α β (keeps α) (keeps β)

/-- Let `P` be a characteristic subgroup of a finite group `G` which contains its centralizer and
has at most four non-trivial cyclic subgroups. Then the automorphism group of `G` is solvable. -/
theorem isSolvable_mulAut_of_selfCentralizing (G : Type) [Group G] [Finite G] (P : Subgroup G)
    [P.Characteristic] (hC : Subgroup.centralizer (P : Set G) ≤ P)
    (h4 : Nat.card {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} ≤ 4) :
    Group.IsSolvable (MulAut G) := by
  have move : ∀ (α : MulAut G) (C : Subgroup G), C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C →
      C.map α.toMonoidHom ≤ P ∧ C.map α.toMonoidHom ≠ ⊥ ∧ IsCyclic (C.map α.toMonoidHom) := by
    intro α C h
    refine ⟨?_, ?_, ?_⟩
    · exact (Subgroup.map_mono h.1).trans
        (Subgroup.characteristic_iff_map_eq.mp inferInstance α).le
    · exact fun e => h.2.1 ((Subgroup.map_eq_bot_iff_of_injective C α.injective).mp e)
    · have := h.2.2
      exact isCyclic_of_surjective (α.toMonoidHom.subgroupMap C)
        (α.toMonoidHom.subgroupMap_surjective C)
  let act : MulAction (MulAut G) {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} :=
    { smul := fun α C => ⟨C.1.map α.toMonoidHom, move α C.1 C.2⟩
      one_smul := fun C => Subtype.ext (Subgroup.map_id C.1)
      mul_smul := fun α β C => Subtype.ext
        (Subgroup.map_map C.1 α.toMonoidHom β.toMonoidHom).symm }
  let σ := MulAction.toPermHom (MulAut G) {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C}
  -- the kernel keeps every cyclic subgroup of `P`
  have keeps : ∀ α ∈ σ.ker, ∀ x : P, restrictAut P α x ∈ Subgroup.zpowers x := by
    intro α hα x
    by_cases hx : (x : G) = 1
    · have e : x = 1 := Subtype.ext hx
      rw [e, map_one]
      exact one_mem _
    have hZ : Subgroup.zpowers (x : G) ≤ P ∧ Subgroup.zpowers (x : G) ≠ ⊥ ∧
        IsCyclic (Subgroup.zpowers (x : G)) :=
      ⟨Subgroup.zpowers_le.mpr x.2, fun e => hx (Subgroup.zpowers_eq_bot.mp e), inferInstance⟩
    have h1 : (Subgroup.zpowers (x : G)).map α.toMonoidHom = Subgroup.zpowers (x : G) := by
      let C : {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} := ⟨_, hZ⟩
      have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hα) C
      exact congrArg Subtype.val h
    have h2 : α (x : G) ∈ Subgroup.zpowers (x : G) :=
      h1.le (Subgroup.mem_map_of_mem α.toMonoidHom (Subgroup.mem_zpowers (x : G)))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h2
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
  let res : σ.ker →* MulAut P := (restrictAut P).comp σ.ker.subtype
  have h1 : Group.IsSolvable res.ker := by
    refine Group.isSolvable_of_comm fun a b => ?_
    have fix : ∀ c : res.ker, ∀ x ∈ P, (c.1.1 : MulAut G) x = x := fun c x hx =>
      congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp c.2) (⟨x, hx⟩ : P))
    exact Subtype.ext (Subtype.ext (commute_of_fixes P hC _ _ (fix a) (fix b)))
  have h2 : Group.IsSolvable res.range := by
    refine Group.isSolvable_of_comm fun a b => ?_
    obtain ⟨u, hu⟩ := a.2
    obtain ⟨v, hv⟩ := b.2
    refine Subtype.ext ?_
    change a.1 * b.1 = b.1 * a.1
    rw [← hu, ← hv]
    exact commute_of_keeps_zpowers _ _ (keeps u.1 u.2) (keeps v.1 v.2)
  have h3 : Group.IsSolvable σ.ker :=
    Group.isSolvable_of_ker_le_range res.ker.subtype res.rangeRestrict
      (by rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype])
  have : Group.IsSolvable
      (Equiv.Perm {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C}) :=
    Equiv.Perm.isSolvable h4
  exact Group.isSolvable_of_ker_le_range σ.ker.subtype σ (by rw [Subgroup.range_subtype])

/-- Let `P` be a characteristic subgroup of odd order at most `9` of a finite group `G` which
contains its centralizer. Then the automorphism group of `G` is solvable. -/
theorem isSolvable_mulAut_of_smallCore (G : Type) [Group G] [Finite G] (P : Subgroup G)
    [P.Characteristic] (hC : Subgroup.centralizer (P : Set G) ≤ P) (hodd : Odd (Nat.card P))
    (h9 : Nat.card P ≤ 9) : Group.IsSolvable (MulAut G) :=
  isSolvable_mulAut_of_selfCentralizing G P hC (card_cyclic_le_four P hodd h9)

/-- For a finite simple group `T` which is not commutative, the inner automorphisms of `T × T`
have a solvable quotient in the automorphism group, given Schreier's conjecture. -/
theorem isSolvable_mulAut_prod_quotient_inner (hOut : SchreierConjecture) (T : Type) [Group T]
    [Finite T] [IsSimpleGroup T] (hna : ¬ ∀ a b : T, a * b = b * a) :
    Group.IsSolvable
      (MulAut (T × T) ⧸ (MulAut.conj : T × T →* MulAut (T × T)).range) := by
  have hcen : Subgroup.center T = ⊥ := by
    rcases (inferInstance : (Subgroup.center T).Normal).eq_bot_or_eq_top with h | h
    · exact h
    refine absurd (fun a b : T => ?_) hna
    have hb : b ∈ Subgroup.center T := h ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp hb a
  set I : Subgroup (MulAut (T × T)) :=
    (MulAut.conj : T × T →* MulAut (T × T)).range with hI
  have : I.Normal := by
    rw [hI]
    infer_instance
  -- the action on the two factors
  let Ω := {M : Subgroup (T × T) //
    M = (MonoidHom.snd T T).ker ∨ M = (MonoidHom.fst T T).ker}
  let act : MulAction (MulAut (T × T)) Ω :=
    { smul := fun α M => ⟨M.1.map α.toMonoidHom, factor_map hcen α M.1 M.2⟩
      one_smul := fun M => Subtype.ext (Subgroup.map_id M.1)
      mul_smul := fun α β M => Subtype.ext
        (Subgroup.map_map M.1 α.toMonoidHom β.toMonoidHom).symm }
  let σ := MulAction.toPermHom (MulAut (T × T)) Ω
  have hΩ : Nat.card Ω ≤ 2 := by
    let F : Bool → Ω := fun s => bif s then ⟨_, Or.inl rfl⟩ else ⟨_, Or.inr rfl⟩
    have hF : Function.Surjective F := by
      rintro ⟨M, rfl | rfl⟩
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    refine (Nat.card_le_card_of_surjective F hF).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have keep : ∀ α ∈ σ.ker, ∀ M : Ω, M.1.map α.toMonoidHom = M.1 := fun α hα M =>
    congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hα) M)
  have keep1 : ∀ (α : σ.ker) (t : T), α.1 (t, 1) = ((α.1 (t, 1)).1, 1) := by
    intro α t
    have h1 : α.1 (t, 1) ∈ (MonoidHom.snd T T).ker :=
      (keep α.1 α.2 ⟨_, Or.inl rfl⟩).le (Subgroup.mem_map_of_mem α.1.toMonoidHom
        (show ((t, 1) : T × T) ∈ (MonoidHom.snd T T).ker from rfl))
    exact Prod.ext rfl (MonoidHom.mem_ker.mp h1)
  have keep2 : ∀ (α : σ.ker) (t : T), α.1 (1, t) = (1, (α.1 (1, t)).2) := by
    intro α t
    have h1 : α.1 (1, t) ∈ (MonoidHom.fst T T).ker :=
      (keep α.1 α.2 ⟨_, Or.inr rfl⟩).le (Subgroup.mem_map_of_mem α.1.toMonoidHom
        (show ((1, t) : T × T) ∈ (MonoidHom.fst T T).ker from rfl))
    exact Prod.ext (MonoidHom.mem_ker.mp h1) rfl
  -- the two restrictions
  have inv1 : ∀ (α : σ.ker) (t : T), (α.1.symm ((α.1 (t, 1)).1, 1)).1 = t := fun α t => by
    rw [← keep1 α t, α.1.symm_apply_apply]
  have inv2 : ∀ (α : σ.ker) (t : T), (α.1.symm (1, (α.1 (1, t)).2)).2 = t := fun α t => by
    rw [← keep2 α t, α.1.symm_apply_apply]
  let e1 : σ.ker → MulAut T := fun α =>
    { toFun := fun t => (α.1 (t, 1)).1
      invFun := fun t => (α.1.symm (t, 1)).1
      left_inv := inv1 α
      right_inv := inv1 α⁻¹
      map_mul' := fun a b => by
        have : ((a * b, 1) : T × T) = (a, 1) * (b, 1) := Prod.ext rfl (mul_one 1).symm
        change (α.1 (a * b, 1)).1 = (α.1 (a, 1)).1 * (α.1 (b, 1)).1
        rw [this, map_mul, Prod.fst_mul] }
  let e2 : σ.ker → MulAut T := fun α =>
    { toFun := fun t => (α.1 (1, t)).2
      invFun := fun t => (α.1.symm (1, t)).2
      left_inv := inv2 α
      right_inv := inv2 α⁻¹
      map_mul' := fun a b => by
        have : ((1, a * b) : T × T) = (1, a) * (1, b) := Prod.ext (mul_one 1).symm rfl
        change (α.1 (1, a * b)).2 = (α.1 (1, a)).2 * (α.1 (1, b)).2
        rw [this, map_mul, Prod.snd_mul] }
  let p1 : σ.ker →* MulAut T :=
    { toFun := e1
      map_one' := MulEquiv.ext fun _ => rfl
      map_mul' := fun α β => MulEquiv.ext fun t => by
        change (α.1 (β.1 (t, 1))).1 = (α.1 ((β.1 (t, 1)).1, 1)).1
        rw [← keep1 β t] }
  let p2 : σ.ker →* MulAut T :=
    { toFun := e2
      map_one' := MulEquiv.ext fun _ => rfl
      map_mul' := fun α β => MulEquiv.ext fun t => by
        change (α.1 (β.1 (1, t))).2 = (α.1 (1, (β.1 (1, t)).2)).2
        rw [← keep2 β t] }
  let θ := ((QuotientGroup.mk' (MulAut.conj : T →* MulAut T).range).comp p1).prod
    ((QuotientGroup.mk' (MulAut.conj : T →* MulAut T).range).comp p2)
  let f : σ.ker →* MulAut (T × T) ⧸ I := (QuotientGroup.mk' I).comp σ.ker.subtype
  have hθf : θ.ker ≤ f.rangeRestrict.ker := by
    intro α hα
    rw [MonoidHom.ker_rangeRestrict]
    have h1 := MonoidHom.mem_ker.mp hα
    obtain ⟨s, hs⟩ := (QuotientGroup.eq_one_iff (p1 α)).mp (congrArg Prod.fst h1)
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (p2 α)).mp (congrArg Prod.snd h1)
    refine MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff (α.1 : MulAut (T × T))).mpr
      ⟨(s, u), MulEquiv.ext fun x => ?_⟩)
    have hx : x = (x.1, 1) * (1, x.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    have a1 : α.1 (x.1, 1) = (s * x.1 * s⁻¹, 1) := by
      rw [keep1 α x.1]
      exact Prod.ext (DFunLike.congr_fun hs x.1).symm rfl
    have a2 : α.1 (1, x.2) = (1, u * x.2 * u⁻¹) := by
      rw [keep2 α x.2]
      exact Prod.ext rfl (DFunLike.congr_fun hu x.2).symm
    conv_rhs => rw [hx, map_mul, a1, a2]
    exact Prod.ext (by simp) (by simp)
  have hOutT : Group.IsSolvable (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range) := hOut T
  have hprod : Group.IsSolvable ((MulAut T ⧸ (MulAut.conj : T →* MulAut T).range) ×
      (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range)) :=
    Group.isSolvable_of_ker_le_range
      (MonoidHom.inl (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range)
        (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range))
      (MonoidHom.snd _ _) fun x hx => ⟨x.1, Prod.ext rfl (MonoidHom.mem_ker.mp hx).symm⟩
  have hqθ : Group.IsSolvable (σ.ker ⧸ θ.ker) :=
    Group.isSolvable_of_isSolvable_injective (f := QuotientGroup.kerLift θ)
      (QuotientGroup.kerLift_injective θ)
  have hrange : Group.IsSolvable f.range := by
    refine Group.isSolvable_of_surjective
      (f := QuotientGroup.lift θ.ker f.rangeRestrict hθf) fun y => ?_
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
    exact ⟨QuotientGroup.mk' θ.ker x, rfl⟩
  have hIσ : I ≤ σ.ker := by
    rintro _ ⟨g, rfl⟩
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun M => Subtype.ext ?_)
    change M.1.map (MulAut.conj g).toMonoidHom = M.1
    have hn : M.1.Normal := by
      rcases M.2 with h | h <;> rw [h] <;> infer_instance
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hn.conj_mem x hx g
    · refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · simpa using hn.conj_mem x hx g⁻¹
      · change g * (g⁻¹ * x * g) * g⁻¹ = x
        group
  have : Group.IsSolvable (Equiv.Perm Ω) := Equiv.Perm.isSolvable (hΩ.trans (by omega))
  refine Group.isSolvable_of_ker_le_range f.range.subtype (QuotientGroup.lift I σ hIσ)
    fun q hq => ?_
  obtain ⟨α, rfl⟩ := QuotientGroup.mk'_surjective I q
  have hα : α ∈ σ.ker := hq
  rw [Subgroup.range_subtype]
  exact ⟨⟨α, hα⟩, rfl⟩

/-! ## The coset instances -/

/-- A finite solvable group is solved at every arity. -/
theorem solves_single_solvable (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* H)) r k := by
  obtain ⟨k, hk⟩ := solves_solvable_of_card_le (Nat.card H) r hr
  refine ⟨k, ClassInductionAux.cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨e⟩ := hK
  exact ⟨Finite.of_equiv _ e.symm.toEquiv,
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
    (Nat.card_congr e.toEquiv).le⟩

/-- The automorphism group of a finite cyclic group is solved at every arity. -/
theorem solves_mulAut_cyclic_proved (G : Type) [Group G] [Finite G] [IsCyclic G] (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut G)) r k := by
  have : Finite (MulAut G) := Finite.of_injective (fun f => (f : G → G)) DFunLike.coe_injective
  have := isSolvable_mulAut_of_isCyclic G
  exact solves_single_solvable (MulAut G) r hr

/-- Let `P` be a characteristic subgroup of a finite group `G` which contains its centralizer and
has at most four non-trivial cyclic subgroups. Then `Aut(G)` is solved at every arity. -/
theorem solves_mulAut_selfCentralizing_proved (G : Type) [Group G] [Finite G] (P : Subgroup G)
    [P.Characteristic] (hC : Subgroup.centralizer (P : Set G) ≤ P)
    (h4 : Nat.card {C : Subgroup G // C ≤ P ∧ C ≠ ⊥ ∧ IsCyclic C} ≤ 4) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut G)) r k := by
  have : Finite (MulAut G) := Finite.of_injective (fun f => (f : G → G)) DFunLike.coe_injective
  have := isSolvable_mulAut_of_selfCentralizing G P hC h4
  exact solves_single_solvable (MulAut G) r hr

/-- Let `P` be a characteristic subgroup of odd order at most `9` of a finite group `G` which
contains its centralizer. Then `Aut(G)` is solved at every arity. -/
theorem solves_mulAut_smallCore_proved (G : Type) [Group G] [Finite G] (P : Subgroup G)
    [P.Characteristic] (hC : Subgroup.centralizer (P : Set G) ≤ P) (hodd : Odd (Nat.card P))
    (h9 : Nat.card P ≤ 9) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut G)) r k := by
  have : Finite (MulAut G) := Finite.of_injective (fun f => (f : G → G)) DFunLike.coe_injective
  have := isSolvable_mulAut_of_smallCore G P hC hodd h9
  exact solves_single_solvable (MulAut G) r hr

/-- Given Schreier's conjecture: for a finite simple group `T` which is not commutative such that
`T × T` is a quotient of a group of semilinear permutations of dimension at most `16`, or at most
`24` in characteristic `2`, `Aut(T × T)` is solved at every arity. -/
theorem solves_mulAut_prod_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p] (T : Type)
    [Group T] [Finite T] [IsSimpleGroup T] (hna : ¬ ∀ a b : T, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* T × T)
    (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut (T × T))) r k := by
  have : Finite (MulAut (T × T)) :=
    Finite.of_injective (fun g => (g : T × T → T × T)) DFunLike.coe_injective
  have hn : (MulAut.conj : T × T →* MulAut (T × T)).range.Normal := inferInstance
  exact LargeAux.solves_of_layered hOut (MulAut (T × T))
    (MixedAux.layered_extension hOut p d hd F A (MulAut (T × T))
      (MulAut.conj : T × T →* MulAut (T × T)).range
      (isSolvable_mulAut_prod_quotient_inner hOut T hna)
      ((MulAut.conj : T × T →* MulAut (T × T)).rangeRestrict.comp f)
      ((MonoidHom.rangeRestrict_surjective _).comp hf)) r hr

end CosetCSP
