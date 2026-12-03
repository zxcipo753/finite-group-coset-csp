/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Examples
import CosetCSP.Defs.Groups
import CosetCSP.Proofs.SharpDim25

/-!
# Lemma 5.4(2): sharpness at degree `40`

The group `L_40 = N ⋊ (SL_3(2) × A_5)`, where `N` consists of the functions from five points to
`F_2^3` with vanishing sum, acts on the forty points `F_2^3 × Fin 5`. Factor-commutativity fails in
it: the perfect lifts of its two socle factors have commutator `N`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace Sharp40

/-! ## Products of two perfect simple groups -/

section Product

variable (S A : Type) [Group S] [Group A]

/-- The first factor of `S × A`. -/
abbrev F1 : Subgroup (S × A) := (MonoidHom.inl S A).range

/-- The second factor of `S × A`. -/
abbrev F2 : Subgroup (S × A) := (MonoidHom.inr S A).range

instance F1_normal : (F1 S A).Normal := ⟨by
  rintro _ ⟨s, rfl⟩ g
  exact ⟨g.1 * s * g.1⁻¹, Prod.ext rfl (by simp)⟩⟩

instance F2_normal : (F2 S A).Normal := ⟨by
  rintro _ ⟨a, rfl⟩ g
  exact ⟨g.2 * a * g.2⁻¹, Prod.ext (by simp) rfl⟩⟩

end Product

section Simple

variable {S A : Type} [Group S] [Group A] [IsSimpleGroup S] [IsSimpleGroup A]

theorem center_eq_bot (hS : commutator S = ⊤) : Subgroup.center S = ⊥ := by
  rcases (inferInstance : IsSimpleGroup S).eq_bot_or_eq_top_of_normal (Subgroup.center S)
    with h | h
  · exact h
  · exfalso
    have hcomm : commutator S = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)
    rw [hS] at hcomm
    have : Nontrivial S := IsSimpleGroup.toNontrivial
    exact top_ne_bot hcomm

theorem not_solvable (hS : commutator S = ⊤) (h : Group.IsSolvable S) : False := by
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  have hlt : ⁅(⊤ : Subgroup S), ⊤⁆ < ⊤ := Group.IsSolvable.commutator_lt_of_ne_bot top_ne_bot
  exact hlt.ne (commutator_def S ▸ hS)

theorem image_eq_bot (hS : commutator S = ⊤) {G : Type} [Group G] (R : Subgroup G) [R.Normal]
    [Group.IsSolvable R] (f : G →* S) (hf : Function.Surjective f) : R.map f = ⊥ := by
  have : (R.map f).Normal := Subgroup.Normal.map inferInstance f hf
  rcases (inferInstance : IsSimpleGroup S).eq_bot_or_eq_top_of_normal (R.map f) with h | h
  · exact h
  · exfalso
    have : Group.IsSolvable (R.map f) :=
      Group.isSolvable_of_surjective (f.subgroupMap_surjective R)
    exact not_solvable hS (Group.isSolvable_of_surjective
      (f := ((MulEquiv.subgroupCongr h).trans Subgroup.topEquiv).toMonoidHom)
      (MulEquiv.surjective _))

theorem solvable_normal_eq_bot (hS : commutator S = ⊤) (hA : commutator A = ⊤)
    (R : Subgroup (S × A)) [R.Normal] [Group.IsSolvable R] : R = ⊥ := by
  have h1 := image_eq_bot hS R (MonoidHom.fst S A) fun s => ⟨(s, 1), rfl⟩
  have h2 := image_eq_bot hA R (MonoidHom.snd S A) fun a => ⟨(1, a), rfl⟩
  refine eq_bot_iff.mpr fun x hx => Prod.ext ?_ ?_
  · have : x.1 ∈ R.map (MonoidHom.fst S A) := ⟨x, hx, rfl⟩
    rwa [h1, Subgroup.mem_bot] at this
  · have : x.2 ∈ R.map (MonoidHom.snd S A) := ⟨x, hx, rfl⟩
    rwa [h2, Subgroup.mem_bot] at this

theorem minimal_of_simple {G : Type} [Group G] (E : Subgroup G) [E.Normal]
    (hs : IsSimpleGroup E) : IsMinimalNormal E := by
  refine ⟨inferInstance, fun h => ?_, fun M hM hle => ?_⟩
  · have : Nontrivial E := IsSimpleGroup.toNontrivial
    exact (Subgroup.nontrivial_iff_ne_bot _).mp this h
  · have : (M.subgroupOf E).Normal := hM.subgroupOf _
    rcases hs.eq_bot_or_eq_top_of_normal (M.subgroupOf E) with h | h
    · exact Or.inl (by
        rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hle] at h
        exact h)
    · exact Or.inr (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h))

omit [IsSimpleGroup A] in
theorem simple_F1 : IsSimpleGroup (F1 S A) :=
  (MonoidHom.ofInjective (f := MonoidHom.inl S A)
    fun _ _ h => congrArg Prod.fst h).symm.isSimpleGroup

omit [IsSimpleGroup S] in
theorem simple_F2 : IsSimpleGroup (F2 S A) :=
  (MonoidHom.ofInjective (f := MonoidHom.inr S A)
    fun _ _ h => congrArg Prod.snd h).symm.isSimpleGroup

omit [IsSimpleGroup S] [IsSimpleGroup A] in
theorem F_sup : F1 S A ⊔ F2 S A = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = MonoidHom.inl S A x.1 * MonoidHom.inr S A x.2 :=
    Prod.ext (by simp) (by simp)
  rw [hx]
  exact mul_mem (Subgroup.mem_sup_left ⟨x.1, rfl⟩) (Subgroup.mem_sup_right ⟨x.2, rfl⟩)

theorem factors_eq (hS : commutator S = ⊤) (hA : commutator A = ⊤) :
    socleFactors (S × A) = {F1 S A, F2 S A} := by
  have s1 : IsSimpleGroup (F1 S A) := simple_F1
  have s2 : IsSimpleGroup (F2 S A) := simple_F2
  have htop : socle (S × A) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← F_sup]
    exact sup_le
      (le_iSup (fun N : {N : Subgroup (S × A) // IsMinimalNormal N} => N.1)
        ⟨F1 S A, minimal_of_simple _ s1⟩)
      (le_iSup (fun N : {N : Subgroup (S × A) // IsMinimalNormal N} => N.1)
        ⟨F2 S A, minimal_of_simple _ s2⟩)
  ext E
  constructor
  · rintro ⟨-, hnorm, hsimple⟩
    have hE : E.Normal := ⟨fun e he g => hnorm g (htop ▸ Subgroup.mem_top g) e he⟩
    have hne : E ≠ ⊥ := by
      have : Nontrivial E := IsSimpleGroup.toNontrivial
      exact (Subgroup.nontrivial_iff_ne_bot _).mp this
    -- `E` is one of the two factors, or meets both trivially
    have step : ∀ (F : Subgroup (S × A)) [F.Normal], IsSimpleGroup F →
        E = F ∨ Disjoint E F := by
      intro F _ hF
      have := hE
      rcases hsimple.eq_bot_or_eq_top_of_normal (F.subgroupOf E) with h | h
      · exact Or.inr ((Subgroup.subgroupOf_eq_bot.mp h).symm)
      · have hle : E ≤ F := Subgroup.subgroupOf_eq_top.mp h
        rcases hF.eq_bot_or_eq_top_of_normal (E.subgroupOf F) with h' | h'
        · rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hle] at h'
          exact absurd h' hne
        · exact Or.inl (le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h'))
    rcases step (F1 S A) s1 with h1 | h1
    · exact Or.inl h1
    rcases step (F2 S A) s2 with h2 | h2
    · exact Or.inr h2
    exfalso
    refine hne (eq_bot_iff.mpr fun e he => ?_)
    have c1 : ∀ s : S, Commute e (MonoidHom.inl S A s) := fun s =>
      Subgroup.commute_of_normal_of_disjoint E (F1 S A) hE inferInstance h1 e _ he ⟨s, rfl⟩
    have c2 : ∀ a : A, Commute e (MonoidHom.inr S A a) := fun a =>
      Subgroup.commute_of_normal_of_disjoint E (F2 S A) hE inferInstance h2 e _ he ⟨a, rfl⟩
    have z1 : e.1 ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun s =>
      (congrArg Prod.fst (c1 s).eq).symm
    have z2 : e.2 ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun a =>
      (congrArg Prod.snd (c2 a).eq).symm
    rw [center_eq_bot hS, Subgroup.mem_bot] at z1
    rw [center_eq_bot hA, Subgroup.mem_bot] at z2
    exact Prod.ext z1 z2
  · rintro (rfl | rfl)
    · exact ⟨htop ▸ le_top, fun g _ e he => (inferInstance : (F1 S A).Normal).conj_mem e he g, s1⟩
    · exact ⟨htop ▸ le_top, fun g _ e he => (inferInstance : (F2 S A).Normal).conj_mem e he g, s2⟩

omit [IsSimpleGroup A] in
theorem F_ne : F1 S A ≠ F2 S A := by
  intro h
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  have h1 : MonoidHom.inl S A s ∈ F2 S A := h ▸ ⟨s, rfl⟩
  obtain ⟨a, ha⟩ := h1
  exact hs (congrArg Prod.fst ha).symm

end Simple

/-! ## Extensions of such a product by an elementary abelian `2`-group -/

section Extension

variable {M : Type} [Group M] [Finite M] {S A : Type} [Group S] [Group A] [IsSimpleGroup S]
  [IsSimpleGroup A]

theorem of_two_simple (hS : commutator S = ⊤) (hA : commutator A = ⊤) (ρ : M →* S × A)
    (hρ : Function.Surjective ρ) (hab : ∀ x ∈ ρ.ker, ∀ y ∈ ρ.ker, x * y = y * x)
    (h2 : ∀ x ∈ ρ.ker, x ^ 2 = 1)
    (c1 : ∀ x ∈ ρ.ker, ∃ u ∈ (F1 S A).comap ρ, ∃ v ∈ ρ.ker, ⁅u, v⁆ = x)
    (c2 : ∀ x ∈ ρ.ker, ∃ u ∈ (F2 S A).comap ρ, ∃ v ∈ ρ.ker, ⁅u, v⁆ = x)
    (hne : ρ.ker ≠ ⊥) :
    commutator M = ⊤ ∧ solvRadical M = ρ.ker ∧ pCore 2 M = solvRadical M ∧
      Nonempty (M ⧸ solvRadical M ≃* S × A) ∧
      Nat.card (socleFactors (M ⧸ solvRadical M)) = 2 ∧
      (∀ E ∈ socleFactors (M ⧸ solvRadical M), ∀ E' ∈ socleFactors (M ⧸ solvRadical M),
        E ≠ E' → ⁅perfectLift M E, perfectLift M E'⁆ = solvRadical M) ∧
      ¬ FactorCommutativity M ⊥ := by
  have hrad : solvRadical M = ρ.ker := by
    have hk : Group.IsSolvable ρ.ker :=
      Group.isSolvable_of_comm fun a b => Subtype.ext (hab a a.2 b b.2)
    refine le_antisymm ?_ (le_solvRadical _ inferInstance hk)
    have hs := (text_solvRadical_proved M).1
    have : ((solvRadical M).map ρ).Normal := Subgroup.Normal.map inferInstance ρ hρ
    have : Group.IsSolvable ((solvRadical M).map ρ) :=
      Group.isSolvable_of_surjective (ρ.subgroupMap_surjective (solvRadical M))
    exact (Subgroup.map_eq_bot_iff _).mp (solvable_normal_eq_bot hS hA _)
  let e : M ⧸ solvRadical M ≃* S × A :=
    (QuotientGroup.quotientMulEquivOfEq hrad).trans
      (QuotientGroup.quotientKerEquivOfSurjective ρ hρ)
  have he : ∀ x : M, e (QuotientGroup.mk' (solvRadical M) x) = ρ x := fun _ => rfl
  have hker : ∀ F : Subgroup (S × A), ρ.ker ≤ F.comap ρ := fun F x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact one_mem F
  -- the preimage of a factor is perfect
  have hperf : ∀ F : Subgroup (S × A), ⁅F, F⁆ = F →
      (∀ x ∈ ρ.ker, ∃ u ∈ F.comap ρ, ∃ v ∈ ρ.ker, ⁅u, v⁆ = x) →
      ⁅F.comap ρ, F.comap ρ⁆ = F.comap ρ := by
    intro F hF hc
    have hkc : ρ.ker ≤ ⁅F.comap ρ, F.comap ρ⁆ := fun x hx => by
      obtain ⟨u, hu, v, hv, rfl⟩ := hc x hx
      exact Subgroup.commutator_mem_commutator hu (hker F hv)
    refine le_antisymm (Subgroup.commutator_le_self _) fun x hx => ?_
    have : ρ x ∈ ⁅F.comap ρ, F.comap ρ⁆.map ρ := by
      rw [Subgroup.map_commutator, Subgroup.map_comap_eq_self_of_surjective hρ, hF]
      exact hx
    obtain ⟨y, hy, hyx⟩ := this
    have hk : y⁻¹ * x ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
    have := mul_mem hy (hkc hk)
    rwa [mul_inv_cancel_left] at this
  have hrange : ∀ {T : Type} [Group T] [IsSimpleGroup T], commutator T = ⊤ →
      ∀ f : T →* S × A, ⁅f.range, f.range⁆ = f.range := by
    intro T _ _ hT f
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hT]
  have p1 := hperf (F1 S A) (hrange hS _) c1
  have p2 := hperf (F2 S A) (hrange hA _) c2
  have hlift : ∀ F : Subgroup (S × A), ⁅F.comap ρ, F.comap ρ⁆ = F.comap ρ →
      perfectLift M (F.map e.symm.toMonoidHom) = F.comap ρ := by
    intro F hF
    have hcomap : (F.map e.symm.toMonoidHom).comap (QuotientGroup.mk' (solvRadical M)) =
        F.comap ρ := by
      ext l
      constructor
      · rintro ⟨a, ha, h⟩
        have : e (QuotientGroup.mk' (solvRadical M) l) = a := by
          rw [← h]
          exact e.apply_symm_apply a
        rw [he] at this
        exact Subgroup.mem_comap.mpr (this ▸ ha)
      · intro h
        exact ⟨ρ l, h, e.symm_apply_eq.mpr (he l).symm⟩
    have key : ∀ X : Subgroup M, ⁅X, X⁆ = X → (derivedLimit X).map X.subtype = X := by
      intro X hX
      have htop : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
        refine Subgroup.map_injective (f := X.subtype) X.subtype_injective ?_
        rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hX]
      have hseries : ∀ n, derivedSeries X n = ⊤ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [derivedSeries_succ, ih, htop]
      have : derivedLimit X = ⊤ := iInf_eq_top.mpr hseries
      rw [this, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    unfold perfectLift
    rw [hcomap]
    exact key _ hF
  let img : Subgroup (S × A) → Subgroup (M ⧸ solvRadical M) := fun F =>
    F.map e.symm.toMonoidHom
  have hmem : ∀ E, E ∈ socleFactors (M ⧸ solvRadical M) ↔
      E = img (F1 S A) ∨ E = img (F2 S A) := by
    intro E
    constructor
    · intro hE
      have h := PGroupAux.socleFactors_map e hE
      rw [factors_eq hS hA] at h
      have back : E = img (E.map e.toMonoidHom) := by
        change E = (E.map e.toMonoidHom).map e.symm.toMonoidHom
        rw [Subgroup.map_map]
        have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x => e.symm_apply_apply x
        rw [this, Subgroup.map_id]
      rcases h with h | h
      · exact Or.inl (back.trans (congrArg img h))
      · exact Or.inr (back.trans (congrArg img h))
    · rintro (rfl | rfl)
      · exact PGroupAux.socleFactors_map e.symm (by rw [factors_eq hS hA]; exact Or.inl rfl)
      · exact PGroupAux.socleFactors_map e.symm (by rw [factors_eq hS hA]; exact Or.inr rfl)
  have hneq : img (F1 S A) ≠ img (F2 S A) := fun h =>
    F_ne (Subgroup.map_injective (f := e.symm.toMonoidHom) e.symm.injective h)
  have hbot : ⁅F1 S A, F2 S A⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    rintro _ ⟨s, rfl⟩ _ ⟨a, rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact Prod.ext (by simp) (by simp)
  have h12 : ⁅(F1 S A).comap ρ, (F2 S A).comap ρ⁆ = ρ.ker := by
    refine le_antisymm ?_ fun x hx => ?_
    · refine (Subgroup.map_eq_bot_iff _).mp (eq_bot_iff.mpr ?_)
      rw [Subgroup.map_commutator, ← hbot]
      exact Subgroup.commutator_mono (Subgroup.map_comap_le _ _) (Subgroup.map_comap_le _ _)
    · obtain ⟨u, hu, v, hv, rfl⟩ := c1 x hx
      exact Subgroup.commutator_mem_commutator hu (hker _ hv)
  have hcomm : ∀ E ∈ socleFactors (M ⧸ solvRadical M),
      ∀ E' ∈ socleFactors (M ⧸ solvRadical M), E ≠ E' →
      ⁅perfectLift M E, perfectLift M E'⁆ = solvRadical M := by
    intro E hE E' hE' hEE
    rcases (hmem E).mp hE with rfl | rfl <;> rcases (hmem E').mp hE' with rfl | rfl
    · exact absurd rfl hEE
    · rw [hlift _ p1, hlift _ p2, h12, hrad]
    · rw [hlift _ p1, hlift _ p2, Subgroup.commutator_comm, h12, hrad]
    · exact absurd rfl hEE
  have hperfect : commutator M = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have l1 : (F1 S A).comap ρ ≤ commutator M := by
      rw [← p1, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    have l2 : (F2 S A).comap ρ ≤ commutator M := by
      rw [← p2, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    obtain ⟨y, hy⟩ := hρ (MonoidHom.inl S A (ρ x).1)
    have hy1 : y ∈ (F1 S A).comap ρ := Subgroup.mem_comap.mpr (hy ▸ ⟨_, rfl⟩)
    have hy2 : y⁻¹ * x ∈ (F2 S A).comap ρ := by
      refine Subgroup.mem_comap.mpr ⟨(ρ x).2, ?_⟩
      rw [map_mul, map_inv, hy]
      exact Prod.ext (by simp) (by simp)
    have := mul_mem (l1 hy1) (l2 hy2)
    rwa [mul_inv_cancel_left] at this
  have hcore : pCore 2 M = solvRadical M := by
    refine le_antisymm (iSup_le fun N => ?_) ?_
    · have : N.1.Normal := N.2.1
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Group.IsNilpotent N.1 := N.2.2.isNilpotent
      exact le_solvRadical _ N.2.1 inferInstance
    · rw [hrad]
      exact PGroupAux.le_pCore' 2 ρ.ker inferInstance fun g =>
        ⟨1, Subtype.ext (by simpa using h2 g g.2)⟩
  refine ⟨hperfect, hrad, hcore, ⟨e⟩, ?_, hcomm, fun hfc => ?_⟩
  · have : socleFactors (M ⧸ solvRadical M) = {img (F1 S A), img (F2 S A)} := Set.ext hmem
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair hneq]
  · have h1 := (hmem (img (F1 S A))).mpr (Or.inl rfl)
    have h3 := (hmem (img (F2 S A))).mpr (Or.inr rfl)
    have h := hfc _ h1 _ h3 hneq
    rw [hcomm _ h1 _ h3 hneq, hrad] at h
    exact hne (le_bot_iff.mp h)

end Extension

/-! ## The group `SL_3(2)` is perfect and simple -/

/-- `F_2^3`. -/
abbrev V : Type := Fin 3 → ZMod 2

/-- `SL_3(2)`. -/
abbrev SL : Type := Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)

/-- The elementary transvection with entry `1` in position `(i, j)`. -/
abbrev tv {i j : Fin 3} (h : i ≠ j) : SL := Matrix.SpecialLinearGroup.transvection h 1

theorem tv_product (i j k : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    tv hik * tv hkj = tv hij * tv hkj * tv hik := by
  refine Subtype.ext ?_
  change (1 + Matrix.single i k (1 : ZMod 2)) * (1 + Matrix.single k j 1) =
    (1 + Matrix.single i j 1) * (1 + Matrix.single k j 1) * (1 + Matrix.single i k 1)
  have h1 : Matrix.single i k (1 : ZMod 2) * Matrix.single k j 1 = Matrix.single i j 1 := by
    simp
  have h2 : Matrix.single i j (1 : ZMod 2) * Matrix.single k j 1 = 0 := by
    simp [hkj.symm]
  have h3 : Matrix.single i j (1 : ZMod 2) * Matrix.single i k 1 = 0 := by
    simp [hij.symm]
  have h4 : Matrix.single k j (1 : ZMod 2) * Matrix.single i k 1 = 0 := by
    simp [hij.symm]
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2, h3, h4, add_zero]
  abel

theorem zmod_two (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

theorem SL_induction (P : SL → Prop) (g : SL) (h1 : P 1)
    (ht : ∀ (i j : Fin 3) (hij : i ≠ j), P (tv hij))
    (hmul : ∀ x y, P x → P y → P (x * y)) : P g := by
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' P g ?_ ?_ hmul
  · intro i j hij c hc
    have hc1 : c = 1 := (zmod_two c).resolve_left hc
    have : Matrix.SpecialLinearGroup.diag2n hij c hc = 1 := by
      apply Subtype.ext
      change Matrix.diagonal _ = 1
      rw [← Matrix.diagonal_one]
      congr 1
      funext k
      simp [hc1]
    exact this ▸ h1
  · intro i j hij a
    rcases zmod_two a with rfl | rfl
    · rw [Matrix.SpecialLinearGroup.transvection_coeff_zero]
      exact h1
    · exact ht i j hij

theorem SL_perfect : commutator SL = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  refine SL_induction (fun g => g ∈ commutator SL) g (one_mem _) (fun i j hij => ?_)
    (fun _ _ => mul_mem)
  have hk : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ k ≠ j := by decide
  obtain ⟨k, hik, hkj⟩ := hk i j
  have h : ⁅tv hik, tv hkj⁆ = tv hij := by
    rw [commutatorElement_def, tv_product i j k hik hkj hij]
    group
  change tv hij ∈ commutator SL
  rw [← h, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

instance SL_nontrivial : Nontrivial SL :=
  ⟨⟨Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) 1, 1,
    fun h => absurd (congrArg (fun g : SL => g.1 0 1) h) (by decide)⟩⟩

theorem SL_faithful : FaithfulSMul SL (Projectivization (ZMod 2) V) := ⟨fun {g h} H => by
  have h1 : h⁻¹ * g ∈
      (MulAction.toPermHom SL (Projectivization (ZMod 2) V)).ker := by
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun x => ?_)
    change (h⁻¹ * g) • x = x
    rw [mul_smul, H x, inv_smul_smul]
  rw [Projectivization.SL_mulAction_ker, Matrix.SpecialLinearGroup.mem_center_iff] at h1
  obtain ⟨r, hr, hs⟩ := h1
  have hr1 : r = 1 := by
    rcases zmod_two r with rfl | rfl
    · simp at hr
    · rfl
  have : h⁻¹ * g = 1 := Subtype.ext (by rw [← hs, hr1, map_one]; rfl)
  exact (inv_mul_eq_one.mp this).symm⟩

/-- The Iwasawa structure of `SL_3(2)` on the projective plane. -/
noncomputable def iwasawa :
    MulAction.IwasawaStructure SL (Projectivization (ZMod 2) V) where
  T p := Matrix.SpecialLinearGroup.lineStab p.submodule
  is_comm p := by
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact Matrix.SpecialLinearGroup.lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
  is_conj g p := by
    rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul]
  is_generator := by
    refine eq_top_iff.mpr fun g _ => ?_
    refine SL_induction (fun g => g ∈ ⨆ p : Projectivization (ZMod 2) V,
      Matrix.SpecialLinearGroup.lineStab p.submodule) g (one_mem _) (fun i j hij => ?_)
      (fun _ _ => mul_mem)
    have hne : (Pi.single i 1 : V) ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
    refine Subgroup.mem_iSup_of_mem (Projectivization.mk (ZMod 2) (Pi.single i 1) hne) ?_
    rw [Projectivization.submodule_mk]
    exact SL2Gen.transvection_mem_lineStab hij 1

theorem SL_simple : IsSimpleGroup SL := by
  have := SL_faithful
  exact MulAction.IwasawaStructure.isSimpleGroup SL_perfect iwasawa this

instance : IsSimpleGroup SL := SL_simple

/-! ## The group `L_40` -/

/-- The functions from five points to `F_2^3` with vanishing sum. -/
abbrev N : AddSubgroup (Fin 5 → V) := SharpDim25.zeroSum V

/-- `SL_3(2) × A_5`. -/
abbrev Q : Type := SL × A5

/-- `(s, a) · n = fun i => s (n (a⁻¹ i))`. -/
def smulN (q : Q) (n : N) : N :=
  ⟨fun i => Matrix.mulVec q.1.1 (n.1 ((q.2⁻¹ : A5).1 i)), by
    change ∑ i, Matrix.mulVec q.1.1 (n.1 ((q.2⁻¹ : A5).1 i)) = 0
    rw [← Matrix.mulVec_sum, Equiv.sum_comp (q.2⁻¹ : A5).1 fun i => n.1 i,
      show ∑ i, n.1 i = 0 from n.2, Matrix.mulVec_zero]⟩

theorem smulN_one (n : N) : smulN 1 n = n :=
  Subtype.ext <| funext fun i => by
    simp [smulN]

theorem smulN_mul (q r : Q) (n : N) : smulN (q * r) n = smulN q (smulN r n) :=
  Subtype.ext <| funext fun i => by
    simp [smulN, Matrix.mulVec_mulVec, mul_inv_rev]

theorem smulN_add (q : Q) (m n : N) : smulN q (m + n) = smulN q m + smulN q n :=
  Subtype.ext <| funext fun i => by
    simp [smulN, Matrix.mulVec_add]

/-- The action of `SL_3(2) × A_5` on `N`, written multiplicatively. -/
def act : Q →* MulAut (Multiplicative N) where
  toFun q :=
    { toFun := fun n => Multiplicative.ofAdd (smulN q n.toAdd)
      invFun := fun n => Multiplicative.ofAdd (smulN q⁻¹ n.toAdd)
      left_inv := fun n => Multiplicative.toAdd.injective (by
        change smulN q⁻¹ (smulN q n.toAdd) = n.toAdd
        rw [← smulN_mul, inv_mul_cancel, smulN_one])
      right_inv := fun n => Multiplicative.toAdd.injective (by
        change smulN q (smulN q⁻¹ n.toAdd) = n.toAdd
        rw [← smulN_mul, mul_inv_cancel, smulN_one])
      map_mul' := fun m n => Multiplicative.toAdd.injective (smulN_add q m.toAdd n.toAdd) }
  map_one' := MulEquiv.ext fun n => Multiplicative.toAdd.injective (smulN_one n.toAdd)
  map_mul' q r := MulEquiv.ext fun n => Multiplicative.toAdd.injective (smulN_mul q r n.toAdd)

/-- `L_40 = N ⋊ (SL_3(2) × A_5)`. -/
abbrev G : Type := Multiplicative N ⋊[act] Q

instance : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- `L_40` acts on the forty points `(x, i)` by `(x, i) ↦ (s x + n (a i), a i)`. -/
instance points : MulAction G (V × Fin 5) where
  smul g x := (Matrix.mulVec g.right.1.1 x.1 + g.left.toAdd.1 (g.right.2.1 x.2),
    g.right.2.1 x.2)
  one_smul x := by
    change (Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) x.1 + 0, x.2) = x
    rw [Matrix.one_mulVec, add_zero]
  mul_smul g h x := by
    refine Prod.ext ?_ rfl
    change Matrix.mulVec (g.right.1.1 * h.right.1.1) x.1 +
        (g.left.toAdd.1 (g.right.2.1 (h.right.2.1 x.2)) +
          Matrix.mulVec g.right.1.1 (h.left.toAdd.1
            ((g.right.2⁻¹ : A5).1 (g.right.2.1 (h.right.2.1 x.2))))) =
      Matrix.mulVec g.right.1.1 (Matrix.mulVec h.right.1.1 x.1 +
          h.left.toAdd.1 (h.right.2.1 x.2)) +
        g.left.toAdd.1 (g.right.2.1 (h.right.2.1 x.2))
    have : (g.right.2⁻¹ : A5).1 (g.right.2.1 (h.right.2.1 x.2)) = h.right.2.1 x.2 :=
      g.right.2.1.symm_apply_apply _
    rw [this, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel

theorem smul_def (g : G) (x : V) (i : Fin 5) :
    g • (x, i) = (Matrix.mulVec g.right.1.1 x + g.left.toAdd.1 (g.right.2.1 i),
      g.right.2.1 i) :=
  rfl

theorem card_points : Fintype.card (V × Fin 5) = 40 := by
  simp [Fintype.card_prod, ZMod.card]

/-- The numbering of the forty points. -/
noncomputable def numbering : Fin 40 ≃ V × Fin 5 :=
  (Fintype.equivFinOfCardEq card_points).symm

/-- The permutation representation of `L_40` on `Fin 40`. -/
noncomputable def embed : G →* Equiv.Perm (Fin 40) :=
  numbering.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (V × Fin 5))

theorem embed_apply (g : G) (x : V × Fin 5) :
    numbering (embed g (numbering.symm x)) = g • x := by
  change numbering (numbering.symm (g • numbering (numbering.symm x))) = g • x
  simp

theorem embed_injective : Function.Injective embed := by
  refine (injective_iff_map_eq_one embed).mpr fun g hg => ?_
  have h : ∀ x : V × Fin 5, g • x = x := fun x => by
    rw [← embed_apply g x, hg, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  have ha : g.right.2 = 1 := Subtype.ext <| Equiv.ext fun i => by
    have := congrArg Prod.snd (h (0, i))
    simpa [smul_def] using this
  have hn : ∀ i, g.left.toAdd.1 i = 0 := fun i => by
    have := congrArg Prod.fst (h (0, i))
    simpa [smul_def, ha] using this
  have hs : g.right.1 = 1 := Subtype.ext <| Matrix.ext_iff_mulVec.mpr fun v => by
    have := congrArg Prod.fst (h (v, 0))
    simpa [smul_def, hn] using this
  refine SemidirectProduct.ext ?_ (Prod.ext hs ha)
  exact Multiplicative.toAdd.injective (Subtype.ext (funext hn))

theorem comm_inr_inl (q : Q) (m : Multiplicative N) :
    ⁅(SemidirectProduct.inr q : G), (SemidirectProduct.inl m : G)⁆ =
      (SemidirectProduct.inl (act q m * m⁻¹) : G) := by
  simp only [commutatorElement_def, map_mul, SemidirectProduct.inl_aut, map_inv]

/-- A matrix of order `7`: the companion matrix of `x³ + x + 1`. -/
def s0 : SL := ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], by decide⟩

/-- The inverse of `s0 - 1`. -/
def t0 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 1; 1, 1, 0; 1, 1, 1]

theorem s0_t0 : (s0.1 - 1) * t0 = 1 := by decide

/-- A five-cycle. -/
def a0 : A5 := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- A solution `m` of `a0 · m - m = n` for one coordinate. -/
def solveCyc (n : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  ![n 2 + n 4, n 2 + n 4 + n 1, n 4 + n 1, n 4 + n 1 + n 3, n 1 + n 3]

theorem solveCyc_spec : ∀ n : Fin 5 → ZMod 2, ∑ i, n i = 0 →
    (∑ i, solveCyc n i = 0) ∧ ∀ i, solveCyc n ((a0⁻¹ : A5).1 i) - solveCyc n i = n i := by
  decide

theorem solve_s0 (n : N) : ∃ m : Multiplicative N,
    act (s0, 1) m * m⁻¹ = Multiplicative.ofAdd n := by
  refine ⟨Multiplicative.ofAdd ⟨fun i => Matrix.mulVec t0 (n.1 i), ?_⟩, ?_⟩
  · change ∑ i, Matrix.mulVec t0 (n.1 i) = 0
    rw [← Matrix.mulVec_sum, show ∑ i, n.1 i = 0 from n.2, Matrix.mulVec_zero]
  · refine Multiplicative.toAdd.injective (Subtype.ext (funext fun i => ?_))
    change Matrix.mulVec s0.1 (Matrix.mulVec t0 (n.1 ((1⁻¹ : A5).1 i))) +
      -Matrix.mulVec t0 (n.1 i) = n.1 i
    have h1 : (1⁻¹ : A5).1 i = i := by simp
    calc _ = Matrix.mulVec (s0.1 - 1) (Matrix.mulVec t0 (n.1 i)) := by
          rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
      _ = n.1 i := by rw [Matrix.mulVec_mulVec, s0_t0, Matrix.one_mulVec]

theorem solve_a0 (n : N) : ∃ m : Multiplicative N,
    act (1, a0) m * m⁻¹ = Multiplicative.ofAdd n := by
  have hk : ∀ k : Fin 3, ∑ i, n.1 i k = 0 := fun k => by
    have := congrFun (show ∑ i, n.1 i = 0 from n.2) k
    simpa [Finset.sum_apply] using this
  refine ⟨Multiplicative.ofAdd ⟨fun i k => solveCyc (fun j => n.1 j k) i, ?_⟩, ?_⟩
  · change ∑ i, (fun k => solveCyc (fun j => n.1 j k) i) = 0
    funext k
    rw [Finset.sum_apply]
    exact (solveCyc_spec _ (hk k)).1
  · refine Multiplicative.toAdd.injective (Subtype.ext (funext fun i => ?_))
    change Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
        (fun k => solveCyc (fun j => n.1 j k) ((a0⁻¹ : A5).1 i)) +
      -(fun k => solveCyc (fun j => n.1 j k) i) = n.1 i
    rw [Matrix.one_mulVec, ← sub_eq_add_neg]
    funext k
    exact (solveCyc_spec _ (hk k)).2 i

end Sharp40

open Sharp40 in
/-- Lemma 5.4(2), sharpness at `n = 40`. -/
theorem lem_5_4_2_sharp_proved :
    ∃ (L : Subgroup (Equiv.Perm (Fin 40))) (e : Fin 40 ≃ (Fin 3 → ZMod 2) × Fin 5),
      (∀ g ∈ L, ∃ (σ : alternatingGroup (Fin 5))
          (A : Fin 5 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
          (b : Fin 5 → Fin 3 → ZMod 2),
        ∀ x i, e (g (e.symm (x, i))) =
          (Matrix.mulVec (A i : Matrix (Fin 3) (Fin 3) (ZMod 2)) x + b i, σ.1 i)) ∧
      commutator L = ⊤ ∧
      Nat.card (solvRadical L) = 2 ^ 12 ∧
      (∀ x ∈ solvRadical L, x ^ 2 = 1) ∧
      (∀ x ∈ solvRadical L, ∀ y ∈ solvRadical L, x * y = y * x) ∧
      pCore 2 L = solvRadical L ∧
      (∃ H : Subgroup L, H ⊓ solvRadical L = ⊥ ∧ H ⊔ solvRadical L = ⊤) ∧
      Nonempty (L ⧸ solvRadical L ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) × A5) ∧
      Nat.card (socleFactors (L ⧸ solvRadical L)) = 2 ∧
      (∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
        E ≠ E' → ⁅perfectLift L E, perfectLift L E'⁆ = solvRadical L) ∧
      ¬ FactorCommutativity L ⊥ := by
  let eL : G ≃* embed.range := MonoidHom.ofInjective embed_injective
  let ρ : embed.range →* Q := (SemidirectProduct.rightHom : G →* Q).comp eL.symm.toMonoidHom
  have hρinl : ∀ m, eL (SemidirectProduct.inl m) ∈ ρ.ker := fun m => by
    change SemidirectProduct.rightHom (eL.symm (eL (SemidirectProduct.inl m))) = 1
    rw [eL.symm_apply_apply, SemidirectProduct.rightHom_inl]
  have hρinr : ∀ q, ρ (eL (SemidirectProduct.inr q)) = q := fun q => by
    change SemidirectProduct.rightHom (eL.symm (eL (SemidirectProduct.inr q))) = q
    rw [eL.symm_apply_apply, SemidirectProduct.rightHom_inr]
  have hρ : Function.Surjective ρ := fun q => ⟨_, hρinr q⟩
  have hdec : ∀ x ∈ ρ.ker, ∃ m, x = eL (SemidirectProduct.inl m) := by
    intro x hx
    refine ⟨(eL.symm x).left, ?_⟩
    have hr : (eL.symm x).right = 1 := hx
    have : eL.symm x = SemidirectProduct.inl (eL.symm x).left :=
      SemidirectProduct.ext rfl hr
    rw [← this, eL.apply_symm_apply]
  have hab : ∀ x ∈ ρ.ker, ∀ y ∈ ρ.ker, x * y = y * x := by
    intro x hx y hy
    obtain ⟨m, rfl⟩ := hdec x hx
    obtain ⟨m', rfl⟩ := hdec y hy
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  have h2 : ∀ x ∈ ρ.ker, x ^ 2 = 1 := by
    intro x hx
    obtain ⟨m, rfl⟩ := hdec x hx
    have : m ^ 2 = 1 := by
      refine Multiplicative.toAdd.injective (Subtype.ext (funext fun i => funext fun k => ?_))
      change (2 • m.toAdd.1) i k = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    rw [← map_pow, ← map_pow, this, map_one, map_one]
  have hc : ∀ (q : Q) (F : Subgroup Q), q ∈ F →
      (∀ n : N, ∃ m : Multiplicative N, act q m * m⁻¹ = Multiplicative.ofAdd n) →
      ∀ x ∈ ρ.ker, ∃ u ∈ F.comap ρ, ∃ v ∈ ρ.ker, ⁅u, v⁆ = x := by
    intro q F hq hsolve x hx
    obtain ⟨n, rfl⟩ := hdec x hx
    obtain ⟨m, hm⟩ := hsolve n.toAdd
    refine ⟨eL (SemidirectProduct.inr q), ?_, eL (SemidirectProduct.inl m), hρinl m, ?_⟩
    · rw [Subgroup.mem_comap, hρinr]
      exact hq
    · rw [← map_commutatorElement, comm_inr_inl, hm, ofAdd_toAdd]
  have hne : ρ.ker ≠ ⊥ := by
    intro h
    let v : V := Pi.single 0 1
    let n : N := ⟨Pi.single 0 v - Pi.single 1 v, by
      change ∑ i, (Pi.single (M := fun _ : Fin 5 => V) 0 v i -
        Pi.single (M := fun _ : Fin 5 => V) 1 v i) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.sum_pi_single']
      simp⟩
    have h1 := hρinl (Multiplicative.ofAdd n)
    rw [h, Subgroup.mem_bot] at h1
    have h3 : Multiplicative.ofAdd n = 1 :=
      SemidirectProduct.inl_injective
        (eL.injective (h1.trans (by rw [map_one, map_one])))
    have h4 : n.1 0 0 = 0 := by
      rw [show n = 0 from ofAdd_eq_one.mp h3]
      rfl
    exact absurd h4 (by decide)
  obtain ⟨hperfect, hrad, hcore, hiso, hcard, hcomm, hfc⟩ :=
    of_two_simple (S := SL) (A := A5) SL_perfect SharpDim25.A5_perfect ρ hρ hab h2
      (hc (s0, 1) _ ⟨s0, rfl⟩ solve_s0) (hc (1, a0) _ ⟨a0, rfl⟩ solve_a0) hne
  refine ⟨embed.range, numbering, ?_, hperfect, ?_, ?_, ?_, hcore, ?_, hiso, hcard, hcomm, hfc⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨g.right.2, fun _ => Matrix.SpecialLinearGroup.toGL g.right.1,
      fun i => g.left.toAdd.1 (g.right.2.1 i), fun x i => ?_⟩
    rw [embed_apply, smul_def]
    rfl
  · rw [hrad]
    have hker : ρ.ker = (eL.toMonoidHom.comp SemidirectProduct.inl).range := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨m, rfl⟩ := hdec x hx
        exact ⟨m, rfl⟩
      · rintro _ ⟨m, rfl⟩
        exact hρinl m
    have hinj : Function.Injective (eL.toMonoidHom.comp
        (SemidirectProduct.inl : Multiplicative N →* G)) :=
      eL.injective.comp SemidirectProduct.inl_injective
    rw [hker, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, SharpDim25.card_zeroSum]
    simp
  · rw [hrad]
    exact h2
  · rw [hrad]
    exact hab
  · refine ⟨(eL.toMonoidHom.comp SemidirectProduct.inr).range, ?_, ?_⟩
    · rw [hrad, eq_bot_iff]
      rintro x ⟨⟨q, rfl⟩, hx⟩
      have : q = 1 := (hρinr q).symm.trans hx
      rw [Subgroup.mem_bot, this, map_one]
    · rw [hrad, eq_top_iff]
      intro x _
      have hx : x = eL (SemidirectProduct.inl (eL.symm x).left) *
          eL (SemidirectProduct.inr (eL.symm x).right) := by
        rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right, eL.apply_symm_apply]
      rw [hx]
      exact mul_mem (Subgroup.mem_sup_right (hρinl _)) (Subgroup.mem_sup_left ⟨_, rfl⟩)

end CosetCSP
