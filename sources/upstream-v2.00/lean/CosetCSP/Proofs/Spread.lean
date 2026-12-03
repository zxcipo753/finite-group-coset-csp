/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Unique
import CosetCSP.Proofs.Immunity
import CosetCSP.Proofs.PhaseBResidual

/-!
# Many independent perfect subgroups need a large dimension

`Spread X n`: the group `X` has `n` non-trivial perfect subgroups which normalize each other and
have solvable pairwise commutators. The property passes to larger groups, to preimages and to
products. A linear representation of dimension `d ≤ 19` (any characteristic), or `d ≤ 24`
(characteristic `2`), which is faithful allows at most `d / 2` of them.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SpreadAux

open Module PermBoundAux LinearFCAux FactorAux

/-- `n` non-trivial perfect subgroups normalizing each other, with solvable pairwise
commutators. -/
def Spread (X : Type) [Group X] (n : ℕ) : Prop :=
  ∃ J : Fin n → Subgroup X, (∀ i, ⁅J i, J i⁆ = J i) ∧ (∀ i, J i ≠ ⊥) ∧
    (∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i) ∧
    ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup X)

variable {X Y : Type} [Group X] [Group Y] {n m : ℕ}

theorem of_le (h : Spread X n) (hm : m ≤ n) : Spread X m := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  exact ⟨J ∘ Fin.castLE hm, fun i => h1 _, fun i => h2 _, fun i j => h3 _ _,
    fun i j hij => h4 _ _ fun e => hij (Fin.castLE_injective hm e)⟩

theorem map (f : X →* Y) (hf : Function.Injective f) (h : Spread X n) : Spread Y n := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (J i).map f, fun i => ?_,
    fun i h => h2 i ((Subgroup.map_eq_bot_iff_of_injective _ hf).mp h), fun i j => ?_,
    fun i j hij => ?_⟩
  · rw [← Subgroup.map_commutator, h1]
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨b * a * b⁻¹, h3 i j b hb a ha, by simp⟩
  · rw [← Subgroup.map_commutator]
    have := h4 i j hij
    exact Group.isSolvable_of_surjective (f := f.subgroupMap ⁅J i, J j⁆)
      (f.subgroupMap_surjective _)

/-- Subgroups which already lie in `S` give the property for `S`. -/
theorem of_family (S : Subgroup X) (J : Fin n → Subgroup X) (hS : ∀ i, J i ≤ S)
    (h1 : ∀ i, ⁅J i, J i⁆ = J i) (h2 : ∀ i, J i ≠ ⊥)
    (h3 : ∀ i j, ∀ b ∈ J j, ∀ a ∈ J i, b * a * b⁻¹ ∈ J i)
    (h4 : ∀ i j, i ≠ j → Group.IsSolvable (⁅J i, J j⁆ : Subgroup X)) : Spread S n := by
  have e : ∀ i, ((J i).subgroupOf S).map S.subtype = J i := fun i =>
    Subgroup.map_subgroupOf_eq_of_le (hS i)
  refine ⟨fun i => (J i).subgroupOf S, fun i => ?_, fun i h => h2 i ?_,
    fun i j b hb a ha => h3 i j b hb a ha, fun i j hij => ?_⟩
  · refine Subgroup.map_injective S.subtype_injective ?_
    rw [Subgroup.map_commutator, e, h1]
  · have h' : (J i).subgroupOf S = ⊥ := h
    rw [← e i, h', Subgroup.map_bot]
  · have hle : (⁅(J i).subgroupOf S, (J j).subgroupOf S⁆ : Subgroup S) ≤
        (⁅J i, J j⁆).comap S.subtype := by
      rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, e, e]
    have := h4 i j hij
    let g : (⁅(J i).subgroupOf S, (J j).subgroupOf S⁆ : Subgroup S) →* (⁅J i, J j⁆ : Subgroup X) :=
      (S.subtype.comp (Subgroup.subtype _)).codRestrict _ fun x => hle x.2
    exact Group.isSolvable_of_isSolvable_injective (f := g) fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))

theorem sup_perfect {ι : Type} (J : ι → Subgroup X) (h1 : ∀ i, ⁅J i, J i⁆ = J i) :
    ⁅⨆ i, J i, ⨆ i, J i⁆ = ⨆ i, J i :=
  le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))
    (iSup_le fun i => (h1 i).ge.trans (Subgroup.commutator_mono (le_iSup J i) (le_iSup J i)))

theorem derivedLimit_of_perfect (h : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) :
    derivedLimit X = ⊤ := by
  have hs : ∀ k, derivedSeries X k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [derivedSeries_succ, ih, h]
  exact eq_top_iff.mpr (le_iInf fun k => (hs k).ge)

theorem of_surjective [Finite X] (f : X →* Y) (hf : Function.Surjective f) (h : Spread Y n) :
    Spread X n := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  have : Finite Y := Finite.of_surjective f hf
  set R : Subgroup Y := ⨆ i, J i with hRd
  have hR : ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊤ := perfect_type (sup_perfect J h1)
  let M1 : Subgroup X := R.comap f
  let π : M1 →* R := (f.comp M1.subtype).codRestrict R fun x => x.2
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  obtain ⟨M0, -, hs, hsolv⟩ := ImmunityAux.exists_perfect_cover π hπ hR
  let g : M0 →* R := π.comp M0.subtype
  refine map (M1.subtype.comp M0.subtype)
    (M1.subtype_injective.comp M0.subtype_injective) ?_
  let C : Fin n → Subgroup M0 := fun i => ((J i).subgroupOf R).comap g
  let K : Fin n → Subgroup M0 := fun i => (derivedLimit (C i)).map (C i).subtype
  have hJR : ∀ i, J i ≤ R := fun i => le_iSup J i
  have himg : ∀ i, (K i).map g = (J i).subgroupOf R := by
    intro i
    let gi : C i →* (J i).subgroupOf R := g.subgroupComap ((J i).subgroupOf R)
    have hgi : Function.Surjective gi := g.subgroupComap_surjective _ hs
    have hp : ⁅(J i).subgroupOf R, (J i).subgroupOf R⁆ = (J i).subgroupOf R := by
      refine Subgroup.map_injective R.subtype_injective ?_
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le (hJR i), h1]
    have htop : (derivedLimit (C i)).map gi = ⊤ := by
      rw [PGroupAux.derivedLimit_map_eq gi hgi]
      exact derivedLimit_of_perfect (perfect_type hp)
    have e : g.comp (C i).subtype = ((J i).subgroupOf R).subtype.comp gi := rfl
    change ((derivedLimit (C i)).map (C i).subtype).map g = _
    rw [Subgroup.map_map, e, ← Subgroup.map_map, htop, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  refine ⟨K, fun i => LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _, fun i h => ?_,
    fun i j b hb a ha => ?_, fun i j hij => ?_⟩
  · refine h2 i ?_
    have h5 := himg i
    rw [h, Subgroup.map_bot] at h5
    rw [← Subgroup.map_subgroupOf_eq_of_le (hJR i), ← h5, Subgroup.map_bot]
  · have hbC : g b ∈ (J j).subgroupOf R := by
      obtain ⟨y, -, rfl⟩ := hb
      exact y.2
    have hconj : ∀ c ∈ C i, b * c * b⁻¹ ∈ C i := by
      intro c hc
      change (g (b * c * b⁻¹) : Y) ∈ J i
      rw [map_mul, map_mul, map_inv]
      exact h3 i j _ hbC _ hc
    let φ : C i →* C i :=
      ((MulAut.conj b).toMonoidHom.comp (C i).subtype).codRestrict (C i) fun c =>
        hconj c c.2
    obtain ⟨c, hc, rfl⟩ := ha
    exact ⟨φ c, PGroupAux.derivedLimit_map_le φ ⟨c, hc, rfl⟩, rfl⟩
  · have := h4 i j hij
    set V : Subgroup R := (⁅J i, J j⁆).subgroupOf R with hV
    have hVs : Group.IsSolvable V := by
      let w : V →* (⁅J i, J j⁆ : Subgroup Y) :=
        (R.subtype.comp V.subtype).codRestrict _ fun x => x.2
      exact Group.isSolvable_of_isSolvable_injective (f := w) fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))
    have hle : (⁅K i, K j⁆ : Subgroup M0) ≤ V.comap g := by
      rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, himg, himg]
      refine (Subgroup.map_le_map_iff_of_injective R.subtype_injective).mp ?_
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le (hJR i),
        Subgroup.map_subgroupOf_eq_of_le (hJR j), hV, Subgroup.subgroupOf_map_subtype]
      exact le_inf le_rfl (Subgroup.commutator_le.mpr fun a ha b hb => by
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem (hJR i ha) (hJR j hb)) (inv_mem (hJR i ha)))
          (inv_mem (hJR j hb)))
    have := PGroupAux.isSolvable_comap g hsolv V hVs
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)

theorem prod (h : Spread X n) (h' : Spread Y m) : Spread (X × Y) (n + m) := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  obtain ⟨K, k1, k2, k3, k4⟩ := h'
  let A : Fin n → Subgroup (X × Y) := fun i => (J i).map (MonoidHom.inl X Y)
  let B : Fin m → Subgroup (X × Y) := fun i => (K i).map (MonoidHom.inr X Y)
  have hinl : Function.Injective (MonoidHom.inl X Y) := fun a b e => congrArg Prod.fst e
  have hinr : Function.Injective (MonoidHom.inr X Y) := fun a b e => congrArg Prod.snd e
  have cross : ∀ i j, ∀ a ∈ A i, ∀ b ∈ B j, a * b = b * a := by
    rintro i j _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    refine Prod.ext ?_ ?_
    · change x * 1 = 1 * x
      rw [mul_one, one_mul]
    · change 1 * y = y * 1
      rw [mul_one, one_mul]
  have bot : ∀ i j, (⁅A i, B j⁆ : Subgroup (X × Y)) = ⊥ := fun i j =>
    eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b hb => Subgroup.mem_bot.mpr
      (commutatorElement_eq_one_iff_mul_comm.mpr (cross i j a ha b hb)))
  have solvA : ∀ i j, i ≠ j → Group.IsSolvable (⁅A i, A j⁆ : Subgroup (X × Y)) := by
    intro i j hij
    rw [← Subgroup.map_commutator]
    have := h4 i j hij
    exact Group.isSolvable_of_surjective
      (f := (MonoidHom.inl X Y).subgroupMap ⁅J i, J j⁆)
      ((MonoidHom.inl X Y).subgroupMap_surjective _)
  have solvB : ∀ i j, i ≠ j → Group.IsSolvable (⁅B i, B j⁆ : Subgroup (X × Y)) := by
    intro i j hij
    rw [← Subgroup.map_commutator]
    have := k4 i j hij
    exact Group.isSolvable_of_surjective
      (f := (MonoidHom.inr X Y).subgroupMap ⁅K i, K j⁆)
      ((MonoidHom.inr X Y).subgroupMap_surjective _)
  refine ⟨Fin.append A B, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, ← Subgroup.map_commutator, h1]
    · rw [Fin.append_right, ← Subgroup.map_commutator, k1]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact fun e => h2 i ((Subgroup.map_eq_bot_iff_of_injective _ hinl).mp e)
    · rw [Fin.append_right]
      exact fun e => k2 i ((Subgroup.map_eq_bot_iff_of_injective _ hinr).mp e)
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        rintro _ ⟨b0, hb0, rfl⟩ _ ⟨a0, ha0, rfl⟩
        exact ⟨b0 * a0 * b0⁻¹, h3 i j b0 hb0 a0 ha0, by simp⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right]
        intro b hb a ha
        rwa [← cross i j a ha b hb, mul_inv_cancel_right]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left]
        intro b hb a ha
        rwa [cross j i b hb a ha, mul_inv_cancel_right]
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        rintro _ ⟨b0, hb0, rfl⟩ _ ⟨a0, ha0, rfl⟩
        exact ⟨b0 * a0 * b0⁻¹, k3 i j b0 hb0 a0 ha0, by simp⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro hij
        rw [Fin.append_left, Fin.append_left]
        exact solvA i j fun e => hij (by rw [e])
      | right j =>
        intro _
        rw [Fin.append_left, Fin.append_right, bot]
        infer_instance
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        intro _
        rw [Fin.append_right, Fin.append_left, Subgroup.commutator_comm, bot]
        infer_instance
      | right j =>
        intro hij
        rw [Fin.append_right, Fin.append_right]
        exact solvB i j fun e => hij (by rw [e])

/-- Lifts of distinct simple factors give the property. -/
theorem of_factors [Finite X] (h : n ≤ Nat.card (Factors X)) : Spread X n := by
  let e : Fin n → Factors X := fun i => (Finite.equivFin (Factors X)).symm (Fin.castLE h i)
  have he : Function.Injective e := fun a b hab =>
    Fin.castLE_injective h ((Finite.equivFin (Factors X)).symm.injective hab)
  exact ⟨fun i => lift (e i), fun i => lift_perfect _, fun i => lift_ne_bot _,
    fun i j _ hb _ ha => conj_mem_lift (act_of_mem_lift hb (e i)) ha,
    fun i j hij => (pair_lifts X _ _ (he.ne hij)).solv⟩

/-! ## The bound for representations -/

section Bound

variable {k V D ι : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Group D] [Finite D] [Finite ι] {J : ι → Subgroup D}

/-- An endomorphism commuting with an irreducible set of endomorphisms is a scalar. -/
theorem scalar_of_commute [Nontrivial V] (S : Set (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ s ∈ S, ∀ w ∈ W, s w ∈ W) → W = ⊥ ∨ W = ⊤)
    (f : Module.End k V) (hf : ∀ s ∈ S, f * s = s * f) : ∃ c : k, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, fun v => ?_⟩
  have hinv : ∀ s ∈ S, ∀ w ∈ Module.End.eigenspace f c, s w ∈ Module.End.eigenspace f c := by
    intro s hs w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have h := LinearMap.congr_fun (hf s hs) w
    rw [Module.End.mul_apply, Module.End.mul_apply, hw, map_smul] at h
    exact h
  have htop : Module.End.eigenspace f c = ⊤ := (hirr _ hinv).resolve_left hc
  exact Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)

/-- A perfect subgroup which commutes modulo the center with a normal subgroup `R` acting
irreducibly is trivial. -/
theorem eq_bot_of_central_action [Nontrivial V] (ρ : Representation k D V)
    (hρ : Function.Injective ρ) (R M : Subgroup D)
    (hirr : ∀ W : Submodule k V, (∀ r ∈ R, ∀ v ∈ W, ρ r v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hM : ⁅M, M⁆ = M) (h : ⁅M, R⁆ ≤ Subgroup.center D) : M = ⊥ := by
  have h3 : ⁅⁅M, R⁆, M⁆ = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun z hz y _ =>
    Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (h hz) y).symm))
  have h4 := comm_eq_bot_of_perfect hM h3
  have hsc : ∀ x ∈ M, ∃ c : k, ∀ v, ρ x v = c • v := by
    intro x hx
    refine scalar_of_commute (ρ '' (R : Set D)) (fun W hW =>
      hirr W fun r hr v hv => hW _ ⟨r, hr, rfl⟩ v hv) (ρ x) ?_
    rintro _ ⟨r, hr, rfl⟩
    have h5 : ⁅x, r⁆ ∈ ⁅M, R⁆ := Subgroup.commutator_mem_commutator hx hr
    rw [h4, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h5
    rw [← map_mul, ← map_mul, h5]
  have hab : ∀ x y : M, x * y = y * x := by
    intro x y
    obtain ⟨c, hc⟩ := hsc x x.2
    obtain ⟨d, hd⟩ := hsc y y.2
    refine Subtype.ext (hρ (LinearMap.ext fun v => ?_))
    change ρ ((x : D) * y) v = ρ ((y : D) * x) v
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hd, map_smul, hc,
      map_smul, hd, smul_comm]
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
  have h5 := hom_trivial_of_commute (perfect_type hM) (MonoidHom.id M) hab ⟨x, hx⟩
  exact congrArg Subtype.val h5

/-- In the sixteen-dimensional obstruction only one further member of the family acts. -/
theorem active_unique [Nontrivial V] (hJ : OrthoAux.Family J) (ρ : Representation k D V)
    (hρ : Function.Injective ρ) (i : ι) (K R : Subgroup D) [K.Normal] [R.Normal]
    (hKJ : ∀ l, l ≠ i → J l ≤ K) (hKp : ⁅K, K⁆ = K)
    (hS : UniqueAux.Sixteen ρ (J i) K R) (l l' : ι) (hl : l ≠ i) (hl' : l' ≠ i)
    (h1 : l ∈ OrthoAux.active ρ J) (h2 : l' ∈ OrthoAux.active ρ J) : l = l' := by
  have hconj : ∀ x : D, ∀ r ∈ R, MonoidHom.id D x * r * (MonoidHom.id D x)⁻¹ ∈ R :=
    fun x r hr => Subgroup.Normal.conj_mem inferInstance r hr x
  have hrange : ∀ S : Subgroup D, S ≤ (MonoidHom.id D).range := fun S x _ => ⟨x, rfl⟩
  have hf := UniqueAux.action_facts hS (MonoidHom.id D) Function.injective_id hconj (hrange _)
    (hrange _) (hJ.perf i) hKp
  obtain ⟨α, hα⟩ : ∃ α : D →* MulAut (R ⧸ Subgroup.center R),
      α = UniqueAux.actR (MonoidHom.id D) hconj := ⟨_, rfl⟩
  have hY5 : Nonempty ((K.comap (MonoidHom.id D)).map α ≃* alternatingGroup (Fin 5)) := by
    rw [hα]
    exact hf.2.2.2.1.1
  have eK : K.comap (MonoidHom.id D) = K := Subgroup.comap_id K
  rw [eK] at hY5
  obtain ⟨eY⟩ := hY5
  have hYsimple : IsSimpleGroup (K.map α) := eY.isSimpleGroup
  -- a non-trivial member of the family other than `J i` maps onto the image of `K`
  have onto : ∀ l, l ≠ i → l ∈ OrthoAux.active ρ J → (J l).map α = K.map α := by
    intro l hl hact
    have hle : (J l).map α ≤ K.map α := Subgroup.map_mono (hKJ l hl)
    have hnb : (J l).map α ≠ ⊥ := by
      intro h0
      have hc : ⁅J l, R⁆ ≤ Subgroup.center D := by
        refine Subgroup.commutator_le.mpr fun x hx r hr => ?_
        have h3 : α x = 1 := (Subgroup.eq_bot_iff_forall _).mp h0 _ ⟨x, hx, rfl⟩
        have h4 : QuotientGroup.mk' (Subgroup.center R) ⟨x * r * x⁻¹, hconj x r hr⟩ =
            QuotientGroup.mk' (Subgroup.center R) ⟨r, hr⟩ := by
          have h5 := DFunLike.congr_fun h3 (QuotientGroup.mk' (Subgroup.center R) ⟨r, hr⟩)
          rw [hα] at h5
          exact h5
        have h6 := QuotientGroup.eq.mp h4.symm
        have h7 : r⁻¹ * (x * r * x⁻¹) ∈ Subgroup.center D := hS.central ⟨_, h6, rfl⟩
        have h8 := Subgroup.mem_center_iff.mp h7 r
        rw [mul_inv_cancel_left] at h8
        have h9 : ⁅x, r⁆ = r⁻¹ * (x * r * x⁻¹) := by
          rw [commutatorElement_def]
          exact mul_inv_eq_iff_eq_mul.mpr h8
        rw [h9]
        exact h7
      have htriv := eq_bot_of_central_action ρ hρ R (J l) hS.irr (hJ.perf l) hc
      refine hact fun x hx v => ?_
      rw [htriv, Subgroup.mem_bot] at hx
      rw [hx, map_one, Module.End.one_apply]
    have hnorm : (((J l).map α).subgroupOf (K.map α)).Normal := by
      refine ⟨fun x hx y => ?_⟩
      obtain ⟨x0, hx0, ex⟩ := hx
      obtain ⟨y0, -, ey⟩ := y.2
      refine ⟨y0 * x0 * y0⁻¹, (hJ.normal l).conj_mem x0 hx0 y0, ?_⟩
      change α (y0 * x0 * y0⁻¹) = (y : MulAut _) * (x : MulAut _) * (y : MulAut _)⁻¹
      rw [map_mul, map_mul, map_inv, ex, ey]
      rfl
    rcases hnorm.eq_bot_or_eq_top with h | h
    · refine absurd ((Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_) hnb
      have h3 : (⟨x, hle hx⟩ : K.map α) ∈ ((J l).map α).subgroupOf (K.map α) := hx
      rw [h, Subgroup.mem_bot] at h3
      exact congrArg Subtype.val h3
    · refine le_antisymm hle fun y hy => ?_
      have h3 : (⟨y, hy⟩ : K.map α) ∈ ((J l).map α).subgroupOf (K.map α) :=
        h ▸ Subgroup.mem_top _
      exact h3
  by_contra hll
  have h3 : ⁅K.map α, K.map α⁆ = (⁅J l, J l'⁆).map α := by
    rw [Subgroup.map_commutator, onto l hl h1, onto l' hl' h2]
  have h4 : ⁅K.map α, K.map α⁆ = K.map α := by
    rw [← Subgroup.map_commutator, hKp]
  have := hJ.solv l l' hll
  have : Group.IsSolvable (K.map α) := by
    have : Group.IsSolvable ((⁅J l, J l'⁆).map α) :=
      Group.isSolvable_of_surjective (f := α.subgroupMap ⁅J l, J l'⁆)
        (α.subgroupMap_surjective _)
    rw [h4.symm.trans h3]
    exact this
  have h5 : K.map α = ⊥ := LiftAux.eq_bot_of_perfect_solvable h4
  exact (Subgroup.nontrivial_iff_ne_bot (K.map α)).mp inferInstance h5

/-- In a faithful irreducible representation at most `dim / 2` members of a family act. -/
theorem two_mul_active_faithful (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial V]
    (hJ : OrthoAux.Family J) (ρ : Representation k D V) (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hdim : finrank k V ≤ 19 ∨ (p = 2 ∧ finrank k V ≤ 24)) :
    2 * (OrthoAux.active ρ J).ncard ≤ finrank k V := by
  classical
  have hp : p.Prime := Fact.out
  have hJn : ∀ i, (J i).Normal := hJ.normal
  have hpair : ∀ i j, i ≠ j → Pair (J i) (J j) := fun i j hij =>
    ⟨hJ.perf i, hJ.perf j, fun x _ a ha => (hJ.normal i).conj_mem a ha x,
      fun x _ a ha => (hJ.normal j).conj_mem a ha x, hJ.solv i j hij⟩
  by_cases hcomm : ∀ i ∈ OrthoAux.active ρ J, ∀ j ∈ OrthoAux.active ρ J, i ≠ j →
      ∀ a ∈ J i, ∀ b ∈ J j, ρ a * ρ b = ρ b * ρ a
  · have h2 : 2 ^ (OrthoAux.active ρ J).ncard ≤ finrank k V := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      refine TensorBoundAux.two_pow_le_finrank _ V (fun i => ρ '' (J i : Set D)) ?_ ?_ ?_
      · rintro i hi j hj hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [Set.Finite.mem_toFinset] at hi hj
        exact hcomm i hi j hj hij a ha b hb
      · intro i hi
        rw [Set.Finite.mem_toFinset] at hi
        by_contra h
        push Not at h
        refine hi fun a ha v => ?_
        have := hom_trivial_of_commute (perfect_type (hJ.perf i))
          ((MonoidHom.toHomUnits ρ).comp (J i).subtype) (fun x y => Units.ext (by
            simpa using h _ ⟨x, x.2, rfl⟩ _ ⟨y, y.2, rfl⟩)) ⟨a, ha⟩
        have h' := congrArg (fun u : (Module.End k V)ˣ => (u : Module.End k V) v) this
        simpa using h'
      · intro W hW
        refine hirr W fun g => ?_
        let S : Subgroup D :=
          { carrier := {g | (∀ w ∈ W, ρ g w ∈ W) ∧ ∀ w ∈ W, ρ g⁻¹ w ∈ W}
            one_mem' := by simp
            mul_mem' := fun {x y} hx hy => by
              refine ⟨fun w hw => ?_, fun w hw => ?_⟩
              · rw [map_mul]; exact hx.1 _ (hy.1 w hw)
              · rw [mul_inv_rev, map_mul]; exact hy.2 _ (hx.2 w hw)
            inv_mem' := fun {x} hx => ⟨hx.2, by simpa using hx.1⟩ }
        have hS : ⨆ i, J i ≤ S := by
          refine iSup_le fun i a ha => ?_
          by_cases hi : i ∈ OrthoAux.active ρ J
          · have hi' : i ∈ (Set.toFinite (OrthoAux.active ρ J)).toFinset :=
              (Set.Finite.mem_toFinset _).mpr hi
            exact ⟨fun w hw => hW i hi' _ ⟨a, ha, rfl⟩ w hw,
              fun w hw => hW i hi' _ ⟨a⁻¹, inv_mem ha, rfl⟩ w hw⟩
          · have hfix : OrthoAux.Fixes ρ (J i) := not_not.mp hi
            exact ⟨fun w hw => by rwa [hfix a ha], fun w hw => by rwa [hfix _ (inv_mem ha)]⟩
        exact (hS (hJ.gen ▸ Subgroup.mem_top g)).1
    rcases Nat.eq_zero_or_pos (OrthoAux.active ρ J).ncard with h0 | h0
    · omega
    · exact (OrthoAux.two_mul_le_two_pow _ h0).trans h2
  -- two members do not commute: this is the obstruction in dimension sixteen
  push Not at hcomm
  obtain ⟨i, -, j, -, hij, a, ha, b, hb, hab⟩ := hcomm
  have hne : ⁅J i, J j⁆ ≠ ⊥ := fun h => by
    have h1 : ⁅a, b⁆ ∈ ⁅J i, J j⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact hab (by rw [← map_mul, ← map_mul, h1])
  have h16 : 16 ≤ finrank k V ∧ finrank k V ≤ 19 := by
    by_contra h
    have had : finrank k V ≤ 15 ∨ (p = 2 ∧ finrank k V ≤ 24) := by omega
    have := hJn i
    have := hJn j
    refine hne (normal_pgroup_eq_bot (p := p) ρ hρ hirr _ ?_)
    rintro ⟨g, hg⟩
    obtain ⟨e, q, hq, hoq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
    refine ⟨e, Subtype.ext (hρ ?_)⟩
    change ρ (g ^ p ^ e) = ρ 1
    have hord : (orderOf (g ^ p ^ e)).Coprime p := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos e)]
      exact (hp.coprime_iff_not_dvd.mpr hq).symm
    rw [map_one]
    exact core_all _ p hp had k D (J i) (J j) (hpair i j hij) V rfl ρ _ (pow_mem hg _) hord
  -- all the other members together
  obtain ⟨K, hK⟩ : ∃ K : Subgroup D, K = ⨆ l : {l // l ≠ i}, J l := ⟨_, rfl⟩
  have hKJ : ∀ l, l ≠ i → J l ≤ K := fun l hl =>
    hK ▸ le_iSup (fun l : {l // l ≠ i} => J l) ⟨l, hl⟩
  have hKn : K.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have h1 : K.map (MulAut.conj g).toMonoidHom ≤ K := by
      conv_lhs => rw [hK]
      rw [Subgroup.map_iSup]
      refine iSup_le fun l => ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hKJ l.1 l.2 ((hJ.normal l.1).conj_mem y hy g)
    exact h1 ⟨x, hx, rfl⟩
  have hJK : J j ≤ K := hKJ j hij.symm
  have hsup : J i ⊔ K = ⊤ := by
    refine eq_top_iff.mpr (hJ.gen ▸ iSup_le fun l => ?_)
    by_cases hl : l = i
    · exact hl ▸ le_sup_left
    · exact le_sup_of_le_right (hKJ l hl)
  have hsolv : Group.IsSolvable (⁅J i, K⁆ : Subgroup D) := by
    have hle : ⁅J i, K⁆ ≤ solvRadical D := by
      let q := QuotientGroup.mk' (solvRadical D)
      have h1 : K.map q ≤ Subgroup.centralizer ((J i).map q : Set (D ⧸ solvRadical D)) := by
        rw [hK, Subgroup.map_iSup]
        refine iSup_le fun l => ?_
        rintro _ ⟨y, hy, rfl⟩
        refine Subgroup.mem_centralizer_iff.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        refine commutatorElement_eq_one_iff_mul_comm.mp ?_
        rw [← map_commutatorElement]
        refine (QuotientGroup.eq_one_iff _).mpr ?_
        have := hJ.normal i
        have := hJ.normal l.1
        have h2 := hJ.solv i l.1 l.2.symm
        exact le_solvRadical _ inferInstance h2 (Subgroup.commutator_mem_commutator hx hy)
      have h3 : ⁅(J i).map q, K.map q⁆ = ⊥ := by
        rw [Subgroup.commutator_comm]
        exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr h1
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h3
      exact h3
    have := (text_solvRadical_proved D).1
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
  have hKp : ⁅K, K⁆ = K := by
    rw [hK]
    exact sup_perfect _ fun l => hJ.perf l.1
  have hP : Pair (J i) K := ⟨hJ.perf i, hKp, fun x _ y hy => (hJ.normal i).conj_mem y hy x,
    fun x _ y hy => hKn.conj_mem y hy x, hsolv⟩
  have hne' : ⁅J i, K⁆ ≠ ⊥ := fun h =>
    hne (eq_bot_iff.mpr ((Subgroup.commutator_mono le_rfl hJK).trans h.le))
  have := hJn i
  obtain ⟨R, hR⟩ : ∃ R : Subgroup D, R = ⁅J i, K⁆ := ⟨_, rfl⟩
  have hRn : R.Normal := by
    rw [hR]
    infer_instance
  obtain ⟨-, hd16, hS⟩ := UniqueAux.sixteen_core hp h16.1 h16.2 hP hsup rfl ρ hρ hirr hne'
  rw [← hR] at hS
  have hcard : (OrthoAux.active ρ J).ncard ≤ 2 := by
    have h1 : (OrthoAux.active ρ J \ {i}).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun x hx y hy =>
        active_unique hJ ρ hρ i K R hKJ hKp hS x y hx.2 hy.2 hx.1 hy.1
    have h2 : OrthoAux.active ρ J ⊆ insert i (OrthoAux.active ρ J \ {i}) := fun x hx => by
      by_cases h : x = i
      · exact h ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hx, h⟩
    have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    omega
  omega

/-- In every representation of an admissible dimension at most `dim / 2` members act. -/
theorem two_mul_active (p : ℕ) [Fact p.Prime] [CharP k p] (hJ : OrthoAux.Family J) (n : ℕ)
    (hn : n ≤ 19 ∨ (p = 2 ∧ n ≤ 24)) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k D V), finrank k V = n → 2 * (OrthoAux.active ρ J).ncard ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ hV
    rcases subsingleton_or_nontrivial V with hs | hnt
    · have : OrthoAux.active ρ J = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi => hi fun a _ v => Subsingleton.elim _ _
      simp [this]
    by_cases hirr : ∀ W, OrthoAux.Inv ρ W → W = ⊥ ∨ W = ⊤
    · -- pass to the faithful quotient
      let q := QuotientGroup.mk' (MonoidHom.ker ρ)
      let J' : ι → Subgroup (D ⧸ MonoidHom.ker ρ) := fun i => (J i).map q
      let ρ' := faithfulQuot ρ
      have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
      have hJ' : OrthoAux.Family J' := by
        refine ⟨fun i => LiftAux.map_perfect (hJ.perf i) q, fun i =>
          Subgroup.Normal.map (hJ.normal i) q hq, fun i j hij => ?_, ?_⟩
        · change Group.IsSolvable (⁅(J i).map q, (J j).map q⁆ : Subgroup _)
          rw [← Subgroup.map_commutator]
          have := hJ.solv i j hij
          exact Group.isSolvable_of_surjective (f := q.subgroupMap ⁅J i, J j⁆)
            (q.subgroupMap_surjective _)
        · change ⨆ i, (J i).map q = ⊤
          rw [← Subgroup.map_iSup, hJ.gen, Subgroup.map_top_of_surjective q hq]
      have hact : OrthoAux.active ρ J ⊆ OrthoAux.active ρ' J' := fun i hi h =>
        hi fun a ha v => h (q a) ⟨a, ha, rfl⟩ v
      have h := two_mul_active_faithful p hJ' ρ' (faithfulQuot_injective ρ)
        (fun W hW => hirr W fun g w hw => hW (q g) w hw) (by rw [hV]; exact hn)
      have := Set.ncard_le_ncard hact (Set.toFinite _)
      omega
    push Not at hirr
    obtain ⟨W, hW, hW0, hW1⟩ := hirr
    have hsum := Submodule.finrank_quotient_add_finrank W
    have hWpos : 0 < finrank k W :=
      Nat.pos_of_ne_zero fun h => hW0 (Submodule.finrank_eq_zero.mp h)
    have hWlt : finrank k W < finrank k V := Submodule.finrank_lt hW1
    have h1 := ih (finrank k W) (by omega) (by omega) W (OrthoAux.subRep ρ W hW) rfl
    have h2 := ih (finrank k (V ⧸ W)) (by omega) (by omega) (V ⧸ W)
      (OrthoAux.quotRep ρ W hW) rfl
    have hsub : OrthoAux.active ρ J ⊆ OrthoAux.active (OrthoAux.subRep ρ W hW) J ∪
        OrthoAux.active (OrthoAux.quotRep ρ W hW) J := by
      intro i hi
      by_contra h
      rw [Set.mem_union, not_or] at h
      refine hi (OrthoAux.fixes_of_filtration p ρ (J i) (hJ.perf i) W ?_ ?_)
      · exact (OrthoAux.fixes_sub_iff ρ W hW _).mp (not_not.mp h.1)
      · exact (OrthoAux.fixes_quot_iff ρ W hW _).mp (not_not.mp h.2)
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega

end Bound

/-- A faithful representation of an admissible dimension. -/
theorem linear (p : ℕ) [Fact p.Prime] {k V X : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Group X] [Finite X]
    (ρ : Representation k X V) (hρ : Function.Injective ρ)
    (hm : finrank k V ≤ 19 ∨ (p = 2 ∧ finrank k V ≤ 24)) {n : ℕ} (h : Spread X n) :
    2 * n ≤ finrank k V := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  set S : Subgroup X := ⨆ i, J i with hS
  have hfam := OrthoAux.family_iSup J h1 h3 h4
  have h := two_mul_active p hfam (finrank k V) hm V (ρ.comp S.subtype) rfl
  have hall : OrthoAux.active (ρ.comp S.subtype) (fun i => (J i).subgroupOf S) = Set.univ := by
    refine Set.eq_univ_of_forall fun i hf => h2 i ?_
    refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha => ?_
    have haS : a ∈ S := le_iSup J i ha
    have h5 : ρ a = 1 := LinearMap.ext fun v => hf ⟨a, haS⟩ ha v
    exact hρ (h5.trans (map_one ρ).symm)
  rw [hall, Set.ncard_univ, Nat.card_fin] at h
  exact h

/-- A faithful action by semilinear permutations of a space of admissible dimension. -/
theorem semilinear (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p] (d : ℕ)
    (hd : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24)) {H : Type} [Group H] [Finite H]
    (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F)) {n : ℕ} (h : Spread H n) : 2 * n ≤ d := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  set S : Subgroup H := ⨆ i, J i with hS
  have hSp : Spread S n := of_family S J (fun i => le_iSup J i) h1 h2 h3 h4
  have htop : ⁅(⊤ : Subgroup (⊤ : Subgroup S)), (⊤ : Subgroup (⊤ : Subgroup S))⁆ = ⊤ := by
    refine perfect_type ?_
    exact perfect_type (sup_perfect J h1)
  obtain ⟨ρ, -, hρ, -⟩ := ResidualAux.semilinear_data d (φ.comp S.subtype)
    (hφ.comp S.subtype_injective) (fun x => hsl _) (⊤ : Subgroup S) htop
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let ε : S →* (⊤ : Subgroup S) := Subgroup.topEquiv.symm.toMonoidHom
  have hε : Function.Injective ε := Subgroup.topEquiv.symm.injective
  have h := linear p (ρ.comp ε) (fun a b e => hε (hρ e))
    (by rw [Module.finrank_fin_fun]; exact hd) hSp
  rwa [Module.finrank_fin_fun] at h

/-- Five such subgroups do not fit into the permutations of nine points. -/
theorem perm (s : ℕ) (hs : s ≤ 9) : ¬ Spread (Equiv.Perm (Fin s)) 5 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : Equiv.Perm (Fin s) →* Equiv.Perm (Fin s → ZMod 2) :=
    { toFun := fun σ => Equiv.arrowCongr σ (Equiv.refl (ZMod 2))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro a b hab
    refine Equiv.ext fun i => ?_
    have h1 := congrFun (DFunLike.congr_fun hab (Pi.single i 1)) (a i)
    change (Pi.single i 1 : Fin s → ZMod 2) (a.symm (a i)) =
      (Pi.single i 1 : Fin s → ZMod 2) (b.symm (a i)) at h1
    rw [a.symm_apply_apply, Pi.single_eq_same] at h1
    by_contra hne
    have h2 : b.symm (a i) ≠ i := fun e => hne (by
      have := congrArg b e
      rwa [b.apply_symm_apply] at this)
    rw [Pi.single_eq_of_ne h2] at h1
    exact one_ne_zero h1
  have hsl : ∀ σ, φ σ ∈ semilinearGroup (ZMod 2) (Fin s → ZMod 2) := fun σ =>
    ⟨fun _ _ => rfl, RingEquiv.refl _, fun _ _ => rfl⟩
  have := semilinear 2 s (Or.inl (by omega)) φ hφ hsl h
  omega

end SpreadAux

end CosetCSP
