/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Wreath
import CosetCSP.Defs.Examples
import CosetCSP.Proofs.Radical

/-!
# Two examples of Phase-B groups

For a non-solvable finite simple group `S`, the base group of `S ≀ A_5` has trivial centralizer. So
the solvable radical is trivial and every minimal normal subgroup lies in the base group; the
outer-socle quotient therefore maps onto the top group `A_5`. The alternating group `A_25` contains
a copy of `A_5 ≀ A_5` through the action of the wreath product on pairs.
-/

namespace CosetCSP

namespace PhaseBAux

/-- A group with a normal subgroup `B` of trivial centralizer and trivial solvable radical, whose
quotient by `B` is not solvable, does not have a solvable outer-socle quotient. -/
theorem not_outerSolvable_of_base {G : Type*} [Group G] (B : Subgroup G) [B.Normal]
    (hcent : Subgroup.centralizer (B : Set G) = ⊥) (hrad : solvRadical G = ⊥)
    (hq : ¬ Group.IsSolvable (G ⧸ B)) : ¬ OuterSocleQuotientSolvable G := by
  intro hs
  have : Group.IsSolvable (G ⧸ socleLift G) := hs
  let q := QuotientGroup.mk' (solvRadical G)
  have hker : q.ker = ⊥ := by rw [QuotientGroup.ker_mk', hrad]
  have hsocle : socle (G ⧸ solvRadical G) ≤ B.map q := by
    refine iSup_le fun ⟨M, hM⟩ => ?_
    obtain ⟨hMn, hMne, hMmin⟩ := hM
    have : (B.map q).Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
    have hmeet : M ⊓ B.map q ≠ ⊥ := by
      intro h
      apply hMne
      rw [Subgroup.eq_bot_iff_forall]
      intro m hm
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical G) m
      have hg : g ∈ Subgroup.centralizer (B : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro b hb
        have hcomm : Commute (q g) (q b) :=
          Subgroup.commute_of_normal_of_disjoint M (B.map q) hMn inferInstance
            (disjoint_iff.mpr h) _ _ hm (Subgroup.mem_map_of_mem q hb)
        have hinj : Function.Injective q := (MonoidHom.ker_eq_bot_iff q).mp hker
        exact hinj (by rw [map_mul, map_mul]; exact hcomm.eq.symm)
      rw [hcent, Subgroup.mem_bot] at hg
      change q g = 1
      rw [hg, map_one]
    rcases hMmin (M ⊓ B.map q) inferInstance inf_le_left with h | h
    · exact absurd h hmeet
    · exact h.ge.trans inf_le_right
  have hle : socleLift G ≤ B := by
    refine (Subgroup.comap_mono hsocle).trans ?_
    rw [Subgroup.comap_map_eq_self (hker.le.trans bot_le)]
  apply hq
  exact Group.isSolvable_of_surjective (QuotientGroup.map_surjective_of_surjective
    (socleLift G) B (MonoidHom.id G) (QuotientGroup.mk'_surjective B)
    (show socleLift G ≤ B.comap (MonoidHom.id G) from hle))

/-- `A_5` is not solvable. -/
theorem not_solvable_A5 : ¬ Group.IsSolvable A5 := by
  intro h
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := A5)).mpr h
  let a : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let b : A5 := ⟨Equiv.swap 2 3 * Equiv.swap 3 4, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hab := congrArg (fun c : A5 => (c : Equiv.Perm (Fin 5))) (hcomm a b)
  exact absurd hab (by decide)

section Simple

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

omit [Finite S] in
/-- The centre of a non-solvable simple group is trivial. -/
theorem eq_one_of_central (hS : ¬ Group.IsSolvable S) (z : S) (hz : ∀ a : S, a * z = z * a) :
    z = 1 := by
  have hmem : z ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr hz
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · rwa [h, Subgroup.mem_bot] at hmem
  · refine absurd ((IsSimpleGroup.comm_iff_isSolvable (G := S)).mp fun x y => ?_) hS
    exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top y)) x

/-- The wreath product `S ≀ A_5`. -/
abbrev W (S : Type) [Group S] : Type := Wreath S (alternatingGroup (Fin 5))

/-- The base group of `S ≀ A_5`. -/
abbrev base (S : Type) [Group S] : Subgroup (W S) :=
  (SemidirectProduct.inl : (Fin 5 → S) →* W S).range

instance (S : Type) [Group S] : (base S).Normal := by
  rw [base, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

omit [Finite S] in
theorem centralizer_base (hS : ¬ Group.IsSolvable S) :
    Subgroup.centralizer (base S : Set (W S)) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro w hw
  rw [Subgroup.mem_centralizer_iff] at hw
  have key : ∀ (g : Fin 5 → S) (i : Fin 5),
      g i * w.left i = w.left i * g ((w.right : Equiv.Perm (Fin 5))⁻¹ i) := by
    intro g i
    have h := congrArg (fun x : W S => x.left i) (hw (SemidirectProduct.inl g) ⟨g, rfl⟩)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, Pi.mul_apply] at h
    exact h
  have hright : (w.right : Equiv.Perm (Fin 5)) = 1 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : S)
    rw [← inv_eq_one]
    ext1 i
    by_contra hne
    have h := key (Pi.mulSingle i a) i
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simpa using hne), mul_one,
      mul_eq_right] at h
    exact ha h
  have hleft : w.left = 1 := by
    funext i
    refine eq_one_of_central hS _ fun a => ?_
    have h := key (fun _ => a) i
    simpa [hright] using h
  exact SemidirectProduct.ext hleft (Subtype.ext hright)

instance (S : Type) [Group S] [Finite S] : Finite (W S) :=
  Finite.of_injective (fun w : W S => (w.left, w.right)) fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem solvRadical_wreath (hS : ¬ Group.IsSolvable S) : solvRadical (W S) = ⊥ := by
  obtain ⟨hsol, -⟩ := text_solvRadical_proved (W S)
  have hbase : (solvRadical (W S)).comap (SemidirectProduct.inl : (Fin 5 → S) →* W S) = ⊥ := by
    set M := (solvRadical (W S)).comap (SemidirectProduct.inl : (Fin 5 → S) →* W S) with hM
    have hMsol : Group.IsSolvable M := by
      let f : M →* solvRadical (W S) :=
        ((SemidirectProduct.inl : (Fin 5 → S) →* W S).comp M.subtype).codRestrict _ fun x => x.2
      have hf : Function.Injective f := fun x y h => Subtype.ext
        (SemidirectProduct.inl_injective (congrArg Subtype.val h))
      have : Group.IsSolvable (solvRadical (W S)) := hsol
      exact Group.isSolvable_of_isSolvable_injective hf
    have hMn : M.Normal := by rw [hM]; infer_instance
    have hcoord : ∀ i : Fin 5, M.map (Pi.evalMonoidHom (fun _ : Fin 5 => S) i) = ⊥ := by
      intro i
      have : (M.map (Pi.evalMonoidHom (fun _ : Fin 5 => S) i)).Normal :=
        hMn.map _ (fun a => ⟨fun _ => a, rfl⟩)
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        (M.map (Pi.evalMonoidHom (fun _ : Fin 5 => S) i)) with h | h
      · exact h
      · refine absurd ?_ hS
        have : Group.IsSolvable (M.map (Pi.evalMonoidHom (fun _ : Fin 5 => S) i)) :=
          Group.isSolvable_of_surjective
            ((Pi.evalMonoidHom (fun _ : Fin 5 => S) i).subgroupMap_surjective M)
        rw [h] at this
        exact Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := S)).toMonoidHom)
          Subgroup.topEquiv.surjective
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    funext i
    have : x i ∈ M.map (Pi.evalMonoidHom (fun _ : Fin 5 => S) i) := ⟨x, hx, rfl⟩
    rwa [hcoord i, Subgroup.mem_bot] at this
  have hdisj : Disjoint (solvRadical (W S)) (base S) := by
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro x ⟨hx, g, rfl⟩
    have : g ∈ (solvRadical (W S)).comap (SemidirectProduct.inl : (Fin 5 → S) →* W S) := hx
    rw [hbase, Subgroup.mem_bot] at this
    rw [this, map_one]
  rw [eq_bot_iff, ← centralizer_base hS]
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  exact (Subgroup.commute_of_normal_of_disjoint (solvRadical (W S)) (base S) inferInstance
    inferInstance hdisj x b hx hb).eq.symm

/-- For a non-solvable simple group `S`, the wreath product `S ≀ A_5` is not Phase A. -/
theorem not_phaseA_wreath (hS : ¬ Group.IsSolvable S) : ¬ IsPhaseA (W S) := by
  intro hA
  have houter : OuterSocleQuotientSolvable (W S) := by
    have hT : IsPhaseA (⊤ : Subgroup (W S)) := text_phaseA_subgroup_proved (W S) hA ⊤
    exact phaseA_of_surjective (Subgroup.topEquiv (G := W S)).toMonoidHom
      Subgroup.topEquiv.surjective hT ⊤ |> fun h => by
      have : Group.IsSolvable ((⊤ : Subgroup (W S)) ⧸ socleLift (⊤ : Subgroup (W S))) := h
      exact Group.isSolvable_of_surjective (QuotientGroup.map_surjective_of_surjective
        (socleLift (⊤ : Subgroup (W S))) (socleLift (W S))
        (Subgroup.topEquiv (G := W S)).toMonoidHom
        ((QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.surjective)
        (Subgroup.map_le_iff_le_comap.mp
          (socleLift_map_le _ Subgroup.topEquiv.surjective)))
  refine not_outerSolvable_of_base (base S) (centralizer_base hS) (solvRadical_wreath hS)
    (fun h => ?_) houter
  refine not_solvable_A5 ?_
  let e : W S ⧸ base S ≃* A5 :=
    (QuotientGroup.quotientMulEquivOfEq SemidirectProduct.range_inl_eq_ker_rightHom).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective)
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end Simple

/-- `A_5 ≀ A_5` is not Phase A. -/
theorem not_phaseA_wreath_A5 : ¬ IsPhaseA (W A5) := by
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  exact not_phaseA_wreath not_solvable_A5

/-- The action of `A_5 ≀ A_5` on pairs: `(f, σ)` sends `(i, x)` to `(σ i, f (σ i) x)`. -/
def wreathPerm : W A5 →* Equiv.Perm (Fin 5 × Fin 5) where
  toFun w := (Equiv.prodCongrRight fun i => (w.left i : Equiv.Perm (Fin 5))) *
    Equiv.prodCongrLeft fun _ => (w.right : Equiv.Perm (Fin 5))
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [permAut]

theorem wreathPerm_apply (w : W A5) (i x : Fin 5) :
    wreathPerm w (i, x) =
      ((w.right : Equiv.Perm (Fin 5)) i,
        (w.left ((w.right : Equiv.Perm (Fin 5)) i) : Equiv.Perm (Fin 5)) x) := rfl

theorem wreathPerm_injective : Function.Injective wreathPerm := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro w hw
  have h : ∀ i x : Fin 5, ((w.right : Equiv.Perm (Fin 5)) i,
      (w.left ((w.right : Equiv.Perm (Fin 5)) i) : Equiv.Perm (Fin 5)) x) = (i, x) := by
    intro i x
    rw [← wreathPerm_apply, MonoidHom.mem_ker.mp hw, Equiv.Perm.one_apply]
  have hright : (w.right : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.ext fun i => (Prod.ext_iff.mp (h i 0)).1
  have hleft : w.left = 1 := by
    funext i
    refine Subtype.ext (Equiv.ext fun x => ?_)
    simpa [hright] using (Prod.ext_iff.mp (h i x)).2
  exact SemidirectProduct.ext hleft (Subtype.ext hright)

theorem sign_wreathPerm (w : W A5) : Equiv.Perm.sign (wreathPerm w) = 1 := by
  change Equiv.Perm.sign (_ * _) = 1
  rw [map_mul, Equiv.Perm.sign_prodCongrRight, Equiv.Perm.sign_prodCongrLeft]
  have h₁ : ∀ i, Equiv.Perm.sign (w.left i : Equiv.Perm (Fin 5)) = 1 := fun i =>
    Equiv.Perm.mem_alternatingGroup.mp (w.left i).2
  have h₂ : Equiv.Perm.sign (w.right : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp w.right.2
  simp [h₁, h₂]

/-- The copy of `A_5 ≀ A_5` inside `A_25`. -/
def toAlt25 : W A5 →* alternatingGroup (Fin 25) :=
  ((finProdFinEquiv.permCongrHom : Equiv.Perm (Fin 5 × Fin 5) ≃* Equiv.Perm (Fin (5 * 5))
    ).toMonoidHom.comp wreathPerm).codRestrict _ fun w => by
    rw [Equiv.Perm.mem_alternatingGroup]
    exact (Equiv.Perm.sign_permCongr _ _).trans (sign_wreathPerm w)

theorem toAlt25_injective : Function.Injective toAlt25 := fun _ _ h =>
  wreathPerm_injective (finProdFinEquiv.permCongrHom.injective (congrArg Subtype.val h))

end PhaseBAux

/-- `A_5 ≀ A_5` is a Phase-B group. -/
theorem text_phaseB_wreath_proved : IsPhaseB (Wreath A5 (alternatingGroup (Fin 5))) :=
  PhaseBAux.not_phaseA_wreath_A5

/-- `A_25` is a Phase-B group. -/
theorem text_phaseB_alt_proved : IsPhaseB (alternatingGroup (Fin 25)) := by
  intro hA
  have hrange := text_phaseA_subgroup_proved _ hA PhaseBAux.toAlt25.range
  let e := MonoidHom.ofInjective PhaseBAux.toAlt25_injective
  exact PhaseBAux.not_phaseA_wreath_A5
    (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hrange)

end CosetCSP
