/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PhaseAClosure

/-!
# The socle of a finite group with trivial solvable radical

The socle is the direct product of its simple direct factors, none of which is abelian. A finite
group in which every isomorphism type occurs at most four times among these factors has a solvable
quotient by its socle, given that the outer automorphism groups of finite simple groups are
solvable: the group permutes the factors of each isomorphism type, and an element which fixes every
factor and acts on each by an inner automorphism lies in the socle.
-/

namespace CosetCSP

namespace SocleStructureAux

open PhaseAAux

variable {G : Type} [Group G] [Finite G]

section Factors

variable (hG : solvRadical G = ⊥)

include hG

theorem socleGen : SocleGen (socle G) :=
  socleGen_socle (nonab_of_solvRadical_eq_bot hG)

/-- A simple direct factor of the socle is a minimal normal subgroup of the socle. -/
theorem minimalNormal_of_factor {E : Subgroup G} (hE : E ∈ socleFactors G) :
    IsMinimalNormal (E.subgroupOf (socle G)) := by
  obtain ⟨hle, hnorm, hsimple⟩ := hE
  have hn : (E.subgroupOf (socle G)).Normal := ⟨fun e he s => hnorm s s.2 e he⟩
  let f : E.subgroupOf (socle G) ≃* E := Subgroup.subgroupOfEquivOfLe hle
  have : IsSimpleGroup (E.subgroupOf (socle G)) := f.isSimpleGroup
  refine ⟨hn, (Subgroup.nontrivial_iff_ne_bot _).mp inferInstance, fun Z hZ hZle => ?_⟩
  rcases bot_or_top this (Z.subgroupOf (E.subgroupOf (socle G))) (hZ.subgroupOf _) with h | h
  · refine Or.inl ((Subgroup.eq_bot_iff_forall Z).mpr fun z hz => ?_)
    have : (⟨z, hZle hz⟩ : E.subgroupOf (socle G)) ∈
        Z.subgroupOf (E.subgroupOf (socle G)) := hz
    rw [h, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · refine Or.inr (le_antisymm hZle fun e he => ?_)
    have : (⟨e, he⟩ : E.subgroupOf (socle G)) ∈ Z.subgroupOf (E.subgroupOf (socle G)) :=
      h ▸ Subgroup.mem_top _
    exact this

/-- A minimal normal subgroup of the socle is a simple direct factor. -/
theorem factor_of_minimalNormal {D : Subgroup (socle G)} (hD : IsMinimalNormal D) :
    D.map (socle G).subtype ∈ socleFactors G := by
  refine ⟨Subgroup.map_subtype_le D, ?_, ?_⟩
  · rintro s hs _ ⟨d, hd, rfl⟩
    exact ⟨⟨s, hs⟩ * d * (⟨s, hs⟩ : socle G)⁻¹, hD.1.conj_mem d hd _, rfl⟩
  · have := (socleGen hG).isSimpleGroup hD
    exact (D.equivMapOfInjective (socle G).subtype (socle G).subtype_injective).symm.isSimpleGroup

theorem factor_nonab {E : Subgroup G} (hE : E ∈ socleFactors G) :
    ¬ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := fun hab =>
  (socleGen hG).nonab _ (minimalNormal_of_factor hG hE) fun a ha b hb =>
    Subtype.ext (hab a ha b hb)

theorem socle_le_iSup_factors : socle G ≤ ⨆ E : socleFactors G, (E : Subgroup G) := by
  intro s hs
  have h : (⊤ : Subgroup (socle G)) ≤
      (⨆ E : socleFactors G, (E : Subgroup G)).comap (socle G).subtype := by
    rw [← (socleGen hG).iSup_eq_top]
    refine iSup_le fun ⟨D, hD⟩ => Subgroup.map_le_iff_le_comap.mp ?_
    exact le_iSup (fun E : socleFactors G => (E : Subgroup G))
      ⟨_, factor_of_minimalNormal hG hD⟩
  exact h (Subgroup.mem_top (⟨s, hs⟩ : socle G))

/-- The factors, as subgroups of the socle. -/
abbrev part (_ : solvRadical G = ⊥) (E : socleFactors G) : Subgroup (socle G) :=
  (E : Subgroup G).subgroupOf (socle G)

theorem part_commute :
    Pairwise fun E F : socleFactors G => ∀ x y : socle G, x ∈ part hG E → y ∈ part hG F →
      Commute x y := by
  intro E F hne x y hx hy
  refine commute_of_ne (minimalNormal_of_factor hG E.2) (minimalNormal_of_factor hG F.2)
    (fun h => hne (Subtype.ext ?_)) hx hy
  have h' := congrArg (Subgroup.map (socle G).subtype) h
  rwa [Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
    inf_of_le_left E.2.1, inf_of_le_left F.2.1] at h'

theorem part_iSupIndep : iSupIndep (part hG) := by
  refine iSupIndep_def.mpr fun E => Subgroup.disjoint_def.mpr fun {x} hx hjoin => ?_
  have hcen : (⨆ F, ⨆ (_ : F ≠ E), part hG F) ≤
      Subgroup.centralizer (part hG E : Set (socle G)) := by
    refine iSup₂_le fun F hF y hy => Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    exact part_commute hG (Ne.symm hF) z y hz hy
  have hx' := hcen hjoin
  have : x ∈ Subgroup.center (socle G) := by
    refine Subgroup.mem_center_iff.mpr fun s => ?_
    have hs : s ∈ Subgroup.centralizer {x} := by
      have : (⊤ : Subgroup (socle G)) ≤ Subgroup.centralizer {x} := by
        rw [← (socleGen hG).iSup_eq_top]
        refine iSup_le_centralizer _ _ fun ⟨D, hD⟩ d hd z hz => ?_
        rw [Set.mem_singleton_iff.mp hz]
        by_cases h : D = part hG E
        · exact (Subgroup.mem_centralizer_iff.mp hx' d (h ▸ hd)).symm
        · exact commute_of_ne (minimalNormal_of_factor hG E.2) hD (Ne.symm h) hx hd
      exact this (Subgroup.mem_top s)
    exact (Subgroup.mem_centralizer_iff.mp hs x rfl).symm
  rwa [(socleGen hG).center_eq_bot, Subgroup.mem_bot] at this

theorem iSup_part : (⨆ E, part hG E) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← (socleGen hG).iSup_eq_top]
  refine iSup_le fun ⟨D, hD⟩ => ?_
  have h : part hG ⟨_, factor_of_minimalNormal hG hD⟩ = D := by
    refine Subgroup.map_injective (socle G).subtype_injective ?_
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left (Subgroup.map_subtype_le D)]
  exact le_trans (le_of_eq h.symm) (le_iSup (part hG) ⟨_, factor_of_minimalNormal hG hD⟩)

/-- The centralizer of the socle is trivial. -/
theorem eq_one_of_centralizes (c : G) (hc : ∀ s ∈ socle G, s * c = c * s) : c = 1 := by
  have hmem : c ∈ Subgroup.centralizer (socle G : Set G) :=
    Subgroup.mem_centralizer_iff.mpr hc
  by_contra hne
  obtain ⟨D, hD, hle⟩ := exists_minimalNormal_le (Subgroup.centralizer (socle G : Set G))
    inferInstance fun h => hne (by rwa [h, Subgroup.mem_bot] at hmem)
  refine nonab_of_solvRadical_eq_bot hG D hD fun a ha b hb => ?_
  have hbS : b ∈ socle G :=
    le_iSup (fun N : {N : Subgroup G // IsMinimalNormal N} => N.1) ⟨D, hD⟩ hb
  exact (Subgroup.mem_centralizer_iff.mp (hle ha) b hbS).symm

/-- An element which acts on every simple direct factor of the socle as some element of that
factor does lies in the socle. -/
theorem mem_socle_of_inner (g : G)
    (h : ∀ F : socleFactors G, ∃ u ∈ F.1, ∀ x ∈ F.1, g * x * g⁻¹ = u * x * u⁻¹) :
    g ∈ socle G := by
  classical
  have : Fintype (socleFactors G) := Fintype.ofFinite _
  choose e heF he using h
  let u : ∀ E : socleFactors G, part hG E := fun E =>
    ⟨⟨e E, E.2.1 (heF E)⟩, heF E⟩
  set φ := Subgroup.noncommPiCoprod (part_commute hG) with hφ
  set s : socle G := φ u with hs
  have hact : ∀ (F : socleFactors G) (x : part hG F),
      s * (x : socle G) * s⁻¹ = (u F : socle G) * x * (u F : socle G)⁻¹ := by
    intro F x
    have hsplit : u = Pi.mulSingle F (u F) * Function.update u F 1 := by
      funext E
      by_cases h : E = F
      · subst h
        rw [Pi.mul_apply, Pi.mulSingle_eq_same, Function.update_self, mul_one]
      · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, Function.update_of_ne h, one_mul]
    have hcomm : Commute (Pi.mulSingle F x) (Function.update u F 1) := by
      funext E
      by_cases h : E = F
      · subst h
        simp only [Pi.mul_apply, Function.update_self, mul_one, one_mul]
      · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, one_mul, mul_one]
    have h1 := hcomm.map φ
    rw [hφ, Subgroup.noncommPiCoprod_mulSingle, ← hφ] at h1
    have h2 : s = (u F : socle G) * φ (Function.update u F 1) := by
      rw [hs]
      conv_lhs => rw [hsplit]
      rw [map_mul, hφ, Subgroup.noncommPiCoprod_mulSingle]
    rw [h2, mul_inv_rev]
    have h3 : φ (Function.update u F 1) * (x : socle G) *
        (φ (Function.update u F 1))⁻¹ = x := by
      rw [← h1.eq, mul_inv_cancel_right]
    conv_rhs => rw [← h3]
    group
  have hc : s.1⁻¹ * g = 1 := by
    refine eq_one_of_centralizes hG _ fun y hy => ?_
    have hle : socle G ≤ Subgroup.centralizer {s.1⁻¹ * g} := by
      refine (socle_le_iSup_factors hG).trans (iSup_le fun F x hx => ?_)
      refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
      rw [Set.mem_singleton_iff.mp hz]
      have h1 : g * x * g⁻¹ = e F * x * (e F)⁻¹ := he F x hx
      have h2 : s.1 * x * s.1⁻¹ = e F * x * (e F)⁻¹ :=
        congrArg Subtype.val (hact F ⟨⟨x, F.2.1 hx⟩, hx⟩)
      have h3 : g * x * g⁻¹ = s.1 * x * s.1⁻¹ := h1.trans h2.symm
      have h4 : (s.1⁻¹ * g) * x * (s.1⁻¹ * g)⁻¹ = x := by
        have : (s.1⁻¹ * g) * x * (s.1⁻¹ * g)⁻¹ =
            s.1⁻¹ * (g * x * g⁻¹) * s.1 := by group
        rw [this, h3]
        group
      exact mul_inv_eq_iff_eq_mul.mp h4
    exact (Subgroup.mem_centralizer_iff.mp (hle hy) _ rfl).symm
  have : g = s.1 := (inv_mul_eq_one.mp hc).symm
  rw [this]
  exact s.2

end Factors

theorem conj_mem_factors (g : G) {E : Subgroup G} (hE : E ∈ socleFactors G) :
    E.map (MulAut.conj g).toMonoidHom ∈ socleFactors G := by
  obtain ⟨hle, hnorm, hsimple⟩ := hE
  have hS : (socle G).Normal := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact hS.conj_mem e (hle he) g
  · rintro s hs _ ⟨e, he, rfl⟩
    have hs' : g⁻¹ * s * g ∈ socle G := by
      have := hS.conj_mem s hs g⁻¹
      rwa [inv_inv] at this
    refine ⟨(g⁻¹ * s * g) * e * (g⁻¹ * s * g)⁻¹, hnorm _ hs' e he, ?_⟩
    change g * ((g⁻¹ * s * g) * e * (g⁻¹ * s * g)⁻¹) * g⁻¹ = s * (g * e * g⁻¹) * s⁻¹
    group
  · exact ((MulAut.conj g).subgroupMap E).symm.isSimpleGroup

theorem map_conj_conj (g h : G) (E : Subgroup G) :
    (E.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      E.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

theorem map_conj_one (E : Subgroup G) : E.map (MulAut.conj (1 : G)).toMonoidHom = E := by
  rw [map_one]
  exact Subgroup.map_id E

/-- Conjugation permutes the simple direct factors of the socle. -/
def factorPerm : G →* Equiv.Perm (socleFactors G) :=
  MonoidHom.mk'
    (fun g =>
      { toFun := fun E => ⟨_, conj_mem_factors g E.2⟩
        invFun := fun E => ⟨_, conj_mem_factors g⁻¹ E.2⟩
        left_inv := fun E => Subtype.ext (by
          change (E.1.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = E.1
          rw [map_conj_conj, inv_mul_cancel, map_conj_one])
        right_inv := fun E => Subtype.ext (by
          change (E.1.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = E.1
          rw [map_conj_conj, mul_inv_cancel, map_conj_one]) })
    fun g h => Equiv.ext fun E => Subtype.ext (map_conj_conj g h E.1).symm

theorem factorPerm_val (g : G) (E : socleFactors G) :
    (factorPerm g E).1 = E.1.map (MulAut.conj g).toMonoidHom := rfl

/-- A group with trivial solvable radical whose action on the simple direct factors of the socle
has a solvable image has a solvable quotient by the socle. -/
theorem solvable_quotient_socle_of_perm (hG : solvRadical G = ⊥)
    (hOut : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range))
    (hGN : Group.IsSolvable (G ⧸ (factorPerm (G := G)).ker)) :
    Group.IsSolvable (G ⧸ socle G) := by
  classical
  have : Fintype (socleFactors G) := Fintype.ofFinite _
  set N : Subgroup G := (factorPerm (G := G)).ker with hN
  -- the socle fixes every factor
  have hSN : socle G ≤ N := by
    intro s hs
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun E => Subtype.ext ?_)
    change E.1.map (MulAut.conj s).toMonoidHom = E.1
    refine le_antisymm ?_ fun e he => ?_
    · rintro _ ⟨e, he, rfl⟩
      exact E.2.2.1 s hs e he
    · refine ⟨s⁻¹ * e * s⁻¹⁻¹, E.2.2.1 s⁻¹ (inv_mem hs) e he, ?_⟩
      change s * (s⁻¹ * e * s⁻¹⁻¹) * s⁻¹ = e
      group
  -- an element which fixes every factor normalizes it
  have hfix : ∀ g ∈ N, ∀ E : socleFactors G, E.1.map (MulAut.conj g).toMonoidHom = E.1 :=
    fun g hg E => by
      have := congrArg (fun σ : Equiv.Perm (socleFactors G) => (σ E).1)
        (MonoidHom.mem_ker.mp hg)
      exact this
  have hnorm : ∀ E : socleFactors G, N ≤ Subgroup.normalizer (E.1 : Set G) := by
    intro E g hg
    refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact (hfix g hg E).le ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, e⟩ := (hfix g hg E).ge hx
      have : y = x := (MulAut.conj g).injective e
      exact this ▸ hy
  -- the outer action on each factor
  let α : ∀ E : socleFactors G, N →* MulAut E.1 := fun E =>
    (Subgroup.normalizerMonoidHom E.1).comp (Subgroup.inclusion (hnorm E))
  have hα : ∀ (E : socleFactors G) (g : N) (x : E.1),
      ((α E g x : E.1) : G) = g.1 * x.1 * g.1⁻¹ := fun _ _ _ => rfl
  let f : ∀ E : socleFactors G,
      N →* MulAut E.1 ⧸ (MulAut.conj : E.1 →* MulAut E.1).range := fun E =>
    (QuotientGroup.mk' _).comp (α E)
  set M : Subgroup N := ⨅ E, (f E).ker with hM
  have hMn : M.Normal := Subgroup.normal_iInf_normal fun E => inferInstance
  have hMsolv : Group.IsSolvable (N ⧸ M) := by
    have : ∀ E : socleFactors G,
        Group.IsSolvable (MulAut E.1 ⧸ (MulAut.conj : E.1 →* MulAut E.1).range) := by
      intro E
      have := E.2.2.2
      exact hOut E.1
    refine solvable_of_separating
      (fun E : socleFactors G => MulAut E.1 ⧸ (MulAut.conj : E.1 →* MulAut E.1).range)
      (fun E => QuotientGroup.lift M (f E) (iInf_le (fun E => (f E).ker) E)) fun y hy => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
    exact (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_iInf.mpr fun E => hy E)
  -- an element that acts on every factor by an inner automorphism lies in the socle
  have hMS : M ≤ (socle G).subgroupOf N := by
    intro g hg
    refine mem_socle_of_inner hG g.1 fun E => ?_
    obtain ⟨e, he⟩ : ∃ e : E.1, MulAut.conj e = α E g :=
      (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_iInf.mp hg E)
    refine ⟨e.1, e.2, fun x hx => ?_⟩
    have := congrArg (fun a : MulAut E.1 => ((a ⟨x, hx⟩ : E.1) : G)) he
    exact this.symm
  have hNS : Group.IsSolvable (N ⧸ (socle G).subgroupOf N) :=
    Group.isSolvable_of_surjective (f := QuotientGroup.map M ((socle G).subgroupOf N)
      (MonoidHom.id N) hMS) (QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp Function.surjective_id) _)
  -- put the two together
  refine Group.isSolvable_of_ker_le_range
    (QuotientGroup.map ((socle G).subgroupOf N) (socle G) N.subtype le_rfl)
    (QuotientGroup.map (socle G) N (MonoidHom.id G) hSN) fun y hy => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (socle G) y
  have hx : x ∈ N := (QuotientGroup.eq_one_iff x).mp hy
  exact ⟨QuotientGroup.mk (⟨x, hx⟩ : N), rfl⟩

/-- A group with trivial solvable radical in which every isomorphism type occurs at most four
times among the simple direct factors of the socle has a solvable quotient by the socle. -/
theorem solvable_quotient_socle (hG : solvRadical G = ⊥)
    (hOut : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range))
    (h : ∀ E ∈ socleFactors G, Nat.card {E' : Subgroup G |
      E' ∈ socleFactors G ∧ Nonempty (E' ≃* E)} ≤ 4) :
    Group.IsSolvable (G ⧸ socle G) := by
  classical
  have : Fintype (socleFactors G) := Fintype.ofFinite _
  refine solvable_quotient_socle_of_perm hG hOut ?_
  set N : Subgroup G := (factorPerm (G := G)).ker with hN
  -- the quotient by the kernel permutes the factors of each isomorphism type
  have hiso : ∀ (E : socleFactors G) (g : G) (E' : socleFactors G),
      Nonempty (E'.1 ≃* E.1) ↔ Nonempty ((factorPerm g E').1 ≃* E.1) := by
    intro E g E'
    let c : E'.1 ≃* (factorPerm g E').1 := (MulAut.conj g).subgroupMap E'.1
    exact ⟨fun ⟨d⟩ => ⟨c.symm.trans d⟩, fun ⟨d⟩ => ⟨c.trans d⟩⟩
  let ρ : ∀ E : socleFactors G,
      G →* Equiv.Perm {E' : socleFactors G // Nonempty (E'.1 ≃* E.1)} := fun E =>
    MonoidHom.mk' (fun g => (factorPerm g).subtypeEquiv (hiso E g)) fun a b =>
      Equiv.ext fun x => Subtype.ext (by
        change factorPerm (a * b) x.1 = factorPerm a (factorPerm b x.1)
        rw [map_mul]
        rfl)
  have hsolv : ∀ E : socleFactors G, Group.IsSolvable
      (Equiv.Perm {E' : socleFactors G // Nonempty (E'.1 ≃* E.1)}) := by
    intro E
    refine Equiv.Perm.isSolvable ?_
    refine le_trans (le_of_eq ?_) (h E.1 E.2)
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun E' : Subgroup G => E' ∈ socleFactors G)
      (fun E' : Subgroup G => Nonempty (E' ≃* E.1)))
  have hker : ∀ E, N ≤ (ρ E).ker := by
    intro E g hg
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun x => Subtype.ext ?_)
    change factorPerm g x.1 = x.1
    rw [MonoidHom.mem_ker.mp hg]
    rfl
  refine solvable_of_separating
    (fun E : socleFactors G =>
      Equiv.Perm {E' : socleFactors G // Nonempty (E'.1 ≃* E.1)})
    (fun E => QuotientGroup.lift N (ρ E) (hker E)) fun y hy => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  refine (QuotientGroup.eq_one_iff g).mpr (MonoidHom.mem_ker.mpr (Equiv.ext fun E => ?_))
  have h1 : ρ E g = 1 := hy E
  exact congrArg (fun σ : Equiv.Perm {E' : socleFactors G // Nonempty (E'.1 ≃* E.1)} =>
    (σ ⟨E, ⟨MulEquiv.refl _⟩⟩).1) h1

end SocleStructureAux

open SocleStructureAux in
theorem text_socle_decomposition_proved (G : Type) [Group G] [Finite G] (hG : solvRadical G = ⊥) :
    (∀ E ∈ socleFactors G, ¬ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
      Nonempty (socle G ≃* ∀ E : socleFactors G, (E : Subgroup G)) := by
  classical
  refine ⟨fun E hE => factor_nonab hG hE, ?_⟩
  have : Fintype (socleFactors G) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Subgroup.noncommPiCoprod (part_commute hG)) := by
    rw [← MonoidHom.range_eq_top, Subgroup.noncommPiCoprod_range]
    exact iSup_part hG
  let e := MulEquiv.ofBijective (Subgroup.noncommPiCoprod (part_commute hG))
    ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep (part_iSupIndep hG), hsurj⟩
  exact ⟨e.symm.trans (MulEquiv.piCongrRight fun E => Subgroup.subgroupOfEquivOfLe E.2.1)⟩

open SocleStructureAux PhaseAAux in
theorem text_mmax_phaseA_proved
    (hOut : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
      Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range))
    (K : Type) [Group K] [Finite K]
    (h : ∀ H : Subgroup K, ∀ E ∈ socleFactors (H ⧸ solvRadical H),
      Nat.card {E' : Subgroup (H ⧸ solvRadical H) |
        E' ∈ socleFactors (H ⧸ solvRadical H) ∧ Nonempty (E' ≃* E)} ≤ 4) :
    IsPhaseA K := by
  intro H
  change Group.IsSolvable (H ⧸ socleLift H)
  have h1 := solvable_quotient_socle (solvRadical_quotient_eq_bot H) hOut (h H)
  obtain ⟨e⟩ := text_outer_quotient_iso_proved H
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

end CosetCSP
