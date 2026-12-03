/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.SmallAutomorphisms
import CosetCSP.Proofs.PermutationLarge
import CosetCSP.Proofs.WreathTower

/-!
# Wreath products with a group on top which need not be solvable

Let `P` be any group of permutations of at most `24` points and `S` a finite simple group which is
a quotient of a group of semilinear permutations of dimension at most `3`. Then the permutation
wreath product `Aut(S) ≀ P` is solved at every arity, given Schreier's conjecture.

* `solvable_normal_central`: in an irreducible representation of dimension at most `3` of a
  perfect group, every solvable normal subgroup is central.
* `radical_isPGroup`: so in every faithful representation of dimension at most `3` of a perfect
  group `H`, the commutator of `H` and a solvable normal subgroup is a `p`-group.
* `layered_wreath`: what the induction over sections asks holds for `Y ≀ P`, if `P` permutes at
  most `24` points, a perfect subgroup of `Y` commutes with its solvable normal subgroups modulo
  a `p`-group, and `Y` has no `s + 1` independent perfect subgroups, where `s |Ω| ≤ 24`.
* `layered_wreath_semilinear`, `solves_nonsolvable_top_proved`: the wreath products above.
-/

open scoped commutatorElement

namespace CosetCSP

namespace TopWreathAux

open SpreadAux NilSectionAux PermBoundAux FactorAux

/-! ## Two facts on perfect groups -/

/-- A homomorphism from a perfect group to a solvable group is trivial. -/
theorem hom_trivial {G H : Type} [Group G] [Finite G] [Group H] [Group.IsSolvable H]
    (hG : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) (f : G →* H) (g : G) : f g = 1 := by
  have h1 : ⁅f.range, f.range⁆ = f.range := by
    rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, hG]
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  exact congrArg Subtype.val
    (trivial_of_perfect_solvable (perfect_type h1) (⟨f g, g, rfl⟩ : f.range))

/-- Let `X` be a perfect subgroup normalized by `y`, and `T` a subgroup normalized by `X`. If
every `[[x, y], z]` with `x`, `z` in `X` lies in `T`, then every `[x, y]` does. -/
theorem mem_of_perfect {G : Type} [Group G] [Finite G] (X T : Subgroup G) (hX : ⁅X, X⁆ = X)
    (y : G) (hy : ∀ x ∈ X, y * x * y⁻¹ ∈ X) (hT : ∀ x ∈ X, ∀ t ∈ T, x * t * x⁻¹ ∈ T)
    (h : ∀ x ∈ X, ∀ z ∈ X, ⁅⁅x, y⁆, z⁆ ∈ T) : ∀ x ∈ X, ⁅x, y⁆ ∈ T := by
  have hc : ∀ x : X, ⁅(x : G), y⁆ ∈ X := by
    intro x
    have e : ⁅(x : G), y⁆ = x.1 * (y * x.1⁻¹ * y⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [e]
    exact mul_mem x.2 (hy _ (inv_mem x.2))
  have : (T.subgroupOf X).Normal :=
    ⟨fun t ht x => Subgroup.mem_subgroupOf.mpr (hT x.1 x.2 t.1 (Subgroup.mem_subgroupOf.mp ht))⟩
  set q := QuotientGroup.mk' (T.subgroupOf X) with hq
  have hcen : ∀ x : X, q ⟨_, hc x⟩ ∈ Subgroup.center (X ⧸ T.subgroupOf X) := by
    intro x
    refine Subgroup.mem_center_iff.mpr fun w => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf X) w
    have h1 : ⁅q ⟨_, hc x⟩, q z⁆ = 1 := by
      rw [← map_commutatorElement]
      refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ?_)
      exact h x.1 x.2 z.1 z.2
    exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
  let θ : X →* Subgroup.center (X ⧸ T.subgroupOf X) :=
    MonoidHom.mk' (fun x => ⟨q ⟨_, hc x⟩, hcen x⟩) fun a b => by
      refine Subtype.ext ?_
      change q ⟨_, hc (a * b)⟩ = q ⟨_, hc a⟩ * q ⟨_, hc b⟩
      have e : (⟨_, hc (a * b)⟩ : X) =
          a * ⟨_, hc b⟩ * a⁻¹ * ⟨_, hc a⟩ := by
        refine Subtype.ext ?_
        change ⁅a.1 * b.1, y⁆ = a.1 * ⁅b.1, y⁆ * a.1⁻¹ * ⁅a.1, y⁆
        simp only [commutatorElement_def]
        group
      rw [e, map_mul, map_mul, map_mul, map_inv,
        Subgroup.mem_center_iff.mp (hcen b) (q a), mul_inv_cancel_right]
      exact (Subgroup.mem_center_iff.mp (hcen b) _).symm
  have : Group.IsSolvable (Subgroup.center (X ⧸ T.subgroupOf X)) :=
    Group.isSolvable_of_comm fun a b => Subtype.ext
      (Subgroup.mem_center_iff.mp b.2 a.1)
  intro x hx
  have h1 := congrArg Subtype.val (hom_trivial (perfect_type hX) θ ⟨x, hx⟩)
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)

/-- A subgroup normalized by the same element on both sides. -/
theorem conj_mem_commutator {G : Type} [Group G] (J K : Subgroup G) (g : G)
    (hJ : ∀ j ∈ J, g * j * g⁻¹ ∈ J) (hK : ∀ k ∈ K, g * k * g⁻¹ ∈ K) :
    ∀ c ∈ ⁅J, K⁆, g * c * g⁻¹ ∈ ⁅J, K⁆ := by
  intro c hc
  have h1 : (⁅J, K⁆).map (MulAut.conj g).toMonoidHom ≤ ⁅J, K⁆ := by
    rw [Subgroup.map_commutator]
    refine Subgroup.commutator_mono ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩
      exact hJ j hj
    · rintro _ ⟨k, hk, rfl⟩
      exact hK k hk
  exact h1 ⟨c, hc, rfl⟩

/-! ## Perfect linear groups of dimension at most three -/

section Linear

variable {k V H : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Nontrivial V] [Group H] [Finite H]

omit [Finite H] in
/-- An abelian normal subgroup is central. -/
theorem abelian_normal_central (hd : Module.finrank k V ≤ 3) (ρ : Representation k H V)
    (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hH : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) (U : Subgroup H) [U.Normal]
    (hab : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) : U ≤ Subgroup.center H := by
  classical
  -- a smallest non-zero subspace invariant under `U` consists of common eigenvectors
  let good : ℕ → Prop := fun n => ∃ W : Submodule k V,
    W ≠ ⊥ ∧ (∀ u : U, ∀ v ∈ W, ρ u v ∈ W) ∧ Module.finrank k W = n
  have hex : ∃ n, good n :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨W, hW0, hWinv, hWn⟩ := Nat.find_spec hex
  have scalar : ∀ u : U, ∃ c : k, ∀ v ∈ W, ρ u v = c • v := by
    intro u
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ u).restrict (hWinv u))
    obtain ⟨w, hw, hw0⟩ := hc.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hw
    let W' : Submodule k V := W ⊓ LinearMap.ker (ρ u - c • LinearMap.id)
    have hmem : ∀ v, v ∈ W' ↔ v ∈ W ∧ ρ u v = c • v := fun v => by simp [W', sub_eq_zero]
    have hW'0 : W' ≠ ⊥ := by
      intro e
      have h1 : (w : V) ∈ W' := (hmem _).mpr ⟨w.2, congrArg Subtype.val hw⟩
      rw [e, Submodule.mem_bot] at h1
      exact hw0 (Subtype.ext h1)
    have hW'inv : ∀ u' : U, ∀ v ∈ W', ρ u' v ∈ W' := by
      intro u' v hv
      rw [hmem] at hv ⊢
      refine ⟨hWinv u' v hv.1, ?_⟩
      have e : ρ u (ρ u' v) = ρ u' (ρ u v) := by
        change (ρ u * ρ u') v = (ρ u' * ρ u) v
        rw [← map_mul, ← map_mul, hab u.1 u.2 u'.1 u'.2]
      rw [e, hv.2, map_smul]
    have hle : Module.finrank k W ≤ Module.finrank k W' := by
      rw [hWn]
      exact Nat.find_min' hex ⟨W', hW'0, hW'inv, rfl⟩
    have e : W' = W := Submodule.eq_of_le_of_finrank_le inf_le_left hle
    exact ⟨c, fun v hv => ((hmem v).mp (e.symm ▸ hv)).2⟩
  choose χ hχ using scalar
  -- the common eigenspaces
  let E : (U → k) → Submodule k V := fun ψ =>
    ⨅ u : U, LinearMap.ker (ρ u - ψ u • LinearMap.id)
  have hE : ∀ ψ v, v ∈ E ψ ↔ ∀ u : U, ρ u v = ψ u • v := fun ψ v => by
    simp [E, Submodule.mem_iInf, sub_eq_zero]
  let X := {ψ : U → k // E ψ ≠ ⊥}
  have vec : ∀ ψ : X, ∃ v ∈ E ψ.1, v ≠ 0 := fun ψ => (Submodule.ne_bot_iff _).mp ψ.2
  choose v hvE hv0 using vec
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s
    induction s using Finset.induction_on with
    | empty => intro c _ ψ hψ; exact absurd hψ (Finset.notMem_empty ψ)
    | insert a s ha ih =>
      intro c hsum
      rw [Finset.sum_insert ha] at hsum
      have rest : ∀ x ∈ s, c x = 0 := by
        intro x hx
        have hxa : x ≠ a := fun e => ha (e ▸ hx)
        obtain ⟨u, hu⟩ : ∃ u, x.1 u ≠ a.1 u := by
          by_contra h
          exact hxa (Subtype.ext (funext fun u => not_not.mp fun e => h ⟨u, e⟩))
        have act : ∀ y : X, (ρ u - a.1 u • LinearMap.id : Module.End k V) (v y) =
            (y.1 u - a.1 u) • v y := by
          intro y
          rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            (hE _ _).mp (hvE y) u, sub_smul]
        have h1 := congrArg (ρ u - a.1 u • LinearMap.id : Module.End k V) hsum
        rw [map_add, map_smul, act a, sub_self, zero_smul, smul_zero, zero_add, map_sum,
          map_zero] at h1
        have h2 : ∑ y ∈ s, (c y * (y.1 u - a.1 u)) • v y = 0 := by
          refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h1
          rw [map_smul, act y, smul_smul]
        exact (mul_eq_zero.mp (ih _ h2 x hx)).resolve_right (sub_ne_zero.mpr hu)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Finset.sum_eq_zero fun y hy => by rw [rest y hy, zero_smul], add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hv0 x)
      · exact rest x hx
  have : _root_.Finite X := hli.finite
  have hX : Nat.card X ≤ 3 := by
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card]
    exact hli.fintype_card_le_finrank.trans hd
  -- the group permutes the common eigenspaces, hence fixes each of them
  have conj : ∀ (h : H) (u : U), h⁻¹ * u.1 * h ∈ U := fun h u =>
    (inferInstance : U.Normal).conj_mem' u.1 u.2 h
  have move : ∀ (h : H) (ψ : U → k) (w : V), w ∈ E ψ →
      ρ h w ∈ E (fun u => ψ ⟨_, conj h u⟩) := by
    intro h ψ w hw
    refine (hE _ _).mpr fun u => ?_
    have e : ρ u (ρ h w) = ρ h (ρ (h⁻¹ * u.1 * h) w) := by
      change (ρ u * ρ h) w = (ρ h * ρ (h⁻¹ * u.1 * h)) w
      rw [← map_mul, ← map_mul]
      congr 2
      group
    rw [e, (hE _ _).mp hw ⟨_, conj h u⟩, map_smul]
  have inj : ∀ (h : H) (w : V), ρ h w = 0 → w = 0 := by
    intro h w hw
    have h1 : ρ h⁻¹ (ρ h w) = w := by
      change (ρ h⁻¹ * ρ h) w = w
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hw, map_zero] at h1
    exact h1.symm
  let act : MulAction H X :=
    { smul := fun h ψ => ⟨fun u => ψ.1 ⟨_, conj h u⟩, (Submodule.ne_bot_iff _).mpr
        ⟨ρ h (v ψ), move h ψ.1 _ (hvE ψ), fun e => hv0 ψ (inj h _ e)⟩⟩
      one_smul := fun ψ => Subtype.ext (funext fun u =>
        congrArg ψ.1 (Subtype.ext (by simp)))
      mul_smul := fun a b ψ => Subtype.ext (funext fun u =>
        congrArg ψ.1 (Subtype.ext (by
          change (a * b)⁻¹ * u.1 * (a * b) = b⁻¹ * (a⁻¹ * u.1 * a) * b
          group))) }
  have hχE : W ≤ E χ := fun w hw => (hE _ _).mpr fun u => hχ u w hw
  let ψ0 : X := ⟨χ, fun e => hW0 (eq_bot_iff.mpr (e ▸ hχE))⟩
  have hfix : ∀ h : H, h • ψ0 = ψ0 := fun h =>
    DFunLike.congr_fun (perm_four (by omega) hH (MulAction.toPermHom H X) h) ψ0
  have hinv : ∀ h, ∀ w ∈ E χ, ρ h w ∈ E χ := by
    intro h w hw
    have e : (fun u => χ ⟨_, conj h u⟩) = χ := congrArg Subtype.val (hfix h)
    have h1 := move h χ w hw
    rwa [e] at h1
  have htop : E χ = ⊤ := (hirr _ hinv).resolve_left ψ0.2
  intro u hu
  refine Subgroup.mem_center_iff.mpr fun h => hρ (LinearMap.ext fun w => ?_)
  have all : ∀ w : V, ρ u w = χ ⟨u, hu⟩ • w := fun w =>
    (hE _ _).mp (htop ▸ Submodule.mem_top) ⟨u, hu⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, all, all, map_smul]

/-- A group of order at most four, or of odd order at most nine, has a solvable automorphism
group; this is used for the central quotient of a group of class two. -/
theorem isSolvable_mulAut_of_exponent {W : Type} [Group W] [Finite W] {d : ℕ}
    (hd : d = 2 ∨ d = 3) (hexp : ∀ w : W, w ^ d = 1) (hcard : Nat.card W ≤ d * d) :
    Group.IsSolvable (MulAut W) := by
  rcases hd with rfl | rfl
  · refine isSolvable_mulAut_of_selfCentralizing W ⊤ le_top ?_
    have gen : ∀ C : {C : Subgroup W // C ≤ ⊤ ∧ C ≠ ⊥ ∧ IsCyclic C},
        ∃ g : W, Subgroup.zpowers g = C.1 := by
      intro C
      have := C.2.2.2
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C.1)
      refine ⟨g.1, le_antisymm (Subgroup.zpowers_le.mpr g.2) fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    choose g hg using gen
    have hinj : Function.Injective g := fun C D e => Subtype.ext (by rw [← hg C, ← hg D, e])
    exact (Nat.card_le_card_of_injective g hinj).trans hcard
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hp : IsPGroup 3 W := fun w => ⟨1, by rw [pow_one]; exact hexp w⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
    refine isSolvable_mulAut_of_smallCore W ⊤ le_top ?_ ?_
    · rw [Subgroup.card_top, hn]
      exact Odd.pow (by decide)
    · rw [Subgroup.card_top]
      exact hcard

/-- In an irreducible representation of dimension at most three of a perfect group, a solvable
normal subgroup is central. -/
theorem solvable_normal_central (hd : Module.finrank k V ≤ 3) (ρ : Representation k H V)
    (hρ : Function.Injective ρ)
    (hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hH : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) (R : Subgroup H) [R.Normal]
    [Group.IsSolvable R] : R ≤ Subgroup.center H := by
  by_contra hR
  obtain ⟨U, ⟨hUn, hUR, hUc⟩, hmin⟩ := Set.exists_min_image
    {U : Subgroup H | U.Normal ∧ U ≤ R ∧ ¬ U ≤ Subgroup.center H} (fun U => Nat.card U)
    (Set.toFinite _) ⟨R, inferInstance, le_rfl, hR⟩
  have small : ∀ Z : Subgroup H, Z.Normal → Z ≤ U → Z ≠ U → Z ≤ Subgroup.center H := by
    intro Z hZ hle hne
    by_contra h
    exact hne (Subgroup.eq_of_le_of_card_ge hle (hmin Z ⟨hZ, hle.trans hUR, h⟩))
  have hUne : U ≠ ⊥ := fun e => hUc (e ▸ bot_le)
  have : Group.IsSolvable U :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hUR)
      (Subgroup.inclusion_injective hUR)
  have hne : ⁅U, U⁆ ≠ U := fun e => hUne ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
    congrArg Subtype.val (trivial_of_perfect_solvable (perfect_type e) (⟨x, hx⟩ : U)))
  have hleU : ⁅U, U⁆ ≤ U := Subgroup.commutator_le.mpr fun a ha b hb =>
    U.mul_mem (U.mul_mem (U.mul_mem ha hb) (U.inv_mem ha)) (U.inv_mem hb)
  have hcomm : ⁅U, U⁆ ≤ Subgroup.center H := small _ inferInstance hleU hne
  by_cases hab : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a
  · exact hUc (abelian_normal_central hd ρ hρ hirr hH U hab)
  apply hUc
  -- the centre of `U` is central in the whole group
  set Z : Subgroup U := Subgroup.center U with hZ
  have hZn : (Z.map U.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hx
    have h1 : MulAut.conjNormal g z ∈ Z :=
      (Subgroup.characteristic_iff_map_eq.mp inferInstance (MulAut.conjNormal g : MulAut U)).le
        ⟨z, hz, rfl⟩
    exact ⟨_, h1, MulAut.conjNormal_apply g z⟩
  have hZH : Z.map U.subtype ≤ Subgroup.center H := by
    refine small _ hZn (Subgroup.map_subtype_le Z) fun e => hab fun a ha b hb => ?_
    have h1 : a ∈ Z.map U.subtype := e.symm ▸ ha
    obtain ⟨z, hz, rfl⟩ := h1
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨b, hb⟩)).symm
  have hcU : ∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ ∈ Subgroup.center H := fun x hx y hy =>
    hcomm (Subgroup.commutator_mem_commutator hx hy)
  -- the commutators are roots of unity of order dividing the dimension
  have root : ∀ x ∈ U, ∀ y ∈ U, ∃ c : k, ρ ⁅x, y⁆ = c • (1 : Module.End k V) ∧
      c ^ Module.finrank k V = 1 := by
    intro x hx y hy
    obtain ⟨c, hc⟩ := LinearFCAux.central_scalar ρ hirr _ (hcU x hx y hy)
    refine ⟨c, hc, ?_⟩
    let δ : H →* kˣ := (LinearMap.det.comp ρ).toHomUnits
    have h1 : δ ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    have h2 : LinearMap.det (ρ ⁅x, y⁆) = 1 := congrArg Units.val h1
    rwa [hc, LinearMap.det_smul, map_one, mul_one] at h2
  have faithful : ∀ z : H, ρ z = (1 : k) • (1 : Module.End k V) → z = 1 := fun z hz =>
    hρ (by rw [hz, one_smul, map_one])
  obtain ⟨x0, hx0, y0, hy0, h0⟩ : ∃ x ∈ U, ∃ y ∈ U, ⁅x, y⁆ ≠ 1 := by
    by_contra h
    exact hab fun a ha b hb => commutatorElement_eq_one_iff_mul_comm.mp
      (not_not.mp fun e => h ⟨a, ha, b, hb, e⟩)
  have hdim : (Module.finrank k V = 2 ∨ Module.finrank k V = 3) ∧
      (Module.finrank k V : k) ≠ 0 := by
    obtain ⟨c, hc, hcd⟩ := root x0 hx0 y0 hy0
    have hc1 : c ≠ 1 := fun e => h0 (faithful _ (e ▸ hc))
    have hpos : 0 < Module.finrank k V := Module.finrank_pos
    have h23 : Module.finrank k V = 2 ∨ Module.finrank k V = 3 := by
      have h1 : Module.finrank k V ≠ 1 := fun e => hc1 (by rwa [e, pow_one] at hcd)
      omega
    refine ⟨h23, fun hz => hc1 ?_⟩
    have hprime : (Module.finrank k V).Prime := by
      rcases h23 with e | e <;> rw [e]
      · exact Nat.prime_two
      · exact Nat.prime_three
    have : Fact (Module.finrank k V).Prime := ⟨hprime⟩
    have : CharP k (Module.finrank k V) := (CharP.charP_iff_prime_eq_zero hprime).mpr hz
    have h1 : (c - 1) ^ Module.finrank k V = 0 := by
      rw [sub_pow_char, hcd, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  -- the central quotient of `U`
  have hZmem : ∀ u : U, (∀ y ∈ U, ⁅u.1, y⁆ = 1) → u ∈ Z := fun u hu =>
    Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mp (hu y.1 y.2)).symm
  have hpow : ∀ x ∈ U, ∀ y ∈ U, ∀ n : ℕ, ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
    intro x hx y hy n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ⁅x ^ (n + 1), y⁆ = x * ⁅x ^ n, y⁆ * x⁻¹ * ⁅x, y⁆ := by
        rw [pow_succ']
        simp only [commutatorElement_def]
        group
      have hc : Commute x (⁅x, y⁆ ^ n) :=
        Commute.pow_right (Subgroup.mem_center_iff.mp (hcU x hx y hy) x) n
      rw [e, ih, hc.eq, mul_inv_cancel_right, pow_succ]
  have hexp : ∀ w : U ⧸ Z, w ^ Module.finrank k V = 1 := by
    intro w
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z w
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr (hZmem _ fun y hy => ?_)
    obtain ⟨c, hc, hcd⟩ := root u.1 u.2 y hy
    refine hρ ?_
    rw [SubmonoidClass.coe_pow, hpow u.1 u.2 y hy, map_pow, hc, smul_pow, one_pow, hcd,
      one_smul, map_one]
  have htrace : ∀ g ∈ U, (∃ y ∈ U, ⁅y, g⁆ ≠ 1) → LinearMap.trace k V (ρ g) = 0 := by
    rintro g hg ⟨y, hy, hyg⟩
    obtain ⟨c, hc, -⟩ := root y hy g hg
    have hc1 : c ≠ 1 := fun e => hyg (faithful _ (e ▸ hc))
    have e1 : y * g * y⁻¹ = ⁅y, g⁆ * g := by
      rw [commutatorElement_def]
      group
    have h1 : LinearMap.trace k V (ρ (y * g * y⁻¹)) = LinearMap.trace k V (ρ g) := by
      rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
      congr 2
      group
    rw [e1, map_mul, hc, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h1
    have h2 : (c - 1) * LinearMap.trace k V (ρ g) = 0 := by
      rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc1)
  have hcard : Nat.card (U ⧸ Z) ≤ Module.finrank k V * Module.finrank k V := by
    have := Fintype.ofFinite (U ⧸ Z)
    let s : U ⧸ Z → U := Quotient.out
    have hs : ∀ w, QuotientGroup.mk' Z (s w) = w := fun w => QuotientGroup.out_eq' w
    have hli : LinearIndependent k fun w : U ⧸ Z => ρ (s w).1 := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum w0
      have h1 := congrArg (fun a : Module.End k V =>
        LinearMap.trace k V (ρ (s w0).1⁻¹ * a)) hsum
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, mul_zero, map_zero,
        smul_eq_mul, ← map_mul] at h1
      rw [Finset.sum_eq_single w0] at h1
      · rw [inv_mul_cancel, map_one, LinearMap.trace_one] at h1
        exact (mul_eq_zero.mp h1).resolve_right hdim.2
      · intro w _ hw
        refine mul_eq_zero_of_right _ (htrace _ (mul_mem (inv_mem (s w0).2) (s w).2) ?_)
        by_contra h
        have h2 : (s w0)⁻¹ * s w ∈ Z := by
          refine hZmem _ fun y hy => ?_
          have h3 : ⁅y, (s w0).1⁻¹ * (s w).1⁆ = 1 :=
            not_not.mp fun e => h ⟨y, hy, e⟩
          change ⁅(s w0).1⁻¹ * (s w).1, y⁆ = 1
          rw [← commutatorElement_inv, h3, inv_one]
        refine hw ?_
        rw [← hs w, ← hs w0]
        exact (QuotientGroup.eq.mpr h2).symm
      · exact fun h => absurd (Finset.mem_univ w0) h
    rw [Nat.card_eq_fintype_card, ← Module.finrank_linearMap k k V V]
    exact hli.fintype_card_le_finrank
  have hsol : Group.IsSolvable (MulAut (U ⧸ Z)) :=
    isSolvable_mulAut_of_exponent hdim.1 hexp hcard
  have hmap : ∀ g : H, Z.map (MulAut.conjNormal g : MulAut U).toMonoidHom = Z := fun g =>
    Subgroup.characteristic_iff_map_eq.mp inferInstance _
  let act : H →* MulAut (U ⧸ Z) :=
    MonoidHom.mk' (fun g => QuotientGroup.congr Z Z (MulAut.conjNormal g) (hmap g))
      fun a b => MulEquiv.ext fun w => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z w
        change QuotientGroup.mk' Z (MulAut.conjNormal (a * b) u) =
          QuotientGroup.mk' Z (MulAut.conjNormal a (MulAut.conjNormal b u))
        rw [map_mul]
        rfl
  have hHU : ∀ g : H, ∀ u ∈ U, ⁅g, u⁆ ∈ Subgroup.center H := by
    intro g u hu
    have h1 : QuotientGroup.mk' Z (MulAut.conjNormal g (⟨u, hu⟩ : U)) =
        QuotientGroup.mk' Z ⟨u, hu⟩ :=
      DFunLike.congr_fun (hom_trivial hH act g) (QuotientGroup.mk' Z ⟨u, hu⟩)
    have h2 : MulAut.conjNormal g (⟨u, hu⟩ : U) * (⟨u, hu⟩ : U)⁻¹ ∈ Z := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' Z (_ * _) = 1
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    refine hZH ⟨_, h2, ?_⟩
    change (MulAut.conjNormal g (⟨u, hu⟩ : U)).1 * u⁻¹ = ⁅g, u⁆
    rw [MulAut.conjNormal_apply, commutatorElement_def]
  intro u hu
  let θ : H →* Subgroup.center H :=
    MonoidHom.mk' (fun g => ⟨⁅g, u⁆, hHU g u hu⟩) fun a b => by
      refine Subtype.ext ?_
      change ⁅a * b, u⁆ = ⁅a, u⁆ * ⁅b, u⁆
      have e : ⁅a * b, u⁆ = a * ⁅b, u⁆ * a⁻¹ * ⁅a, u⁆ := by
        simp only [commutatorElement_def]
        group
      rw [e, Subgroup.mem_center_iff.mp (hHU b u hu) a, mul_inv_cancel_right]
      exact (Subgroup.mem_center_iff.mp (hHU b u hu) _).symm
  have : Group.IsSolvable (Subgroup.center H) :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  exact commutatorElement_eq_one_iff_mul_comm.mp
    (congrArg Subtype.val (hom_trivial hH θ g))

end Linear

/-- If the statement below holds for the faithful representations on `V`, then in any
representation on `V` a power `g ^ p ^ a` of `g` in `[H, R]` acts trivially. -/
theorem pow_mem_ker_of_faithful (p : ℕ) {k V H : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group H] [Finite H] (σ : Representation k H V)
    (hH : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) (R : Subgroup H) [R.Normal]
    [Group.IsSolvable R]
    (ih : ∀ (G : Type) [Group G] [Finite G] (τ : Representation k G V), Function.Injective τ →
      ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ → ∀ (T : Subgroup G) [T.Normal]
      [Group.IsSolvable T], IsPGroup p (⁅(⊤ : Subgroup G), T⁆ : Subgroup G))
    (g : H) (hg : g ∈ (⁅(⊤ : Subgroup H), R⁆ : Subgroup H)) :
    ∃ a : ℕ, σ (g ^ p ^ a) = 1 := by
  set K : Subgroup H := MonoidHom.ker σ with hK
  have : K.Normal := by
    rw [hK]
    infer_instance
  set q := QuotientGroup.mk' K with hq
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let τ : Representation k (H ⧸ K) V := QuotientGroup.lift K σ (by rw [hK])
  have hτ : Function.Injective τ := by
    refine (MonoidHom.ker_eq_bot_iff τ).mp ((Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_)
    obtain ⟨y, rfl⟩ := hqs x
    exact (QuotientGroup.eq_one_iff y).mpr (MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx :))
  have hQ : ⁅(⊤ : Subgroup (H ⧸ K)), (⊤ : Subgroup (H ⧸ K))⁆ = ⊤ := by
    rw [← Subgroup.map_top_of_surjective q hqs, ← Subgroup.map_commutator, hH]
  have : (R.map q).Normal := Subgroup.Normal.map inferInstance q hqs
  have : Group.IsSolvable (R.map q) :=
    Group.isSolvable_of_surjective (f := q.subgroupMap R) (q.subgroupMap_surjective R)
  have h1 := ih (H ⧸ K) τ hτ hQ (R.map q)
  have h2 : q g ∈ (⁅(⊤ : Subgroup (H ⧸ K)), R.map q⁆ : Subgroup (H ⧸ K)) := by
    rw [← Subgroup.map_top_of_surjective q hqs, ← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem q hg
  obtain ⟨a, ha⟩ := h1 ⟨_, h2⟩
  have h3 : q (g ^ p ^ a) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val ha
  exact ⟨a, MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff _).mp h3)⟩

/-- In a faithful representation of dimension at most three of a perfect group `H`, in
characteristic `p`, the commutator of `H` with a solvable normal subgroup is a `p`-group. -/
theorem radical_isPGroup (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (n : ℕ) : n ≤ 3 → ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    Module.finrank k V = n → ∀ (H : Type) [Group H] [Finite H] (ρ : Representation k H V),
    Function.Injective ρ → ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤ →
    ∀ (R : Subgroup H) [R.Normal] [Group.IsSolvable R],
    IsPGroup p (⁅(⊤ : Subgroup H), R⁆ : Subgroup H) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn V _ _ _ hV H _ _ ρ hρ hH R _ _
    by_cases hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
    · have hbot : (⁅(⊤ : Subgroup H), R⁆ : Subgroup H) = ⊥ := by
        refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a _ b hb => ?_)
        rcases subsingleton_or_nontrivial V with h | h
        · exact Subgroup.mem_bot.mpr (hρ (LinearMap.ext fun v => Subsingleton.elim _ _))
        have h1 := solvable_normal_central (hV.le.trans hn) ρ hρ hirr hH R hb
        exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp h1 a))
      rw [hbot]
      exact IsPGroup.of_bot
    push Not at hirr
    obtain ⟨W, hW, hW0, hW1⟩ := hirr
    let ρ1 : H →* Module.End k W :=
      { toFun := fun g => (ρ g).restrict (hW g)
        map_one' := LinearMap.ext fun w => Subtype.ext (by
          change ρ 1 w.1 = w.1
          rw [map_one]
          rfl)
        map_mul' := fun a b => LinearMap.ext fun w => Subtype.ext (by
          change ρ (a * b) w.1 = ρ a (ρ b w.1)
          rw [map_mul]
          rfl) }
    let ρ2 : H →* Module.End k (V ⧸ W) :=
      { toFun := fun g => W.mapQ W (ρ g) (hW g)
        map_one' := by
          refine LinearMap.ext fun x => ?_
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
          change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v
          rw [map_one]
          rfl
        map_mul' := fun a b => by
          refine LinearMap.ext fun x => ?_
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
          change Submodule.Quotient.mk (ρ (a * b) v) =
            Submodule.Quotient.mk (ρ a (ρ b v))
          rw [map_mul]
          rfl }
    have step : ∀ (V' : Type) [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
        (σ : Representation k H V'), Module.finrank k V' < n →
        ∀ g ∈ (⁅(⊤ : Subgroup H), R⁆ : Subgroup H), ∃ a : ℕ, σ (g ^ p ^ a) = 1 := by
      intro V' _ _ _ σ hlt g hg
      exact pow_mem_ker_of_faithful p σ hH R (fun G _ _ τ hτ hG T _ _ =>
        ih (Module.finrank k V') hlt (by omega) V' rfl G τ hτ hG T) g hg
    have hlt1 : Module.finrank k W < n := hV ▸ Submodule.finrank_lt hW1
    have hlt2 : Module.finrank k (V ⧸ W) < n := by
      have h1 := Submodule.finrank_quotient_add_finrank W
      have h2 : 0 < Module.finrank k W :=
        Nat.pos_of_ne_zero fun e => hW0 (Submodule.finrank_eq_zero.mp e)
      omega
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := step W ρ1 hlt1 g hg
    obtain ⟨b, hb⟩ := step (V ⧸ W) ρ2 hlt2 g hg
    set x : H := g ^ p ^ (a + b) with hx
    have hx1 : ρ1 x = 1 := by
      rw [hx, pow_add, pow_mul, map_pow, ha, one_pow]
    have hx2 : ρ2 x = 1 := by
      rw [hx, add_comm, pow_add, pow_mul, map_pow, hb, one_pow]
    set N : Module.End k V := ρ x - 1 with hN
    have h1 : ∀ w ∈ W, N w = 0 := by
      intro w hw
      have h := congrArg Subtype.val (DFunLike.congr_fun hx1 (⟨w, hw⟩ : W))
      change ρ x w = w at h
      rw [hN, LinearMap.sub_apply, h, Module.End.one_apply, sub_self]
    have h2 : ∀ v, N v ∈ W := by
      intro v
      have h : Submodule.Quotient.mk (p := W) (ρ x v) = Submodule.Quotient.mk v :=
        DFunLike.congr_fun hx2 (Submodule.Quotient.mk (p := W) v)
      exact (Submodule.Quotient.eq W).mp h
    have hNN : N * N = 0 := LinearMap.ext fun v => h1 _ (h2 v)
    have hpowN : ∀ m : ℕ, ρ x ^ m = 1 + m • N := by
      intro m
      have e : ρ x = 1 + N := by rw [hN]; abel
      induction m with
      | zero => simp
      | succ m ih' =>
        rw [pow_succ, ih', e, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hNN,
          smul_zero, add_zero, succ_nsmul]
        abel
    have hpN : p • N = 0 := by
      rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
    have hxp : x ^ p = 1 := hρ (by rw [map_pow, hpowN, hpN, add_zero, map_one])
    refine ⟨a + b + 1, Subtype.ext ?_⟩
    change g ^ p ^ (a + b + 1) = 1
    rw [pow_succ, pow_mul, ← hx, hxp]

/-- The same for the perfect subgroups of a quotient of a group of semilinear permutations of
dimension at most three. -/
theorem radical_of_semilinear (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 3) {F : Type} [Field F]
    [Finite F] [CharP F p] {S : Type} [Group S] [Finite S]
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (B R : Subgroup S) (hB : ⁅B, B⁆ = B) (hRB : R ≤ B)
    (hRn : ∀ b ∈ B, ∀ x ∈ R, b * x * b⁻¹ ∈ R) [Group.IsSolvable R] :
    IsPGroup p (⁅B, R⁆ : Subgroup S) := by
  have : _root_.Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  let π : B.comap f →* B := (f.comp (B.comap f).subtype).codRestrict B fun x => x.2
  have hπ : Function.Surjective π := fun b => by
    obtain ⟨a, ha⟩ := hf b.1
    exact ⟨⟨a, show f a ∈ B from ha ▸ b.2⟩, Subtype.ext ha⟩
  obtain ⟨M, hM, hsur, hker⟩ := ImmunityAux.exists_perfect_cover π hπ (perfect_type hB)
  set g : M →* B := π.comp M.subtype with hg
  set R' : Subgroup B := R.subgroupOf B with hR'
  have hR'n : R'.Normal := ⟨fun x hx b => Subgroup.mem_subgroupOf.mpr
    (hRn b.1 b.2 x.1 (Subgroup.mem_subgroupOf.mp hx))⟩
  have : Group.IsSolvable R' :=
    Group.isSolvable_of_isSolvable_injective
      (f := (B.subtype.comp R'.subtype).codRestrict R fun x => x.2) fun x y e =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  set T : Subgroup M := R'.comap g with hT
  have hTn : T.Normal := hR'n.comap g
  have : Group.IsSolvable T := by
    let g' : T →* R' := (g.comp T.subtype).codRestrict R' fun x => x.2
    have hle : g.ker ≤ T := fun x hx => by
      rw [hT, Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
      exact one_mem _
    exact Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle) g' fun x hx =>
      ⟨⟨x.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))⟩,
        Subtype.ext rfl⟩
  let φ : M →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp
      (A.subtype.comp ((B.comap f).subtype.comp M.subtype))
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp
      (A.subtype_injective.comp ((B.comap f).subtype_injective.comp M.subtype_injective))
  have hsl : ∀ a, φ a ∈ semilinearGroup F (Fin d → F) := fun a => a.1.1.1.2
  have htop : ⁅(⊤ : Subgroup (⊤ : Subgroup M)), (⊤ : Subgroup (⊤ : Subgroup M))⁆ = ⊤ :=
    perfect_type hM
  obtain ⟨ρ, -, hρ, -⟩ := ResidualAux.semilinear_data d φ hφ hsl (⊤ : Subgroup M) htop
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let ε : M →* (⊤ : Subgroup M) := Subgroup.topEquiv.symm.toMonoidHom
  have hε : Function.Injective ε := Subgroup.topEquiv.symm.injective
  have h1 := radical_isPGroup p (k := AlgebraicClosure F) d hd (Fin d → AlgebraicClosure F)
    (Module.finrank_fin_fun _) M (ρ.comp ε) (fun a b e => hε (hρ e)) hM T
  have h2 := h1.map (B.subtype.comp g)
  have e1 : (⊤ : Subgroup M).map (B.subtype.comp g) = B := by
    rw [← Subgroup.map_map, Subgroup.map_top_of_surjective g hsur, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have e2 : T.map (B.subtype.comp g) = R := by
    rw [← Subgroup.map_map, hT, Subgroup.map_comap_eq_self_of_surjective hsur, hR',
      Subgroup.map_subgroupOf_eq_of_le hRB]
  rwa [Subgroup.map_commutator, e1, e2] at h2

/-! ## The wreath product -/

section Wreaths

variable {Y : Type} [Group Y] {Ω : Type} {P : Subgroup (Equiv.Perm Ω)} {H : Type} [Group H]

/-- The permutation of `Ω` induced by an element. -/
def top (φ : H →* Wreath Y P) : H →* Equiv.Perm Ω :=
  P.subtype.comp (SemidirectProduct.rightHom.comp φ)

/-- The elements which fix a point. -/
def Fix (φ : H →* Wreath Y P) (ω : Ω) : Subgroup H :=
  (MulAction.stabilizer (Equiv.Perm Ω) ω).comap (top φ)

/-- The coordinate at a fixed point. -/
def coord (φ : H →* Wreath Y P) (ω : Ω) : Fix φ ω →* Y :=
  MonoidHom.mk' (fun h => (φ h.1).left ω) fun a b => by
    have ha : (top φ a.1)⁻¹ ω = ω := by
      have h1 : top φ a.1 ω = ω := a.2
      exact Equiv.Perm.inv_eq_iff_eq.mpr h1.symm
    change (φ (a.1 * b.1)).left ω = (φ a.1).left ω * (φ b.1).left ω
    rw [map_mul, SemidirectProduct.mul_left]
    exact congrArg (fun z => (φ a.1).left ω * (φ b.1).left z) ha

/-- The image of a subgroup in a coordinate. -/
def at_ (φ : H →* Wreath Y P) (ω : Ω) (J : Subgroup H) : Subgroup Y :=
  (J.subgroupOf (Fix φ ω)).map (coord φ ω)

variable {φ : H →* Wreath Y P} {ω : Ω} {J K : Subgroup H}

theorem mem_at (hJ : J ≤ Fix φ ω) {x : H} (hx : x ∈ J) :
    coord φ ω ⟨x, hJ hx⟩ ∈ at_ φ ω J :=
  Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hx)

theorem of_mem_at {y : Y} (hy : y ∈ at_ φ ω J) :
    ∃ x : Fix φ ω, x.1 ∈ J ∧ coord φ ω x = y := by
  obtain ⟨x, hx, e⟩ := hy
  exact ⟨x, Subgroup.mem_subgroupOf.mp hx, e⟩

theorem at_commutator (hJ : J ≤ Fix φ ω) (hK : K ≤ Fix φ ω) :
    at_ φ ω ⁅J, K⁆ = ⁅at_ φ ω J, at_ φ ω K⁆ := by
  have e : (⁅J, K⁆ : Subgroup H).subgroupOf (Fix φ ω) =
      ⁅J.subgroupOf (Fix φ ω), K.subgroupOf (Fix φ ω)⁆ := by
    refine Subgroup.map_injective (Fix φ ω).subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hJ,
      Subgroup.map_subgroupOf_eq_of_le hK]
    refine Subgroup.map_subgroupOf_eq_of_le (Subgroup.commutator_le.mpr fun a ha b hb => ?_)
    exact mul_mem (mul_mem (mul_mem (hJ ha) (hK hb)) (inv_mem (hJ ha))) (inv_mem (hK hb))
  unfold at_
  rw [e, Subgroup.map_commutator]

theorem at_perfect (hJ : J ≤ Fix φ ω) (h : ⁅J, J⁆ = J) :
    ⁅at_ φ ω J, at_ φ ω J⁆ = at_ φ ω J := by
  rw [← at_commutator hJ hJ, h]

theorem at_solvable (h : Group.IsSolvable J) : Group.IsSolvable (at_ φ ω J) := by
  have : Group.IsSolvable (J.subgroupOf (Fix φ ω)) :=
    Group.isSolvable_of_isSolvable_injective
      (f := ((Fix φ ω).subtype.comp (J.subgroupOf (Fix φ ω)).subtype).codRestrict J
        fun x => x.2) fun x y e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  exact Group.isSolvable_of_surjective
    (f := (coord φ ω).subgroupMap (J.subgroupOf (Fix φ ω)))
    ((coord φ ω).subgroupMap_surjective _)

theorem at_normalized (hK : K ≤ Fix φ ω) (h : ∀ x ∈ J, ∀ y ∈ K, x * y * x⁻¹ ∈ K) :
    ∀ a ∈ at_ φ ω J, ∀ b ∈ at_ φ ω K, a * b * a⁻¹ ∈ at_ φ ω K := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := of_mem_at ha
  obtain ⟨y, hy, rfl⟩ := of_mem_at hb
  rw [← map_inv, ← map_mul, ← map_mul]
  exact mem_at hK (h x.1 hx y.1 hy)

/-- The coordinate of a conjugate of an element which acts trivially on `Ω`. -/
theorem left_conj (a b : Wreath Y P) (hb : b.right = 1) (ω : Ω) :
    (a * b * a⁻¹).left ω =
      a.left ω * b.left ((a.right : Equiv.Perm Ω)⁻¹ ω) * (a.left ω)⁻¹ := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, hb, mul_one]
  simp [permAut]
  exact congrArg a.left ((a.right : Equiv.Perm Ω).apply_symm_apply ω)

variable [Finite Y] [Finite Ω] [Finite H]

/-- A subgroup acting trivially on `Ω` whose coordinates are all `p`-groups is a `p`-group. -/
theorem isPGroup_of_coord (p : ℕ) (hφ : Function.Injective φ) (Q : Subgroup H)
    (hQ : Q ≤ (top φ).ker) (hc : ∀ ω, IsPGroup p (at_ φ ω Q)) : IsPGroup p Q := by
  rintro ⟨g, hg⟩
  have hfix : ∀ ω, Q ≤ Fix φ ω := fun ω x hx => by
    change top φ x ω = ω
    rw [MonoidHom.mem_ker.mp (hQ hx)]
    rfl
  have one : ∀ ω, ∃ n : ℕ, coord φ ω ⟨g, hfix ω hg⟩ ^ p ^ n = 1 := fun ω => by
    obtain ⟨n, hn⟩ := hc ω ⟨_, mem_at (hfix ω) hg⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  choose n hn using one
  have := Fintype.ofFinite Ω
  refine ⟨Finset.univ.sup n, Subtype.ext (hφ ?_)⟩
  change φ (g ^ p ^ Finset.univ.sup n) = φ 1
  rw [map_one]
  refine SemidirectProduct.ext (funext fun ω => ?_) ?_
  · have h1 : coord φ ω ⟨g, hfix ω hg⟩ ^ p ^ Finset.univ.sup n = 1 := by
      obtain ⟨c, hc'⟩ := pow_dvd_pow p (Finset.le_sup (f := n) (Finset.mem_univ ω))
      rw [hc', pow_mul, hn ω, one_pow]
    rw [← map_pow] at h1
    exact h1
  · have h1 : (φ g).right = 1 := Subtype.ext (MonoidHom.mem_ker.mp (hQ hg))
    change SemidirectProduct.rightHom (φ (g ^ p ^ Finset.univ.sup n)) = 1
    rw [map_pow, map_pow]
    change (φ g).right ^ p ^ Finset.univ.sup n = 1
    rw [h1, one_pow]

/-- What is asked of the group of the coordinates: a perfect subgroup commutes with its solvable
normal subgroups modulo a `p`-group. -/
def RadicalCommutes (p : ℕ) (Y : Type) [Group Y] : Prop :=
  ∀ A R : Subgroup Y, ⁅A, A⁆ = A → R ≤ A → (∀ a ∈ A, ∀ x ∈ R, a * x * a⁻¹ ∈ R) →
    Group.IsSolvable R → IsPGroup p (⁅A, R⁆ : Subgroup Y)

/-- The coordinate of `[J, K]` at a point fixed by `J` is a `p`-group. -/
theorem coord_pair (p : ℕ) (hY : RadicalCommutes p Y) (h : Pair J K) (hJ : J ≤ Fix φ ω) :
    IsPGroup p (at_ φ ω ⁅J, K⁆) := by
  have hCJ : (⁅J, K⁆ : Subgroup H) ≤ J := Subgroup.commutator_le.mpr fun a ha b hb => by
    have e : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [e]
    exact mul_mem ha (h.normJ b hb _ (inv_mem ha))
  have hC : (⁅J, K⁆ : Subgroup H) ≤ Fix φ ω := hCJ.trans hJ
  have hn : ∀ x ∈ J, ∀ c ∈ (⁅J, K⁆ : Subgroup H), x * c * x⁻¹ ∈ (⁅J, K⁆ : Subgroup H) :=
    fun x hx => conj_mem_commutator J K x
      (fun j hj => mul_mem (mul_mem hx hj) (inv_mem hx)) (h.normK x hx)
  set A := at_ φ ω J with hA
  set R := at_ φ ω ⁅J, K⁆ with hR
  have hRA : R ≤ A := Subgroup.map_mono (Subgroup.comap_mono hCJ)
  have hAR : ∀ a ∈ A, ∀ x ∈ R, a * x * a⁻¹ ∈ R := at_normalized hC hn
  have h1 := hY A R (at_perfect hJ h.perfJ) hRA hAR (at_solvable h.solv)
  -- the elements of `J` whose coordinate lies in `[A, R]`
  let T : Subgroup H := ((⁅A, R⁆ : Subgroup Y).comap (coord φ ω)).map (Fix φ ω).subtype ⊓ J
  have hT : ∀ x (hx : x ∈ J), x ∈ T ↔ coord φ ω ⟨x, hJ hx⟩ ∈ (⁅A, R⁆ : Subgroup Y) := by
    intro x hx
    constructor
    · rintro ⟨⟨z, hz, e⟩, -⟩
      have e' : z = ⟨x, hJ hx⟩ := Subtype.ext e
      exact e' ▸ hz
    · exact fun hc => ⟨⟨⟨x, hJ hx⟩, hc, rfl⟩, hx⟩
  have hCT : (⁅J, K⁆ : Subgroup H) ≤ T := by
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    refine mem_of_perfect J T h.perfJ b (h.normJ b hb) (fun x hx t ht => ?_)
      (fun x hx z hz => ?_) a ha
    · have htJ : t ∈ J := ht.2
      have hm : x * t * x⁻¹ ∈ J := mul_mem (mul_mem hx htJ) (inv_mem hx)
      refine (hT _ hm).mpr ?_
      have e : (⟨x * t * x⁻¹, hJ hm⟩ : Fix φ ω) =
          ⟨x, hJ hx⟩ * ⟨t, hJ htJ⟩ * (⟨x, hJ hx⟩ : Fix φ ω)⁻¹ := rfl
      rw [e, map_mul, map_mul, map_inv]
      exact conj_mem_commutator A R _
        (fun a' ha' => mul_mem (mul_mem (mem_at hJ hx) ha') (inv_mem (mem_at hJ hx)))
        (hAR _ (mem_at hJ hx)) _ ((hT t htJ).mp ht)
    · have hxb : ⁅x, b⁆ ∈ (⁅J, K⁆ : Subgroup H) := Subgroup.commutator_mem_commutator hx hb
      have hm : ⁅⁅x, b⁆, z⁆ ∈ J :=
        mul_mem (mul_mem (mul_mem (hCJ hxb) hz) (inv_mem (hCJ hxb))) (inv_mem hz)
      refine (hT _ hm).mpr ?_
      have e : (⟨⁅⁅x, b⁆, z⁆, hJ hm⟩ : Fix φ ω) =
          ⁅(⟨⁅x, b⁆, hC hxb⟩ : Fix φ ω), (⟨z, hJ hz⟩ : Fix φ ω)⁆ := rfl
      rw [e, map_commutatorElement, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (mem_at hC hxb) (mem_at hJ hz)
  have hRle : R ≤ (⁅A, R⁆ : Subgroup Y) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := of_mem_at hy
    exact (hT x.1 (hCJ hx)).mp (hCT hx)
  exact h1.to_le hRle

/-- Two perfect subgroups with solvable commutator commute modulo a `p`-group. -/
theorem isPGroup_pair (p : ℕ) (hY : RadicalCommutes p Y) (hΩ : Nat.card Ω ≤ 24)
    (hφ : Function.Injective φ) (h : Pair J K) : IsPGroup p (⁅J, K⁆ : Subgroup H) := by
  have hbase : (⁅J, K⁆ : Subgroup H) ≤ (top φ).ker :=
    (Subgroup.map_eq_bot_iff _).mp
      (bound39 (Nat.card Ω) (hΩ.trans (by norm_num)) H J K h Ω rfl (top φ))
  have hcomm : ∀ a ∈ J, ∀ b ∈ K, top φ a * top φ b = top φ b * top φ a := by
    intro a ha b hb
    have h1 := MonoidHom.mem_ker.mp (hbase (Subgroup.commutator_mem_commutator ha hb))
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  refine isPGroup_of_coord p hφ _ hbase fun ω => ?_
  rcases SectionsAAux.disjoint_support hΩ (top φ) J K h.perfJ h.perfK hcomm ω with hj | hk
  · exact coord_pair p hY h fun x hx => hj x hx
  · rw [Subgroup.commutator_comm]
    exact coord_pair p hY h.symm fun x hx => hk x hx

/-- There is no room for twenty-five independent perfect subgroups. -/
theorem no_spread_wreath (s : ℕ) (hs : 1 ≤ s) (hsΩ : s * Nat.card Ω ≤ 24)
    (hY : ¬ Spread Y (s + 1)) (hφ : Function.Injective φ) : ¬ Spread H 25 := by
  classical
  rintro ⟨J, h1, h2, h3, h4⟩
  have hΩ : Nat.card Ω ≤ 24 := (Nat.le_mul_of_pos_left _ hs).trans hsΩ
  have pair : ∀ a b, a ≠ b → Pair (J a) (J b) := fun a b hab =>
    ⟨h1 a, h1 b, fun y hy x hx => h3 a b y hy x hx, fun x hx y hy => h3 b a x hx y hy,
      h4 a b hab⟩
  have hbase : ∀ a b, a ≠ b → (⁅J a, J b⁆ : Subgroup H) ≤ (top φ).ker := fun a b hab =>
    (Subgroup.map_eq_bot_iff _).mp (bound39 (Nat.card Ω) (hΩ.trans (by norm_num)) H _ _
      (pair a b hab) Ω rfl (top φ))
  let Moved : Fin 25 → Ω → Prop := fun a ω => ∃ x ∈ J a, top φ x ω ≠ ω
  have uniq : ∀ a b ω, Moved a ω → Moved b ω → a = b := by
    intro a b ω ha hb
    by_contra hab
    have hcomm : ∀ x ∈ J a, ∀ y ∈ J b, top φ x * top φ y = top φ y * top φ x := by
      intro x hx y hy
      have h := MonoidHom.mem_ker.mp (hbase a b hab (Subgroup.commutator_mem_commutator hx hy))
      rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
    rcases SectionsAAux.disjoint_support hΩ (top φ) (J a) (J b) (h1 a) (h1 b) hcomm ω with
      h | h
    · obtain ⟨x, hx, hne⟩ := ha
      exact hne (h x hx)
    · obtain ⟨x, hx, hne⟩ := hb
      exact hne (h x hx)
  have inv : ∀ a ω, Moved a ω → ∀ x ∈ J a, Moved a (top φ x ω) := by
    rintro a ω ⟨z, hz, hne⟩ x hx
    by_contra h
    have hm : x * z * x⁻¹ ∈ J a := mul_mem (mul_mem hx hz) (inv_mem hx)
    have e : top φ (x * z * x⁻¹) (top φ x ω) = top φ x ω :=
      not_not.mp fun e => h ⟨_, hm, e⟩
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Equiv.Perm.mul_apply] at e
    exact hne ((top φ x).injective e)
  have fixes : ∀ a, (¬ ∃ ω, Moved a ω) → ∀ ω, J a ≤ Fix φ ω := fun a ha ω x hx =>
    show top φ x ω = ω from not_not.mp fun e => ha ⟨ω, x, hx, e⟩
  have trivialTop : ∀ a, (¬ ∃ ω, Moved a ω) → ∀ y ∈ J a, (φ y).right = 1 := by
    intro a ha y hy
    refine Subtype.ext (Equiv.ext fun ω => ?_)
    exact fixes a ha ω hy
  let N : Fin 25 → Ω → Prop := fun a ω => ∃ y ∈ J a, (φ y).left ω ≠ 1
  have nonempty : ∀ a, (¬ ∃ ω, Moved a ω) → ∃ ω, N a ω := by
    intro a ha
    by_contra h
    refine h2 a ((Subgroup.eq_bot_iff_forall _).mpr fun y hy => hφ ?_)
    rw [map_one]
    refine SemidirectProduct.ext (funext fun ω => ?_) (trivialTop a ha y hy)
    exact not_not.mp fun e => h ⟨ω, y, hy, e⟩
  -- the support of a subgroup acting trivially is invariant under the moving subgroups
  have link : ∀ a b, (¬ ∃ ω, Moved a ω) → a ≠ b → ∀ x ∈ J b, ∀ ω,
      N a (top φ x ω) → N a ω := by
    intro a b ha hab x hx ω hN
    by_contra hno
    have key : ∀ ω₁, ¬ N a ω₁ → ∀ z ∈ J b, ¬ N a ((top φ z)⁻¹ ω₁) := by
      intro ω₁ hω₁ z hz ⟨y0, hy0, hne⟩
      have hzf : ∀ y ∈ J a, (⁅z, y⁆ : H) ∈ Fix φ ω₁ := by
        intro y hy
        have h := MonoidHom.mem_ker.mp
          (hbase b a hab.symm (Subgroup.commutator_mem_commutator hz hy))
        change top φ ⁅z, y⁆ ω₁ = ω₁
        rw [h]
        rfl
      have value : ∀ y (hy : y ∈ J a), coord φ ω₁ ⟨⁅z, y⁆, hzf y hy⟩ =
          (φ z).left ω₁ * (φ y).left ((top φ z)⁻¹ ω₁) * ((φ z).left ω₁)⁻¹ := by
        intro y hy
        have hy1 : (φ y).left ω₁ = 1 := not_not.mp fun e => hω₁ ⟨y, hy, e⟩
        have hconj : z * y * z⁻¹ ∈ Fix φ ω₁ := by
          change top φ (z * y * z⁻¹) ω₁ = ω₁
          have e : top φ y = 1 := congrArg Subtype.val (trivialTop a ha y hy)
          rw [map_mul, map_mul, e, mul_one, map_inv, mul_inv_cancel]
          rfl
        have e : (⟨⁅z, y⁆, hzf y hy⟩ : Fix φ ω₁) =
            ⟨z * y * z⁻¹, hconj⟩ * (⟨y, fixes a ha ω₁ hy⟩ : Fix φ ω₁)⁻¹ := rfl
        have ey : coord φ ω₁ ⟨y, fixes a ha ω₁ hy⟩ = 1 := hy1
        rw [e, map_mul, map_inv, ey, inv_one, mul_one]
        change (φ (z * y * z⁻¹)).left ω₁ = _
        rw [map_mul, map_mul, map_inv]
        exact left_conj (φ z) (φ y) (trivialTop a ha y hy) ω₁
      let g : J a →* Y := MonoidHom.mk'
        (fun y => coord φ ω₁ ⟨⁅z, y.1⁆, hzf y.1 y.2⟩) fun u w => by
          have hm := mul_mem u.2 w.2
          have eu : (φ (u.1 * w.1)).left ((top φ z)⁻¹ ω₁) =
              (φ u.1).left ((top φ z)⁻¹ ω₁) * (φ w.1).left ((top φ z)⁻¹ ω₁) :=
            map_mul (coord φ ((top φ z)⁻¹ ω₁))
              ⟨u.1, fixes a ha _ u.2⟩ ⟨w.1, fixes a ha _ w.2⟩
          change coord φ ω₁ ⟨⁅z, u.1 * w.1⁆, hzf _ hm⟩ = _
          rw [value _ hm, value _ u.2, value _ w.2, eu]
          group
      have hsol : Group.IsSolvable g.range := by
        have hC : (⁅J b, J a⁆ : Subgroup H) ≤ Fix φ ω₁ := fun c hc => by
          change top φ c ω₁ = ω₁
          rw [MonoidHom.mem_ker.mp (hbase b a hab.symm hc)]
          rfl
        have := at_solvable (φ := φ) (ω := ω₁) (pair b a hab.symm).solv
        have hle : g.range ≤ at_ φ ω₁ ⁅J b, J a⁆ := by
          rintro _ ⟨y, rfl⟩
          exact mem_at hC (Subgroup.commutator_mem_commutator hz y.2)
        exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
          (Subgroup.inclusion_injective hle)
      have h5 := hom_trivial (perfect_type (h1 a)) g.rangeRestrict ⟨y0, hy0⟩
      have h6 : coord φ ω₁ ⟨⁅z, y0⁆, hzf y0 hy0⟩ = 1 := congrArg Subtype.val h5
      rw [value y0 hy0, conj_eq_one_iff] at h6
      exact hne h6
    refine key ω hno x⁻¹ (inv_mem hx) ?_
    rwa [map_inv, inv_inv]
  -- one point for every subgroup, with at most `s` subgroups at a point
  have pick : ∀ b, (∃ ω, Moved b ω) → ∃ c d : Ω, Moved b c ∧ c ≠ d ∧
      ∃ x ∈ J b, top φ x c = d := by
    rintro b ⟨c, x, hx, hne⟩
    exact ⟨c, top φ x c, ⟨x, hx, hne⟩, fun e => hne e.symm, x, hx, rfl⟩
  choose c d hc hcd hd using pick
  let Reach : Fin 25 → Ω → Prop := fun b ω =>
    ∃ h : ∃ ω, Moved b ω, ∃ x ∈ J b, top φ x (c b h) = ω
  have reachMoved : ∀ b ω, Reach b ω → Moved b ω := by
    rintro b ω ⟨h, x, hx, rfl⟩
    exact inv b _ (hc b h) x hx
  have assign : ∀ a, ∃ q : Ω, (∀ h : ∃ ω, Moved a ω, q = d a h) ∧
      ((¬ ∃ ω, Moved a ω) → N a q ∧ ∀ b (h : ∃ ω, Moved b ω), q ≠ d b h) := by
    intro a
    by_cases ha : ∃ ω, Moved a ω
    · exact ⟨d a ha, fun _ => rfl, fun h => absurd ha h⟩
    obtain ⟨p0, hp0⟩ := nonempty a ha
    by_cases hr : ∃ b, Reach b p0
    · obtain ⟨b, hb, x, hx, e⟩ := hr
      have hab : a ≠ b := fun e' => ha (e' ▸ hb)
      refine ⟨c b hb, fun h => absurd h ha, fun _ => ⟨?_, fun b' hb' e' => ?_⟩⟩
      · exact link a b ha hab x hx _ (e.symm ▸ hp0)
      · have m1 : Moved b' (c b hb) := by
          rw [e']
          exact reachMoved b' _ ⟨hb', hd b' hb'⟩
        have : b = b' := uniq b b' _ (hc b hb) m1
        subst this
        exact hcd b hb e'
    · exact ⟨p0, fun h => absurd h ha, fun _ => ⟨hp0, fun b hb e =>
        hr ⟨b, e.symm ▸ ⟨hb, hd b hb⟩⟩⟩⟩
  choose q hqm hqf using assign
  have fiber : ∀ ω, (Finset.univ.filter fun a => q a = ω).card ≤ s := by
    intro ω
    by_cases hm : ∃ a, (∃ ω', Moved a ω') ∧ q a = ω
    · obtain ⟨a, ha, haω⟩ := hm
      refine le_trans (Finset.card_le_one.mpr fun u hu w hw => ?_) hs
      have only : ∀ u, q u = ω → u = a := by
        intro u hu
        by_cases hu' : ∃ ω', Moved u ω'
        · have m1 : Moved u ω := by
            rw [← hu, hqm u hu']
            exact reachMoved u _ ⟨hu', hd u hu'⟩
          have m2 : Moved a ω := by
            rw [← haω, hqm a ha]
            exact reachMoved a _ ⟨ha, hd a ha⟩
          exact uniq u a ω m1 m2
        · exact absurd (hu.trans (haω.symm.trans (hqm a ha))) ((hqf u hu').2 a ha)
      rw [only u (Finset.mem_filter.mp hu).2, only w (Finset.mem_filter.mp hw).2]
    · by_contra hcard
      obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (n := s + 1)
        (s := Finset.univ.filter fun a => q a = ω) (by omega)
      let e : Fin (s + 1) → Fin 25 := fun i => (t.equivFinOfCardEq htc).symm i
      have einj : Function.Injective e := fun u w h =>
        (t.equivFinOfCardEq htc).symm.injective (Subtype.ext h)
      have eq : ∀ i, q (e i) = ω := fun i =>
        (Finset.mem_filter.mp (ht ((t.equivFinOfCardEq htc).symm i).2)).2
      have still : ∀ i, ¬ ∃ ω', Moved (e i) ω' := fun i h => hm ⟨e i, h, eq i⟩
      have hf : ∀ i, J (e i) ≤ Fix φ ω := fun i => fixes _ (still i) ω
      refine hY ⟨fun i => at_ φ ω (J (e i)), fun i => at_perfect (hf i) (h1 _), fun i h => ?_,
        fun i j => at_normalized (hf i) (fun x hx y hy => h3 _ _ x hx y hy),
        fun i j hij => ?_⟩
      · obtain ⟨y, hy, hne⟩ := (eq i ▸ (hqf _ (still i)).1 : N (e i) ω)
        have h1' := mem_at (hf i) hy
        change at_ φ ω (J (e i)) = ⊥ at h
        rw [h, Subgroup.mem_bot] at h1'
        exact hne h1'
      · change Group.IsSolvable
          (⁅at_ φ ω (J (e i)), at_ φ ω (J (e j))⁆ : Subgroup Y)
        rw [← at_commutator (hf i) (hf j)]
        exact at_solvable (h4 _ _ fun h => hij (einj h))
  have total : 25 ≤ s * Nat.card Ω := by
    have := Fintype.ofFinite Ω
    have h := Finset.card_le_mul_card_image (f := q) (Finset.univ : Finset (Fin 25)) s
      fun ω _ => fiber ω
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans (Nat.mul_le_mul_left s ?_)
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  omega

/-- The residual condition for the subgroups of the wreath product. -/
theorem residual_wreath (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (hY : RadicalCommutes p Y) (hΩ : Nat.card Ω ≤ 24) (hφ : Function.Injective φ)
    (B C : Subgroup H) [B.Normal] [C.Normal] (htop : TopChief B C) : ⁅B, C⁆ ≤ pCore p H := by
  rcases PermLargeAux.le_or_le_of_topChief B C htop (top φ).ker with h | h
  · refine absurd ?_ htop.phaseB
    have h1 : IsPhaseA (H ⧸ (top φ).ker) :=
      phaseA_of_surjective (QuotientGroup.quotientKerEquivRange (top φ)).symm.toMonoidHom
        (MulEquiv.surjective _)
        (ResidualAux.phaseA_subgroup (SectionsAAux.phaseA_perm hOut Ω hΩ) _)
    refine phaseA_of_surjective (QuotientGroup.lift (top φ).ker (QuotientGroup.mk' C)
      (by rwa [QuotientGroup.ker_mk'])) (fun y => ?_) h1
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C y
    exact ⟨QuotientGroup.mk' _ x, rfl⟩
  · refine (SolvableLargeAux.commutator_le_inf B C htop.perfect).trans
      (le_core p _ inferInstance ?_)
    have hle : (⁅B, B ⊓ C⁆ : Subgroup H) ≤ B := Subgroup.commutator_le.mpr fun a ha b hb =>
      mul_mem (mul_mem (mul_mem ha hb.1) (inv_mem ha)) (inv_mem hb.1)
    refine isPGroup_of_coord p hφ _ (hle.trans h) fun ω => ?_
    have hB : B ≤ Fix φ ω := fun x hx => by
      change top φ x ω = ω
      rw [MonoidHom.mem_ker.mp (h hx)]
      rfl
    have hR : B ⊓ C ≤ Fix φ ω := inf_le_left.trans hB
    rw [at_commutator hB hR]
    exact hY _ _ (at_perfect hB htop.perfect)
      (Subgroup.map_mono (Subgroup.comap_mono inf_le_left))
      (at_normalized hR fun x _ y hy =>
        (inferInstance : (B ⊓ C).Normal).conj_mem y hy x)
      (at_solvable htop.solvable)

end Wreaths

/-- A smallest subgroup mapping onto a quotient has solvable kernel. -/
theorem exists_cover_solvable {H K : Type} [Group H] [Finite H] [Group K] (ψ : H →* K)
    (hψ : Function.Surjective ψ) : ∃ M : Subgroup H,
      Function.Surjective (ψ.comp M.subtype) ∧ Group.IsSolvable (ψ.comp M.subtype).ker := by
  have hne : {M : Subgroup H | M.map ψ = ⊤}.Nonempty :=
    ⟨⊤, Subgroup.map_top_of_surjective ψ hψ⟩
  obtain ⟨M, hM, hmin⟩ := wellFounded_lt.has_min _ hne
  have hsurj : Function.Surjective (ψ.comp M.subtype) := by
    intro y
    have h : y ∈ M.map ψ := (show M.map ψ = ⊤ from hM) ▸ Subgroup.mem_top y
    obtain ⟨x, hx, e⟩ := h
    exact ⟨⟨x, hx⟩, e⟩
  refine ⟨M, hsurj, ?_⟩
  have hfrat : (ψ.comp M.subtype).ker ≤ frattini M := by
    refine le_iInf fun C => le_iInf fun hC => ?_
    by_contra h
    have hsup : C ⊔ (ψ.comp M.subtype).ker = ⊤ :=
      hC.2 _ (lt_of_le_of_ne le_sup_left fun e => h (e ▸ le_sup_right))
    have hmap : (C.map M.subtype).map ψ = ⊤ := by
      have h1 := congrArg (Subgroup.map (ψ.comp M.subtype)) hsup
      rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr le_rfl, sup_bot_eq,
        Subgroup.map_top_of_surjective _ hsurj] at h1
      rwa [Subgroup.map_map]
    refine hmin _ hmap (lt_of_le_of_ne (Subgroup.map_subtype_le C) fun e => hC.1 ?_)
    refine Subgroup.map_injective M.subtype_injective (e.trans ?_)
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have : Group.IsNilpotent (frattini M) := frattini_nilpotent
  exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hfrat)
    (Subgroup.inclusion_injective hfrat)

/-- What the induction over sections asks holds for the wreath product. -/
theorem layered_wreath (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (Y : Type) [Group Y]
    [Finite Y] (Ω : Type) [Finite Ω] (P : Subgroup (Equiv.Perm Ω)) [Finite (Wreath Y P)]
    (hrad : RadicalCommutes p Y) (s : ℕ) (hs : 1 ≤ s) (hsΩ : s * Nat.card Ω ≤ 24)
    (hY : ¬ Spread Y (s + 1)) : LargeAux.Layered (Wreath Y P) := by
  have hΩ : Nat.card Ω ≤ 24 := (Nat.le_mul_of_pos_left _ hs).trans hsΩ
  refine ⟨fun H K _ _ ψ hψ => ?_, fun t _ h => ?_, fun t B C _ _ htop => ?_⟩
  · obtain ⟨M, hM, hk⟩ := exists_cover_solvable ψ hψ
    have := hk
    let φ : M →* Wreath Y P := H.subtype.comp M.subtype
    have hφ : Function.Injective φ := H.subtype_injective.comp M.subtype_injective
    have hfc : FactorCommutativity M (pCore p M) := by
      intro E hE E' hE' hne
      have hij : (⟨E, hE⟩ : Factors M) ≠ ⟨E', hE'⟩ := fun e => hne (congrArg Subtype.val e)
      exact lifts_commutator_le_pCore p ⟨E, hE⟩ ⟨E', hE'⟩
        (isPGroup_pair (φ := φ) p hrad hΩ hφ (pair_lifts M _ _ hij))
    exact ⟨pCore p K, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent,
      SolvableOverAux.fc_pCore_of_surjective p (ψ.comp M.subtype) hM hfc⟩
  · exact no_spread_wreath (φ := t.H.subtype) s hs hsΩ hY t.H.subtype_injective
      (of_surjective (QuotientGroup.mk' t.N) (QuotientGroup.mk'_surjective t.N) h)
  · obtain ⟨M, hM, hk⟩ := exists_cover_solvable (QuotientGroup.mk' t.N)
      (QuotientGroup.mk'_surjective t.N)
    let φ : M →* Wreath Y P := t.H.subtype.comp M.subtype
    have hφ : Function.Injective φ := t.H.subtype_injective.comp M.subtype_injective
    have h1 : ⁅B, C⁆ ≤ pCore p t.Grp :=
      PermLargeAux.residual_of_cover p ((QuotientGroup.mk' t.N).comp M.subtype) hM hk
        (fun B' C' _ _ h => residual_wreath (φ := φ) hOut p hrad hΩ hφ B' C' h) B C htop
    exact ⟨pCore p t.Grp, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent, h1⟩

end TopWreathAux

open TopWreathAux SpreadAux PermBoundAux in
/-- Let `S` be a finite simple group which is not commutative and a quotient of a group of
semilinear permutations of dimension at most three, and `Ω` a set of at most `24` points. Then
what the induction over sections asks holds for `Aut(S) ≀ P`, for every group `P` of
permutations of `Ω`, given Schreier's conjecture. -/
theorem layered_wreath_semilinear (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 3) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (Ω : Type) [Finite Ω] (hΩ : Nat.card Ω ≤ 24) (P : Subgroup (Equiv.Perm Ω))
    [Finite (MulAut S)] [Finite (Wreath (MulAut S) P)] :
    LargeAux.Layered (Wreath (MulAut S) P) := by
  have : _root_.Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  have hcen : Subgroup.center S = ⊥ := by
    rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
    · exact h
    refine absurd (fun a b : S => ?_) hna
    have hb : b ∈ Subgroup.center S := h ▸ Subgroup.mem_top b
    exact Subgroup.mem_center_iff.mp hb a
  set c : S →* MulAut S := MulAut.conj with hc
  have hinj : Function.Injective c := by
    refine (MonoidHom.ker_eq_bot_iff c).mp ((Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_)
    refine (Subgroup.eq_bot_iff_forall _).mp hcen x (Subgroup.mem_center_iff.mpr fun y => ?_)
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y
    change x * y * x⁻¹ = y at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have : c.range.Normal := by
    rw [hc]
    infer_instance
  have : Group.IsSolvable (MulAut S ⧸ c.range) := hOut S
  have inner : ∀ B : Subgroup (MulAut S), ⁅B, B⁆ = B → B ≤ c.range := by
    intro B hB x hx
    have h := hom_trivial (perfect_type hB) ((QuotientGroup.mk' c.range).comp B.subtype) ⟨x, hx⟩
    exact (QuotientGroup.eq_one_iff x).mp h
  refine layered_wreath hOut p (MulAut S) Ω P ?_ 1 le_rfl (by omega) ?_
  · intro B R hB hRB hRn hR
    have hBc := inner B hB
    have eB : (B.comap c).map c = B := Subgroup.map_comap_eq_self hBc
    have eR : (R.comap c).map c = R := Subgroup.map_comap_eq_self (hRB.trans hBc)
    have hB' : ⁅B.comap c, B.comap c⁆ = B.comap c :=
      Subgroup.map_injective hinj (by rw [Subgroup.map_commutator, eB, hB])
    have : Group.IsSolvable (R.comap c) :=
      Group.isSolvable_of_isSolvable_injective
        (f := (c.comp (R.comap c).subtype).codRestrict R fun x => x.2) fun x y e =>
          Subtype.ext (hinj (congrArg Subtype.val e :))
    have h := radical_of_semilinear p d hd A f hf (B.comap c) (R.comap c) hB'
      (Subgroup.comap_mono hRB) fun b hb x hx => by
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
        exact hRn _ hb _ hx
    have h' := h.map c
    rwa [Subgroup.map_commutator, eB, eR] at h'
  · rintro ⟨J, h1, h2, h3, h4⟩
    have hle : ∀ i, J i ≤ c.range := fun i => inner _ (h1 i)
    have h5 : Spread c.range (1 + 1) := of_family c.range J hle h1 h2 h3 h4
    have h6 : Spread S (1 + 1) :=
      SpreadAux.map (MonoidHom.ofInjective hinj).symm.toMonoidHom (MulEquiv.injective _) h5
    have h7 := semilinear p d (Or.inl (by omega))
      ((semilinearGroup F (Fin d → F)).subtype.comp A.subtype)
      ((semilinearGroup F (Fin d → F)).subtype_injective.comp A.subtype_injective)
      (fun a => a.1.2) (of_surjective f hf h6)
    omega

/-- Lemma 8.1(3), a group on top which need not be solvable, given Schreier's conjecture: let `S`
be a finite simple group which is not commutative and a quotient of a group of semilinear
permutations of dimension at most three over a finite field (for example `PSL_2(q)`, `PSL_3(q)`
and `PSU_3(q)`), and let `P` be any group of permutations of `m ≤ 24` points. Then `Aut(S) ≀ P` is
solved at every arity. -/
theorem solves_nonsolvable_top_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 3) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (m : ℕ) (hm : m ≤ 24) (P : Subgroup (Equiv.Perm (Fin m))) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) P)) r k := by
  have : Finite (MulAut S) := Finite.of_injective (fun g => (g : S → S)) DFunLike.coe_injective
  have : Finite (Wreath (MulAut S) P) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact LargeAux.solves_of_layered hOut (Wreath (MulAut S) P)
    (layered_wreath_semilinear hOut p d hd F S hna A f hf (Fin m) (by rwa [Nat.card_fin]) P) r hr

end CosetCSP
