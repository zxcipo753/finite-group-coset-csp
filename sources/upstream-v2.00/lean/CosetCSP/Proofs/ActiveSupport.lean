/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.FactorTransfer
import CosetCSP.Proofs.EngineGroups

/-!
# The active factors of an irreducible module

Let `G` be a finite Phase-A group and `V` an irreducible `𝔽_p[G]`-module on which the perfect
lifts of distinct simple direct factors commute. Every perfect lift acts semisimply, so `V` splits
into its fixed vectors and the span of the commutators, and an element of the augmentation ideal of
the lift projects onto the second part. These projectors commute, and `V` splits into pieces on
which exactly a given set of lifts acts. Conjugation permutes the pieces, so all non-zero pieces
have the same number of active factors, and each is irreducible under its stabilizer.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SupportAux

open FactorAux

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)

/-! ## Invariant submodules -/

/-- `W` is invariant under the subgroup `L`. -/
def Inv (L : Subgroup G) (W : Submodule (ZMod p) V) : Prop :=
  ∀ g ∈ L, ∀ w ∈ W, ρ g w ∈ W

/-- `S` is a simple invariant submodule for `L`. -/
def Simple (L : Subgroup G) (S : Submodule (ZMod p) V) : Prop :=
  Inv p ρ L S ∧ S ≠ ⊥ ∧ ∀ T ≤ S, Inv p ρ L T → T = ⊥ ∨ T = S

/-- Every invariant submodule has an invariant complement. -/
def Reducible (L : Subgroup G) : Prop :=
  ∀ W, Inv p ρ L W → ∃ W', Inv p ρ L W' ∧ Disjoint W W' ∧ W ⊔ W' = ⊤

theorem inv_sup {L : Subgroup G} {A B : Submodule (ZMod p) V} (hA : Inv p ρ L A)
    (hB : Inv p ρ L B) : Inv p ρ L (A ⊔ B) := by
  intro g hg w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact Submodule.add_mem_sup (hA g hg a ha) (hB g hg b hb)

theorem inv_inf {L : Subgroup G} {A B : Submodule (ZMod p) V} (hA : Inv p ρ L A)
    (hB : Inv p ρ L B) : Inv p ρ L (A ⊓ B) := fun g hg w hw =>
  ⟨hA g hg w hw.1, hB g hg w hw.2⟩

theorem inv_iSup {L : Subgroup G} {ι : Sort*} (A : ι → Submodule (ZMod p) V)
    (hA : ∀ i, Inv p ρ L (A i)) : Inv p ρ L (⨆ i, A i) := by
  intro g hg w hw
  have h : (⨆ i, A i) ≤ (⨆ i, A i).comap (ρ g) :=
    iSup_le fun i x hx => Submodule.mem_iSup_of_mem i (hA i g hg x hx)
  exact h hw

variable [Finite V]

theorem exists_simple_le {L : Subgroup G} {W : Submodule (ZMod p) V} (hW : Inv p ρ L W)
    (hne : W ≠ ⊥) : ∃ S ≤ W, Simple p ρ L S := by
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun S : Submodule (ZMod p) V => (S : Set V)) SetLike.coe_injective
  obtain ⟨S, ⟨hSW, hSi, hSne⟩, hmin⟩ := (wellFounded_lt (α := Submodule (ZMod p) V)).has_min
    {S | S ≤ W ∧ Inv p ρ L S ∧ S ≠ ⊥} ⟨W, le_rfl, hW, hne⟩
  refine ⟨S, hSW, hSi, hSne, fun T hT hTi => ?_⟩
  by_cases h : T = ⊥
  · exact Or.inl h
  · exact Or.inr (hT.eq_of_not_lt (hmin T ⟨hT.trans hSW, hTi, h⟩))

/-- A module which is the sum of its simple submodules is completely reducible. -/
theorem reducible_of_iSup {L : Subgroup G}
    (h : (⨆ S : {S // Simple p ρ L S}, S.1) = ⊤) : Reducible p ρ L := by
  intro W hW
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun S : Submodule (ZMod p) V => (S : Set V)) SetLike.coe_injective
  obtain ⟨W', ⟨hi, hd⟩, hmax⟩ := (wellFounded_gt (α := Submodule (ZMod p) V)).has_min
    {W' | Inv p ρ L W' ∧ Disjoint W W'} ⟨⊥, fun _ _ w hw => by
      rw [(Submodule.mem_bot _).mp hw, map_zero]
      exact zero_mem _, disjoint_bot_right⟩
  refine ⟨W', hi, hd, ?_⟩
  by_contra htop
  have : ¬ ∀ S : {S // Simple p ρ L S}, S.1 ≤ W ⊔ W' := fun hall =>
    htop (top_le_iff.mp (le_trans (le_of_eq h.symm) (iSup_le hall)))
  obtain ⟨⟨S, hS⟩, hnot⟩ := not_forall.mp this
  have hint : S ⊓ (W ⊔ W') = ⊥ :=
    (hS.2.2 _ inf_le_left (inv_inf p ρ hS.1 (inv_sup p ρ hW hi))).resolve_right
      fun e => hnot ((le_of_eq e.symm).trans inf_le_right)
  have hdis : Disjoint W (W' ⊔ S) := by
    refine Submodule.disjoint_def.mpr fun x hx hxs => ?_
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.mp hxs
    have h1 : s ∈ S ⊓ (W ⊔ W') := by
      refine ⟨hs, ?_⟩
      have e : s = (a + s) - a := (add_sub_cancel_left a s).symm
      rw [e]
      exact sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right ha)
    rw [hint, Submodule.mem_bot] at h1
    rw [h1, add_zero] at hx ⊢
    exact Submodule.disjoint_def.mp hd a hx ha
  have hlt : W' < W' ⊔ S := by
    refine lt_of_le_of_ne le_sup_left fun e => hnot ?_
    exact (le_sup_right.trans e.symm.le).trans le_sup_right
  exact hmax (W' ⊔ S) ⟨inv_sup p ρ hi hS.1, hdis⟩ hlt

theorem iSup_of_reducible {L : Subgroup G} (h : Reducible p ρ L) :
    (⨆ S : {S // Simple p ρ L S}, S.1) = ⊤ := by
  have hi : Inv p ρ L (⨆ S : {S // Simple p ρ L S}, S.1) := inv_iSup p ρ _ fun S => S.2.1
  obtain ⟨C, hC, hd, htop⟩ := h _ hi
  by_cases hb : C = ⊥
  · rwa [hb, sup_bot_eq] at htop
  obtain ⟨S, hSC, hS⟩ := exists_simple_le p ρ hC hb
  have h1 : S ≤ ⨆ S : {S // Simple p ρ L S}, S.1 :=
    le_iSup (fun S : {S // Simple p ρ L S} => S.1) ⟨S, hS⟩
  exact absurd (le_bot_iff.mp ((le_inf h1 hSC).trans hd.le_bot)) hS.2.1

/-- Clifford: a subgroup normalized by a completely reducible subgroup that contains it is
completely reducible. -/
theorem reducible_normal {L M : Subgroup G} (hML : M ≤ L)
    (hn : ∀ g ∈ L, ∀ m ∈ M, g⁻¹ * m * g ∈ M) (hL : Reducible p ρ L) : Reducible p ρ M := by
  refine reducible_of_iSup p ρ (top_le_iff.mp ?_)
  rw [← iSup_of_reducible p ρ hL]
  refine iSup_le fun ⟨T, hT⟩ => ?_
  obtain ⟨U, hUT, hU⟩ := exists_simple_le p ρ (fun m hm w hw => hT.1 m (hML hm) w hw) hT.2.1
  have hmul : ∀ (a b : G) (v : V), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]
    rfl
  have hback : ∀ (a : G) (v : V), ρ a⁻¹ (ρ a v) = v := fun a v => by
    rw [hmul, inv_mul_cancel, map_one]
    rfl
  have hforth : ∀ (a : G) (v : V), ρ a (ρ a⁻¹ v) = v := fun a v => by
    rw [hmul, mul_inv_cancel, map_one]
    rfl
  -- the translates of `U`
  have htr : ∀ g ∈ L, Simple p ρ M (U.map (ρ g)) := by
    intro g hg
    refine ⟨?_, fun h => hU.2.1 ?_, fun A hA hAi => ?_⟩
    · rintro m hm _ ⟨u, hu, rfl⟩
      refine ⟨ρ (g⁻¹ * m * g) u, hU.1 _ (hn g hg m hm) u hu, ?_⟩
      rw [hmul, hmul]
      congr 2
      group
    · refine (Submodule.eq_bot_iff U).mpr fun u hu => ?_
      have h1 : ρ g u ∈ U.map (ρ g) := Submodule.mem_map_of_mem hu
      rw [h, Submodule.mem_bot] at h1
      rw [← hback g u, h1, map_zero]
    · have hAU : A.map (ρ g⁻¹) ≤ U := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hA ha
        rwa [hback]
      have hAi' : Inv p ρ M (A.map (ρ g⁻¹)) := by
        rintro m hm _ ⟨a, ha, rfl⟩
        have h1 : g * m * g⁻¹ ∈ M := by
          have := hn g⁻¹ (inv_mem hg) m hm
          rwa [inv_inv] at this
        refine ⟨ρ (g * m * g⁻¹) a, hAi _ h1 a ha, ?_⟩
        rw [hmul, hmul]
        congr 2
        group
      rcases hU.2.2 _ hAU hAi' with h | h
      · refine Or.inl ((Submodule.eq_bot_iff A).mpr fun a ha => ?_)
        have h1 : ρ g⁻¹ a ∈ A.map (ρ g⁻¹) := Submodule.mem_map_of_mem ha
        rw [h, Submodule.mem_bot] at h1
        rw [← hforth g a, h1, map_zero]
      · refine Or.inr (le_antisymm hA ?_)
        rintro _ ⟨u, hu, rfl⟩
        have h1 : u ∈ A.map (ρ g⁻¹) := h.symm ▸ hu
        obtain ⟨a, ha, e⟩ := h1
        rwa [← e, hforth]
  set W : Submodule (ZMod p) V := ⨆ g : L, U.map (ρ g.1) with hW
  have hWT : W ≤ T := iSup_le fun g => by
    rintro _ ⟨u, hu, rfl⟩
    exact hT.1 g.1 g.2 u (hUT hu)
  have hWi : Inv p ρ L W := by
    intro h hh w hw
    have h1 : W ≤ W.comap (ρ h) := by
      refine iSup_le fun g => ?_
      rintro _ ⟨u, hu, rfl⟩
      change ρ h (ρ g.1 u) ∈ W
      rw [hmul]
      exact Submodule.mem_iSup_of_mem (⟨h, hh⟩ * g : L) (Submodule.mem_map_of_mem hu)
    exact h1 hw
  have hUW : U ≤ W := by
    intro u hu
    refine Submodule.mem_iSup_of_mem (1 : L) ⟨u, hu, ?_⟩
    change ρ 1 u = u
    rw [map_one]
    rfl
  have hWne : W ≠ ⊥ := fun h => hU.2.1 (le_bot_iff.mp (h ▸ hUW))
  have hWeq : W = T := (hT.2.2 W hWT hWi).resolve_left hWne
  change T ≤ _
  rw [← hWeq]
  exact iSup_le fun g => le_iSup (fun S : {S // Simple p ρ M S} => S.1) ⟨_, htr g.1 g.2⟩

/-! ## Fixed vectors and commutators -/

/-- The vectors fixed by `L`. -/
def fixed (L : Subgroup G) : Submodule (ZMod p) V where
  carrier := {v | ∀ g ∈ L, ρ g v = v}
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  smul_mem' a v hv g hg := by rw [map_smul, hv g hg]

/-- The span of the vectors `g v - v` with `g ∈ L`. -/
def moved (L : Subgroup G) : Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {w | ∃ g ∈ L, ∃ v : V, w = ρ g v - v}

/-- The augmentation ideal of `L`, inside the group algebra of `G`. -/
noncomputable def aug (L : Subgroup G) : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) :=
  Submodule.span (ZMod p) {a | ∃ g ∈ L, a = MonoidAlgebra.of (ZMod p) G g - 1}

omit [Finite V] in
theorem aug_mul {L : Subgroup G} {a b : MonoidAlgebra (ZMod p) G} (ha : a ∈ aug p L)
    (hb : b ∈ aug p L) : a * b ∈ aug p L := by
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ aug p L) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ha hb
  · rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    have e : (MonoidAlgebra.of (ZMod p) G g - 1) * (MonoidAlgebra.of (ZMod p) G h - 1) =
        (MonoidAlgebra.of (ZMod p) G (g * h) - 1) - (MonoidAlgebra.of (ZMod p) G g - 1) -
          (MonoidAlgebra.of (ZMod p) G h - 1) := by
      rw [map_mul, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul]
      abel
    rw [e]
    exact sub_mem (sub_mem (Submodule.subset_span ⟨_, mul_mem hg hh, rfl⟩)
      (Submodule.subset_span ⟨g, hg, rfl⟩)) (Submodule.subset_span ⟨h, hh, rfl⟩)
  · intro b _
    rw [zero_mul]
    exact zero_mem _
  · intro a _
    rw [mul_zero]
    exact zero_mem _
  · intro x y z _ _ _ h1 h2
    rw [add_mul]
    exact add_mem h1 h2
  · intro x y z _ _ _ h1 h2
    rw [mul_add]
    exact add_mem h1 h2
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r h

omit [Finite V] in
theorem aug_apply_fixed {L : Subgroup G} {a : MonoidAlgebra (ZMod p) G} (ha : a ∈ aug p L)
    {v : V} (hv : v ∈ fixed p ρ L) : ρ.asAlgebraHom a v = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    rw [map_sub, map_one, Representation.asAlgebraHom_of]
    change ρ g v - v = 0
    rw [hv g hg, sub_self]
  | zero => rw [map_zero]; rfl
  | add x y _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul r x _ h => rw [map_smul, LinearMap.smul_apply, h, smul_zero]

omit [Finite V] in
theorem aug_apply_mem {L : Subgroup G} {a : MonoidAlgebra (ZMod p) G} (ha : a ∈ aug p L)
    (v : V) : ρ.asAlgebraHom a v ∈ moved p ρ L := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    rw [map_sub, map_one, Representation.asAlgebraHom_of]
    exact Submodule.subset_span ⟨g, hg, v, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem h1 h2
  | smul r x _ h =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r h

omit [Finite V] in
theorem moved_inv (L : Subgroup G) : Inv p ρ L (moved p ρ L) := by
  intro h hh w hw
  have h1 : moved p ρ L ≤ (moved p ρ L).comap (ρ h) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, hg, v, rfl⟩
    have e : ρ h (ρ g v - v) = ρ (h * g * h⁻¹) (ρ h v) - ρ h v := by
      rw [map_sub]
      congr 1
      have : ρ (h * g * h⁻¹) * ρ h = ρ h * ρ g := by
        rw [← map_mul, ← map_mul]
        congr 1
        group
      exact (congrArg (fun f : Module.End (ZMod p) V => f v) this).symm
    change ρ h (ρ g v - v) ∈ moved p ρ L
    rw [e]
    exact Submodule.subset_span ⟨_, mul_mem (mul_mem hh hg) (inv_mem hh), _, rfl⟩
  exact h1 hw

omit [Finite V] in
theorem fixed_inv (L : Subgroup G) : Inv p ρ L (fixed p ρ L) := fun g hg w hw => by
  rw [hw g hg]
  exact hw

omit [Finite V] in
theorem disjoint_fixed_moved {L : Subgroup G} (h : Reducible p ρ L) :
    Disjoint (fixed p ρ L) (moved p ρ L) := by
  set I := fixed p ρ L ⊓ moved p ρ L with hI
  have hIi : Inv p ρ L I := inv_inf p ρ (fixed_inv p ρ L) (moved_inv p ρ L)
  obtain ⟨C, hC, hd, htop⟩ := h I hIi
  have hle : moved p ρ L ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, hg, v, rfl⟩
    have hv : v ∈ I ⊔ C := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    have e : ρ g (a + b) - (a + b) = ρ g b - b := by
      rw [map_add, ha.1 g hg, add_sub_add_left_eq_sub]
    rw [e]
    exact sub_mem (hC g hg b hb) hb
  rw [disjoint_iff, ← hI]
  exact le_bot_iff.mp ((le_inf le_rfl (inf_le_right.trans hle)).trans hd.le_bot)

omit [Finite V] in
theorem sup_fixed_moved {L : Subgroup G} (h : Reducible p ρ L) :
    fixed p ρ L ⊔ moved p ρ L = ⊤ := by
  obtain ⟨C, hC, hd, htop⟩ := h _ (moved_inv p ρ L)
  have hle : C ≤ fixed p ρ L := by
    intro c hc g hg
    have h1 : ρ g c - c ∈ moved p ρ L ⊓ C :=
      ⟨Submodule.subset_span ⟨g, hg, c, rfl⟩, sub_mem (hC g hg c hc) hc⟩
    have h2 := hd.le_bot h1
    exact sub_eq_zero.mp ((Submodule.mem_bot _).mp h2)
  refine top_le_iff.mp ?_
  rw [← htop]
  exact sup_le le_sup_right (hle.trans le_sup_left)

/-- The augmentation idempotent: an element of the augmentation ideal of a completely reducible
subgroup acts as the identity on the commutators. -/
theorem exists_projector {L : Subgroup G} (h : Reducible p ρ L) :
    ∃ a ∈ aug p L, ∀ v ∈ moved p ρ L, ρ.asAlgebraHom a v = v := by
  let W := moved p ρ L
  let : DistribMulAction L W :=
    { smul := fun g w => ⟨ρ g.1 w.1, moved_inv p ρ L g.1 g.2 w.1 w.2⟩
      one_smul := fun w => Subtype.ext (by
        change ρ ((1 : L) : G) w.1 = w.1
        rw [OneMemClass.coe_one, map_one]
        rfl)
      mul_smul := fun a b w => Subtype.ext (by
        change ρ ((a * b : L) : G) w.1 = ρ a.1 (ρ b.1 w.1)
        rw [MulMemClass.coe_mul, map_mul]
        rfl)
      smul_zero := fun g => Subtype.ext (map_zero (ρ g.1))
      smul_add := fun g a b => Subtype.ext (map_add (ρ g.1) a.1 b.1) }
  obtain ⟨c, hc⟩ := lem_4_1_2_proved L p W (fun U U' hU hU' hlt => by
    by_contra hno
    have htriv : ∀ g : L, ∀ u ∈ U', g • u - u ∈ U := fun g u hu =>
      not_not.mp fun h => hno ⟨g, u, hu, h⟩
    set A : Submodule (ZMod p) V := U.map W.subtype with hA
    have hAi : Inv p ρ L A := by
      rintro g hg _ ⟨u, hu, rfl⟩
      exact ⟨_, hU ⟨g, hg⟩ u hu, rfl⟩
    obtain ⟨C, hC, hd, htop⟩ := h A hAi
    obtain ⟨u', hu', hnu⟩ := SetLike.exists_of_lt hlt
    have hmem : (u' : V) ∈ A ⊔ C := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨a0, ha0, rfl⟩ := ha
    set d : W := u' - a0 with hd0
    have hdU : d ∈ U' := sub_mem hu' (hlt.le ha0)
    have hdb : (d : V) = b := by
      change (u' : V) - (a0 : V) = b
      rw [← e]
      exact add_sub_cancel_left _ _
    have hdfix : (d : V) ∈ fixed p ρ L := by
      intro g hg
      have h1 : ρ g (d : V) - (d : V) ∈ A := ⟨_, htriv ⟨g, hg⟩ d hdU, rfl⟩
      have h2 : ρ g (d : V) - (d : V) ∈ C := by
        rw [hdb]
        exact sub_mem (hC g hg b hb) hb
      have h3 := hd.le_bot (Submodule.mem_inf.mpr ⟨h1, h2⟩)
      exact sub_eq_zero.mp ((Submodule.mem_bot _).mp h3)
    have hd00 : (d : V) = 0 :=
      Submodule.disjoint_def.mp (disjoint_fixed_moved p ρ h) _ hdfix d.2
    refine hnu ?_
    have : u' = a0 := sub_eq_zero.mp (Subtype.ext hd00 : d = 0)
    rw [this]
    exact ha0)
  refine ⟨c.sum fun g r => r • (MonoidAlgebra.of (ZMod p) G g.1 - 1), ?_, fun v hv => ?_⟩
  · exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨g.1, g.2, rfl⟩)
  · have h1 := congrArg (fun w : W => (w : V)) (hc ⟨v, hv⟩)
    refine Eq.trans ?_ h1
    simp only [Finsupp.sum, map_sum, map_smul, map_sub, map_one,
      Representation.asAlgebraHom_of, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.one_apply, AddSubmonoidClass.coe_finset_sum,
      SetLike.val_smul, AddSubgroupClass.coe_sub]
    rfl

/-! ## The pieces of an irreducible module -/

variable [Finite G]

/-- The data of the active factors: for every factor `i` an element of the augmentation ideal of
the lift whose action is the projector `e i` onto the commutators along the fixed vectors. -/
structure Projectors where
  /-- The elements of the group algebra. -/
  c : Factors G → MonoidAlgebra (ZMod p) G
  mem_aug : ∀ i, c i ∈ aug p (lift i)
  onto : ∀ i, ∀ v ∈ moved p ρ (lift i), ρ.asAlgebraHom (c i) v = v
  sup_top : ∀ i, fixed p ρ (lift i) ⊔ moved p ρ (lift i) = ⊤
  disj : ∀ i, Disjoint (fixed p ρ (lift i)) (moved p ρ (lift i))

variable {p ρ}

/-- The projector of the factor `i`. -/
noncomputable abbrev Projectors.e (P : Projectors p ρ) (i : Factors G) : Module.End (ZMod p) V :=
  ρ.asAlgebraHom (P.c i)

theorem exists_projectors (hA : IsPhaseA G)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Nonempty (Projectors p ρ) := by
  have htop : Reducible p ρ ⊤ := by
    intro W hW
    rcases hirr W fun g => hW g (Subgroup.mem_top g) with h | h
    · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, h ▸ disjoint_bot_left, by simp⟩
    · exact ⟨⊥, fun _ _ w hw => by
        rw [(Submodule.mem_bot _).mp hw, map_zero]
        exact zero_mem _, disjoint_bot_right, by simp [h]⟩
  have hD : Reducible p ρ (derivedLimit G) :=
    reducible_normal p ρ le_top (fun g _ m hm => by
      have := (inferInstance : (derivedLimit G).Normal).conj_mem m hm g⁻¹
      rwa [inv_inv] at this) htop
  have hJ : ∀ i : Factors G, Reducible p ρ (lift i) := by
    intro i
    refine reducible_normal p ρ (LiftAux.perfect_le_derivedLimit (lift_perfect i))
      (fun g hg m hm => ?_) hD
    have h1 := conj_mem_lift (g := g⁻¹) (i := i)
      (act_of_mem_socleLift (inv_mem (derivedLimit_le_socleLift hA hg)) i) hm
    rwa [inv_inv] at h1
  have h := fun i => exists_projector p ρ (hJ i)
  choose c hc1 hc2 using h
  exact ⟨⟨c, hc1, hc2, fun i => sup_fixed_moved p ρ (hJ i),
    fun i => disjoint_fixed_moved p ρ (hJ i)⟩⟩

namespace Projectors

variable (P : Projectors p ρ)

theorem apply_fixed (i : Factors G) {v : V} (hv : v ∈ fixed p ρ (lift i)) : P.e i v = 0 :=
  aug_apply_fixed p ρ (P.mem_aug i) hv

theorem apply_mem (i : Factors G) (v : V) : P.e i v ∈ moved p ρ (lift i) :=
  aug_apply_mem p ρ (P.mem_aug i) v

theorem sub_mem_fixed (i : Factors G) (v : V) : v - P.e i v ∈ fixed p ρ (lift i) := by
  have hv : v ∈ fixed p ρ (lift i) ⊔ moved p ρ (lift i) := P.sup_top i ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  have e : P.e i (a + b) = b := by
    rw [map_add, P.apply_fixed i ha, zero_add]
    exact P.onto i b hb
  rwa [e, add_sub_cancel_right]

theorem idem (i : Factors G) (v : V) : P.e i (P.e i v) = P.e i v :=
  P.onto i _ (P.apply_mem i v)

/-- On the augmentation ideal of the lift the projector is a two-sided unit. -/
theorem e_aug (i : Factors G) {b : MonoidAlgebra (ZMod p) G} (hb : b ∈ aug p (lift i)) (v : V) :
    P.e i (ρ.asAlgebraHom b v) = ρ.asAlgebraHom b v :=
  P.onto i _ (aug_apply_mem p ρ hb v)

theorem aug_e (i : Factors G) {b : MonoidAlgebra (ZMod p) G} (hb : b ∈ aug p (lift i)) (v : V) :
    ρ.asAlgebraHom b (P.e i v) = ρ.asAlgebraHom b v := by
  have h := aug_apply_fixed p ρ hb (P.sub_mem_fixed i v)
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- A linear map that preserves the fixed vectors and the commutators of the factor `i` and sends
them to those of the factor `j` carries the projector of `i` to the projector of `j`. -/
theorem intertwine {i j : Factors G} (f : V →ₗ[ZMod p] V)
    (hf : ∀ v ∈ fixed p ρ (lift i), f v ∈ fixed p ρ (lift j))
    (hm : ∀ v ∈ moved p ρ (lift i), f v ∈ moved p ρ (lift j)) (v : V) :
    f (P.e i v) = P.e j (f v) := by
  have h1 : P.e j (f (P.e i v)) = f (P.e i v) := P.onto j _ (hm _ (P.apply_mem i v))
  have h2 : P.e j (f (v - P.e i v)) = 0 := P.apply_fixed j (hf _ (P.sub_mem_fixed i v))
  rw [map_sub, map_sub, h1] at h2
  exact (sub_eq_zero.mp h2).symm

theorem equivariant (g : G) (i : Factors G) (v : V) :
    ρ g (P.e i v) = P.e (act g i) (ρ g v) := by
  have hmul : ∀ (a b : G) (v : V), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]
    rfl
  have hmem : ∀ x ∈ lift (act g i), ∃ y ∈ lift i, g * y * g⁻¹ = x := by
    intro x hx
    rw [← conj_lift] at hx
    obtain ⟨y, hy, e⟩ := hx
    exact ⟨y, hy, e⟩
  refine P.intertwine (ρ g) (fun v hv x hx => ?_) (fun v hv => ?_) v
  · obtain ⟨y, hy, rfl⟩ := hmem x hx
    rw [hmul, show g * y * g⁻¹ * g = g * y by group, ← hmul, hv y hy]
  · have h : moved p ρ (lift i) ≤ (moved p ρ (lift (act g i))).comap (ρ g) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, w, rfl⟩
      have h1 : g * y * g⁻¹ ∈ lift (act g i) := by
        rw [← conj_lift]
        exact ⟨y, hy, rfl⟩
      have e : ρ g (ρ y w - w) = ρ (g * y * g⁻¹) (ρ g w) - ρ g w := by
        rw [map_sub, hmul, hmul, show g * y * g⁻¹ * g = g * y by group]
      change ρ g (ρ y w - w) ∈ moved p ρ (lift (act g i))
      rw [e]
      exact Submodule.subset_span ⟨_, h1, _, rfl⟩
    exact h hv

/-- The factors commute on the module. -/
def Commuting (ρ : Representation (ZMod p) G V) : Prop :=
  ∀ i j : Factors G, i ≠ j → ∀ a ∈ lift i, ∀ b ∈ lift j, ρ ⁅a, b⁆ = 1

theorem comm (hc : Commuting ρ) (i j : Factors G) (v : V) :
    P.e i (P.e j v) = P.e j (P.e i v) := by
  by_cases hij : i = j
  · rw [hij]
  have hg : ∀ b ∈ lift j, ∀ w : V, ρ b (P.e i w) = P.e i (ρ b w) := by
    intro b hb w
    have hab : ∀ a ∈ lift i, ∀ w : V, ρ a (ρ b w) = ρ b (ρ a w) := by
      intro a ha w
      have h1 := hc i j hij a ha b hb
      have h2 : ρ a * ρ b = ρ b * ρ a := by
        rw [← map_mul, ← map_mul,
          show a * b = ⁅a, b⁆ * (b * a) by rw [commutatorElement_def]; group, map_mul, h1,
          one_mul]
      exact congrArg (fun f : Module.End (ZMod p) V => f w) h2
    refine P.intertwine (ρ b) (fun v hv a ha => ?_) (fun v hv => ?_) w
    · rw [hab a ha, hv a ha]
    · have h : moved p ρ (lift i) ≤ (moved p ρ (lift i)).comap (ρ b) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, u, rfl⟩
        change ρ b (ρ a u - u) ∈ moved p ρ (lift i)
        rw [map_sub, ← hab a ha]
        exact Submodule.subset_span ⟨a, ha, _, rfl⟩
      exact h hv
  have halg : ∀ x ∈ aug p (lift j), ∀ w : V,
      ρ.asAlgebraHom x (P.e i w) = P.e i (ρ.asAlgebraHom x w) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro w
      rw [map_sub, map_one, Representation.asAlgebraHom_of]
      change ρ b (P.e i w) - P.e i w = P.e i (ρ b w - w)
      rw [map_sub, hg b hb]
    | zero =>
      intro w
      rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    | add x y _ _ h1 h2 =>
      intro w
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, map_add]
    | smul r x _ h =>
      intro w
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h, map_smul]
  exact (halg _ (P.mem_aug j) v).symm

/-- The piece of the module on which exactly the factors of `T` act. -/
def piece (T : Finset (Factors G)) : Submodule (ZMod p) V where
  carrier := {v | (∀ i ∈ T, P.e i v = v) ∧ ∀ i ∉ T, P.e i v = 0}
  add_mem' ha hb := ⟨fun i hi => by rw [map_add, ha.1 i hi, hb.1 i hi],
    fun i hi => by rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ => map_zero _⟩
  smul_mem' r v hv := ⟨fun i hi => by rw [map_smul, hv.1 i hi],
    fun i hi => by rw [map_smul, hv.2 i hi, smul_zero]⟩

/-- Every vector is a sum of vectors of the pieces. -/
theorem iSup_piece (hc : Commuting ρ) : (⨆ T, P.piece T) = ⊤ := by
  classical
  have : Fintype (Factors G) := Fintype.ofFinite _
  let atom : Finset (Factors G) → Finset (Factors G) → Submodule (ZMod p) V := fun s T =>
    { carrier := {v | (∀ i ∈ s, i ∈ T → P.e i v = v) ∧ ∀ i ∈ s, i ∉ T → P.e i v = 0}
      add_mem' := fun ha hb => ⟨fun i hi h => by rw [map_add, ha.1 i hi h, hb.1 i hi h],
        fun i hi h => by rw [map_add, ha.2 i hi h, hb.2 i hi h, add_zero]⟩
      zero_mem' := ⟨fun _ _ _ => map_zero _, fun _ _ _ => map_zero _⟩
      smul_mem' := fun r v hv => ⟨fun i hi h => by rw [map_smul, hv.1 i hi h],
        fun i hi h => by rw [map_smul, hv.2 i hi h, smul_zero]⟩ }
  have key : ∀ s : Finset (Factors G), (⨆ T, atom s T) = ⊤ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine top_le_iff.mp fun v _ => Submodule.mem_iSup_of_mem ∅ ?_
      exact ⟨fun i hi => absurd hi (Finset.notMem_empty i),
        fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j s hj ih =>
      refine top_le_iff.mp (ih ▸ iSup_le fun T v hv => ?_)
      have h1 : P.e j v ∈ atom (insert j s) (insert j T) := by
        constructor
        · intro i hi hiT
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact P.idem i v
          · have hiT' : i ∈ T := (Finset.mem_insert.mp hiT).resolve_left
              fun h => hj (h ▸ his)
            rw [P.comm hc, hv.1 i his hiT']
        · intro i hi hiT
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact absurd (Finset.mem_insert_self _ _) hiT
          · rw [P.comm hc, hv.2 i his fun h => hiT (Finset.mem_insert_of_mem h), map_zero]
      have h2 : v - P.e j v ∈ atom (insert j s) (T.erase j) := by
        constructor
        · intro i hi hiT
          have hne := (Finset.mem_erase.mp hiT).1
          have his := (Finset.mem_insert.mp hi).resolve_left hne
          rw [map_sub, P.comm hc, hv.1 i his (Finset.mem_erase.mp hiT).2]
        · intro i hi hiT
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [map_sub, P.idem, sub_self]
          · have hne : i ≠ j := fun h => hj (h ▸ his)
            have hiT' : i ∉ T := fun h => hiT (Finset.mem_erase.mpr ⟨hne, h⟩)
            rw [map_sub, P.comm hc, hv.2 i his hiT', map_zero, sub_zero]
      have e : v = P.e j v + (v - P.e j v) := (add_sub_cancel _ _).symm
      rw [e]
      exact add_mem (Submodule.mem_iSup_of_mem _ h1) (Submodule.mem_iSup_of_mem _ h2)
  refine top_le_iff.mp ((key Finset.univ) ▸ iSup_le fun T v hv => ?_)
  exact Submodule.mem_iSup_of_mem T
    ⟨fun i hi => hv.1 i (Finset.mem_univ i) hi, fun i hi => hv.2 i (Finset.mem_univ i) hi⟩

theorem equivariant_piece (g : G) {T : Finset (Factors G)} {v : V} (hv : v ∈ P.piece T) :
    ρ g v ∈ P.piece (T.map (act g).toEmbedding) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    change P.e (act g j) (ρ g v) = ρ g v
    rw [← P.equivariant, hv.1 j hj]
  · obtain ⟨j, rfl⟩ := (act g).surjective i
    have hj : j ∉ T := fun h => hi (Finset.mem_map_of_mem _ h)
    rw [← P.equivariant, hv.2 j hj, map_zero]

/-- A vector of a piece that lies in a sum of other pieces is zero. -/
theorem piece_inf_iSup (hc : Commuting ρ) (T : Finset (Factors G))
    (F : Set (Finset (Factors G))) (hT : T ∉ F) {v : V} (hv : v ∈ P.piece T)
    (hF : v ∈ ⨆ S ∈ F, P.piece S) : v = 0 := by
  classical
  by_contra hne
  have : Fintype (Factors G) := Fintype.ofFinite _
  -- an operator that is the identity on the piece of `T` and zero on the others
  have key : ∀ s : Finset (Factors G), ∃ f : V →ₗ[ZMod p] V,
      ∀ (S : Finset (Factors G)), ∀ w ∈ P.piece S,
        f w = if (∀ i ∈ s, (i ∈ S ↔ i ∈ T)) then w else 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨LinearMap.id, fun S w _ => ?_⟩
      rw [if_pos fun i hi => absurd hi (Finset.notMem_empty i)]
      rfl
    | insert j s _ ih =>
      obtain ⟨f, hf⟩ := ih
      let g : V →ₗ[ZMod p] V := if j ∈ T then P.e j else LinearMap.id - P.e j
      refine ⟨g ∘ₗ f, fun S w hw => ?_⟩
      have hg : g w = if (j ∈ S ↔ j ∈ T) then w else 0 := by
        by_cases hjT : j ∈ T
        · by_cases hjS : j ∈ S
          · rw [if_pos (iff_of_true hjS hjT)]
            change (if j ∈ T then P.e j else LinearMap.id - P.e j) w = w
            rw [if_pos hjT]
            exact hw.1 j hjS
          · rw [if_neg fun h => hjS (h.mpr hjT)]
            change (if j ∈ T then P.e j else LinearMap.id - P.e j) w = 0
            rw [if_pos hjT]
            exact hw.2 j hjS
        · by_cases hjS : j ∈ S
          · rw [if_neg fun h => hjT (h.mp hjS)]
            change (if j ∈ T then P.e j else LinearMap.id - P.e j) w = 0
            rw [if_neg hjT, LinearMap.sub_apply, LinearMap.id_apply, hw.1 j hjS, sub_self]
          · rw [if_pos (iff_of_false hjS hjT)]
            change (if j ∈ T then P.e j else LinearMap.id - P.e j) w = w
            rw [if_neg hjT, LinearMap.sub_apply, LinearMap.id_apply, hw.2 j hjS, sub_zero]
      change g (f w) = _
      rw [hf S w hw]
      by_cases h : ∀ i ∈ s, (i ∈ S ↔ i ∈ T)
      · rw [if_pos h, hg]
        exact if_congr ⟨fun hj => Finset.forall_mem_insert _ _ _ |>.mpr ⟨hj, h⟩,
          fun h' => h' j (Finset.mem_insert_self _ _)⟩ rfl rfl
      · rw [if_neg h, map_zero, if_neg fun h' => h fun i hi => h' i (Finset.mem_insert_of_mem hi)]
  obtain ⟨f, hf⟩ := key Finset.univ
  have h1 : f v = v := by
    rw [hf T v hv, if_pos fun _ _ => Iff.rfl]
  have h2 : (⨆ S ∈ F, P.piece S) ≤ LinearMap.ker f := by
    refine iSup₂_le fun S hS w hw => ?_
    rw [LinearMap.mem_ker, hf S w hw, if_neg fun h => hT ?_]
    have : S = T := Finset.ext fun i => h i (Finset.mem_univ i)
    exact this ▸ hS
  exact hne (h1.symm.trans (LinearMap.mem_ker.mp (h2 hF)))

variable (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)

include hirr

/-- The translates of a non-zero invariant part of a piece fill the module. -/
theorem iSup_translates {W : Submodule (ZMod p) V} (hW : W ≠ ⊥) :
    (⨆ g : G, W.map (ρ g)) = ⊤ := by
  have hmul : ∀ (a b : G) (v : V), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]
    rfl
  refine (hirr _ fun h v hv => ?_).resolve_left fun hb => hW ?_
  · have h1 : (⨆ g : G, W.map (ρ g)) ≤ (⨆ g : G, W.map (ρ g)).comap (ρ h) := by
      refine iSup_le fun g => ?_
      rintro _ ⟨w, hw, rfl⟩
      change ρ h (ρ g w) ∈ ⨆ g : G, W.map (ρ g)
      rw [hmul]
      exact Submodule.mem_iSup_of_mem (h * g) (Submodule.mem_map_of_mem hw)
    exact h1 hv
  · refine le_bot_iff.mp fun w hw => ?_
    rw [← hb]
    refine Submodule.mem_iSup_of_mem (1 : G) ⟨w, hw, ?_⟩
    rw [map_one]
    rfl

/-- All non-zero pieces are translates of one another. -/
theorem exists_act_eq (hc : Commuting ρ) {S T : Finset (Factors G)} (hS : P.piece S ≠ ⊥)
    (hT : P.piece T ≠ ⊥) : ∃ g : G, S.map (act g).toEmbedding = T := by
  by_contra hno
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hT
  refine hne (P.piece_inf_iSup hc T (Set.range fun g : G => S.map (act g).toEmbedding)
    (fun ⟨g, hg⟩ => hno ⟨g, hg⟩) hv ?_)
  have h := iSup_translates hirr hS
  have hle : (⨆ g : G, (P.piece S).map (ρ g)) ≤
      ⨆ U ∈ Set.range (fun g : G => S.map (act g).toEmbedding), P.piece U := by
    refine iSup_le fun g => ?_
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem ⟨g, rfl⟩ (P.equivariant_piece g hw))
  exact hle (h ▸ Submodule.mem_top)

/-- A non-zero piece is irreducible under the stabilizer of its set of factors. -/
theorem piece_irreducible (hc : Commuting ρ) {T : Finset (Factors G)}
    {W : Submodule (ZMod p) V} (hWT : W ≤ P.piece T)
    (hW : ∀ g : G, T.map (act g).toEmbedding = T → ∀ w ∈ W, ρ g w ∈ W) (hne : W ≠ ⊥) :
    P.piece T ≤ W := by
  intro v hv
  have h := iSup_translates hirr hne
  have hle : (⨆ g : G, W.map (ρ g)) ≤
      W ⊔ ⨆ U ∈ {U : Finset (Factors G) | U ≠ T}, P.piece U := by
    refine iSup_le fun g => ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases hg : T.map (act g).toEmbedding = T
    · exact Submodule.mem_sup_left (hW g hg w hw)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (show _ ∈ {U : Finset (Factors G) | U ≠ T} from hg)
          (P.equivariant_piece g (hWT hw))))
  have hv' : v ∈ W ⊔ ⨆ U ∈ {U : Finset (Factors G) | U ≠ T}, P.piece U :=
    hle (h ▸ Submodule.mem_top)
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hv'
  have hbT : b ∈ P.piece T := by
    have : b = v - a := by rw [← e, add_sub_cancel_left]
    rw [this]
    exact sub_mem hv (hWT ha)
  have hb0 : b = 0 := P.piece_inf_iSup hc T {U : Finset (Factors G) | U ≠ T}
    (fun h => (show T ≠ T from h) rfl) hbT hb
  rw [← e, hb0, add_zero]
  exact ha

/-- If some element of the derived limit moves a vector, the non-zero pieces have a common number
of active factors, and it is positive. -/
theorem exists_size (hA : IsPhaseA G) (hc : Commuting ρ) [Nontrivial V]
    (hnt : ∃ g ∈ derivedLimit G, ρ g ≠ 1) :
    ∃ t : ℕ, 0 < t ∧ ∀ T, P.piece T ≠ ⊥ → T.card = t := by
  have hex : ∃ T, P.piece T ≠ ⊥ := by
    by_contra h
    have h1 : (⨆ T, P.piece T) = ⊥ :=
      iSup_eq_bot.mpr fun T => not_not.mp fun hn => h ⟨T, hn⟩
    rw [P.iSup_piece hc] at h1
    exact top_ne_bot h1
  obtain ⟨T0, hT0⟩ := hex
  have hsize : ∀ T, P.piece T ≠ ⊥ → T.card = T0.card := by
    intro T hT
    obtain ⟨g, hg⟩ := P.exists_act_eq hirr hc hT0 hT
    rw [← hg, Finset.card_map]
  refine ⟨T0.card, Nat.pos_of_ne_zero fun h0 => ?_, hsize⟩
  have hempty : ∀ T, P.piece T ≠ ⊥ → T = ∅ := fun T hT =>
    Finset.card_eq_zero.mp ((hsize T hT).trans h0)
  have htop : P.piece ∅ = ⊤ := by
    refine top_le_iff.mp ((P.iSup_piece hc) ▸ iSup_le fun T => ?_)
    by_cases h : P.piece T = ⊥
    · rw [h]
      exact bot_le
    · rw [hempty T h]
  have htriv : ∀ i : Factors G, ∀ a ∈ lift i, ρ a = 1 := by
    intro i a ha
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ P.piece ∅ := htop ▸ Submodule.mem_top
    have h1 := P.sub_mem_fixed i v
    rw [hv.2 i (Finset.notMem_empty i), sub_zero] at h1
    exact h1 a ha
  obtain ⟨g, hg, hne⟩ := hnt
  refine hne ?_
  have hle : derivedLimit G ≤ MonoidHom.ker ρ := by
    refine (derivedLimit_le_iSup_lift hA).trans (iSup_le fun i a ha => ?_)
    exact MonoidHom.mem_ker.mpr (htriv i a ha)
  exact MonoidHom.mem_ker.mp (hle hg)

end Projectors

end SupportAux

end CosetCSP
