/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.ActiveSupport
import CosetCSP.Proofs.TerminalBlocks

/-!
# Blocks of active factors for a family of surjections

A finite Phase-A group `H` maps onto a finite Phase-A group `Q` along several surjections, and `V`
is an irreducible `𝔽_p[Q]`-module on which the perfect lifts of distinct factors commute. Each
factor of `Q` comes from exactly one factor of `H` along each surjection. This gives elements of
the group algebra of `H` which act on the module through every surjection at once as projectors
onto the pieces. For a set `Λ` of factors of `H` the surjections along which `Λ` carries a
non-zero piece split into blocks: on a block, acting trivially at one index forces acting trivially
at all of them, among the elements which centralize the factors of `Λ`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace RadicalAux

open PhaseAAux SocleStructureAux LiftAux FactorAux SupportAux

/-! ## Sets of factors -/

section Sets

variable {G : Type} [Group G] [Finite G]

/-- The elements which permute the factors of `T` among themselves. -/
def stab (T : Finset (Factors G)) : Subgroup G where
  carrier := {g | ∀ j, act g j ∈ T ↔ j ∈ T}
  mul_mem' {a b} ha hb j := by
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (ha _).trans (hb j)
  one_mem' j := by rw [map_one, Equiv.Perm.one_apply]
  inv_mem' {a} ha j := by
    have h := ha (act a⁻¹ j)
    have e : act a (act a⁻¹ j) = j := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [e] at h
    exact h.symm

theorem map_eq_of_maps {T : Finset (Factors G)} {g : G} (h : ∀ j ∈ T, act g j ∈ T) :
    T.map (act g).toEmbedding = T :=
  Finset.eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact h i hi) (Finset.card_map _).ge

theorem mem_stab_of_map {T : Finset (Factors G)} {g : G} (h : T.map (act g).toEmbedding = T) :
    g ∈ stab T := fun j => by
  have h1 := Finset.mem_map' (act g).toEmbedding (a := j) (s := T)
  rw [h] at h1
  exact h1

theorem mem_stab_of {T : Finset (Factors G)} {g : G} (h : ∀ j ∈ T, act g j ∈ T) : g ∈ stab T :=
  mem_stab_of_map (map_eq_of_maps h)

/-- The elements which centralize, modulo the solvable radical, every factor of `T`. -/
def cent (T : Finset (Factors G)) : Subgroup G :=
  (⨅ j ∈ T, Subgroup.centralizer
    ((j.1 : Subgroup (G ⧸ solvRadical G)) : Set (G ⧸ solvRadical G))).comap (rad G)

theorem mem_cent {T : Finset (Factors G)} {g : G} :
    g ∈ cent T ↔ ∀ j ∈ T, ∀ z ∈ j.1, z * rad G g = rad G g * z := by
  simp only [cent, Subgroup.mem_comap, Subgroup.mem_iInf, Subgroup.mem_centralizer_iff,
    SetLike.mem_coe]

omit [Finite G] in
theorem comm_mem_iff {g d : G} :
    ⁅g, d⁆ ∈ solvRadical G ↔ rad G d * rad G g = rad G g * rad G d := by
  rw [← QuotientGroup.eq_one_iff]
  change rad G ⁅g, d⁆ = 1 ↔ _
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, eq_comm]

theorem mem_cent_iff {T : Finset (Factors G)} {g : G} :
    g ∈ cent T ↔ ∀ j ∈ T, ∀ d ∈ lift j, ⁅g, d⁆ ∈ solvRadical G := by
  rw [mem_cent]
  refine forall₂_congr fun j _ => ⟨fun h d hd => comm_mem_iff.mpr (h _ (lift_le_comap j hd)),
    fun h z hz => ?_⟩
  rw [← map_lift j] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  exact comm_mem_iff.mp (h d hd)

theorem act_of_mem_cent {T : Finset (Factors G)} {g : G} (hg : g ∈ cent T) {j : Factors G}
    (hj : j ∈ T) : act g j = j := by
  have h := mem_cent.mp hg j hj
  have e : ∀ z ∈ j.1, rad G g * z * (rad G g)⁻¹ = z := fun z hz => by
    rw [← h z hz, mul_inv_cancel_right]
  refine Subtype.ext ?_
  rw [act_val]
  refine le_antisymm ?_ fun z hz => ⟨z, hz, e z hz⟩
  rintro _ ⟨z, hz, rfl⟩
  change rad G g * z * (rad G g)⁻¹ ∈ j.1
  rw [e z hz]
  exact hz

theorem cent_le_stab (T : Finset (Factors G)) : cent T ≤ stab T := fun _ hg =>
  mem_stab_of fun j hj => by rwa [act_of_mem_cent hg hj]

theorem lift_le_stab (k : Factors G) (T : Finset (Factors G)) : lift k ≤ stab T := fun _ ha j => by
  rw [act_of_mem_lift ha]

/-- Conjugation carries the centralizer of a set of factors into that of its translate. -/
theorem cent_conj {T T' : Finset (Factors G)} {g h : G} (hg : ∀ j ∈ T', act g⁻¹ j ∈ T)
    (hh : h ∈ cent T) : g * h * g⁻¹ ∈ cent T' := by
  refine mem_cent_iff.mpr fun j hj d hd => ?_
  have hd' : g⁻¹ * d * g ∈ lift (act g⁻¹ j) := by
    rw [← conj_lift]
    refine ⟨d, hd, ?_⟩
    change g⁻¹ * d * g⁻¹⁻¹ = g⁻¹ * d * g
    rw [inv_inv]
  have h1 := mem_cent_iff.mp hh _ (hg j hj) _ hd'
  have e : ⁅g * h * g⁻¹, d⁆ = g * ⁅h, g⁻¹ * d * g⁆ * g⁻¹ := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [e]
  exact (inferInstance : (solvRadical G).Normal).conj_mem _ h1 g

instance cent_normal (T : Finset (Factors G)) : ((cent T).subgroupOf (stab T)).Normal :=
  ⟨fun _ hh g => cent_conj (fun j hj => ((inv_mem g.2 :) j).mpr hj) hh⟩

theorem comm_mem_cent {T : Finset (Factors G)} {a v : G} (ha : a ∈ stab T) (hv : v ∈ cent T) :
    ⁅a, v⁆ ∈ cent T := by
  rw [commutatorElement_def]
  exact mul_mem (cent_conj (fun j hj => ((inv_mem ha :) j).mpr hj) hv) (inv_mem hv)

theorem comm_mem_lift_right {T : Finset (Factors G)} {a v : G} {j : Factors G} (hj : j ∈ T)
    (ha : a ∈ lift j) (hv : v ∈ cent T) : ⁅a, v⁆ ∈ lift j := by
  have e : ⁅a, v⁆ = a * (v * a⁻¹ * v⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact mul_mem ha (conj_mem_lift (act_of_mem_cent hv hj) (inv_mem ha))

theorem comm_mem_lift_left {a v : G} {j k : Factors G} (ha : a ∈ lift k) (hv : v ∈ lift j) :
    ⁅a, v⁆ ∈ lift j := by
  rw [commutatorElement_def]
  exact mul_mem (conj_mem_lift (act_of_mem_lift ha j) hv) (inv_mem hv)

/-- In a group with trivial solvable radical an element of the socle which centralizes the factors
of `T` lies in the product of the other factors. -/
theorem socle_mem_iSup_compl {G0 : Type} [Group G0] [Finite G0] (hG : solvRadical G0 = ⊥)
    (T : Set (socleFactors G0)) {s : G0} (hs : s ∈ socle G0)
    (hcom : ∀ i ∈ T, ∀ z ∈ i.1, z * s = s * z) :
    s ∈ ⨆ k ∈ Tᶜ, (k.1 : Subgroup G0) := by
  have hpair : ∀ i k : socleFactors G0, i ≠ k → ∀ x ∈ i.1, ∀ y ∈ k.1, x * y = y * x := by
    intro i k hik x hx y hy
    have hc := part_commute hG hik ⟨x, i.2.1 hx⟩ ⟨y, k.2.1 hy⟩ hx hy
    exact congrArg Subtype.val hc.eq
  obtain ⟨A, hAle, hAsup⟩ : ∃ A : Subgroup G0, (∀ i ∈ T, (i.1 : Subgroup G0) ≤ A) ∧
      ∀ C : Subgroup G0, (∀ i ∈ T, (i.1 : Subgroup G0) ≤ C) → A ≤ C :=
    ⟨⨆ i : T, (i.1.1 : Subgroup G0),
      fun i hi => le_iSup (fun i : T => (i.1.1 : Subgroup G0)) ⟨i, hi⟩,
      fun _ h => iSup_le fun i => h i.1 i.2⟩
  obtain ⟨B, hBle, hBsup, hBeq⟩ : ∃ B : Subgroup G0,
      (∀ k ∈ Tᶜ, (k.1 : Subgroup G0) ≤ B) ∧
      (∀ C : Subgroup G0, (∀ k ∈ Tᶜ, (k.1 : Subgroup G0) ≤ C) → B ≤ C) ∧
      B = ⨆ k ∈ Tᶜ, (k.1 : Subgroup G0) :=
    ⟨_, fun k hk => le_iSup₂ (f := fun (k : socleFactors G0) (_ : k ∈ Tᶜ) =>
        (k.1 : Subgroup G0)) k hk,
      fun _ h => iSup₂_le h, rfl⟩
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    have h1 : B ≤ Subgroup.centralizer (A : Set G0) := by
      refine hBsup _ fun k hk y hy => Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
      have h2 : A ≤ Subgroup.centralizer {y} := by
        refine hAsup _ fun i hi x hx => Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
        rw [Set.mem_singleton_iff.mp hz]
        exact (hpair i k (fun e => hk (e ▸ hi)) x hx y hy).symm
      exact (Subgroup.mem_centralizer_iff.mp (h2 hx) y rfl).symm
    exact Subgroup.mem_centralizer_iff.mp (h1 hb) a ha
  have hsup : socle G0 ≤ A ⊔ B := by
    refine (socle_le_iSup_factors hG).trans (iSup_le fun i => ?_)
    by_cases hi : i ∈ T
    · exact (hAle i hi).trans le_sup_left
    · exact (hBle i hi).trans le_sup_right
  rw [← hBeq]
  let S : Subgroup G0 :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        refine ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, ?_⟩
        rw [mul_assoc, ← mul_assoc c, hAB c hc b hb, mul_assoc, mul_assoc]
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_mul _⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, ?_⟩
        rw [mul_inv_rev]
        exact hAB _ (inv_mem ha) _ (inv_mem hb) }
  have hS : A ⊔ B ≤ S := sup_le (fun a ha => ⟨a, ha, 1, one_mem _, mul_one _⟩)
    fun b hb => ⟨1, one_mem _, b, hb, one_mul _⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hS (hsup hs)
  have ha1 : a = 1 := by
    refine eq_one_of_centralizes hG a fun x hx => ?_
    have h1 : socle G0 ≤ Subgroup.centralizer {a} := by
      refine (socle_le_iSup_factors hG).trans (iSup_le fun i z hz =>
        Subgroup.mem_centralizer_iff.mpr fun y hy => ?_)
      rw [Set.mem_singleton_iff.mp hy]
      by_cases hi : i ∈ T
      · have h2 : z * (a * b) = a * b * z := hcom i hi z hz
        have h3 : z * b = b * z := hAB z (hAle i hi hz) b hb
        have h4 : z * a * b = a * z * b := by
          rw [mul_assoc, h2, mul_assoc, ← h3, ← mul_assoc]
        exact (mul_right_cancel h4).symm
      · exact hAB a ha z (hBle i hi hz)
    exact (Subgroup.mem_centralizer_iff.mp (h1 hx) a rfl).symm
  rw [ha1, one_mul]
  exact hb

end Sets

/-! ## The action on a piece -/

section Piece

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Finite Q] {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] [Finite V] {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ)

theorem piece_stab {T : Finset (Factors Q)} {q : Q} (hq : q ∈ stab T) {v : V}
    (hv : v ∈ P.piece T) : ρ q v ∈ P.piece T := by
  have e : T.map (act q).toEmbedding = T := map_eq_of_maps fun j hj => (hq j).mpr hj
  have h := P.equivariant_piece q hv
  rwa [e] at h

/-- The action of the stabilizer of `T` on the piece of `T`. -/
def pieceRep (T : Finset (Factors Q)) : Representation (ZMod p) (stab T) (P.piece T) where
  toFun q := (ρ q.1).restrict fun _ hv => piece_stab P q.2 hv
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ρ ((1 : stab T) : Q) v.1 = v.1
    rw [OneMemClass.coe_one, map_one]
    rfl
  map_mul' a b := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ρ ((a * b : stab T) : Q) v.1 = ρ a.1 (ρ b.1 v.1)
    rw [MulMemClass.coe_mul, map_mul]
    rfl

theorem pieceRep_irreducible (hc : Projectors.Commuting ρ)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : Finset (Factors Q)) (W : Submodule (ZMod p) (P.piece T))
    (hW : ∀ q, ∀ w ∈ W, pieceRep P T q w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hne : W.map (P.piece T).subtype ≠ ⊥ := fun e =>
    h (Submodule.map_injective_of_injective (P.piece T).injective_subtype
      (by rw [Submodule.map_bot]; exact e))
  have h1 := P.piece_irreducible hirr hc (Submodule.map_subtype_le (P.piece T) W)
    (fun g hg w hw => by
      obtain ⟨w0, hw0, rfl⟩ := hw
      exact ⟨_, hW ⟨g, mem_stab_of_map hg⟩ w0 hw0, rfl⟩) hne
  refine top_le_iff.mp fun v _ => ?_
  obtain ⟨w, hw, e⟩ := h1 v.2
  have : w = v := Subtype.ext e
  exact this ▸ hw

/-- The group through which the centralizer of the factors of `T` acts on the piece of `T`. -/
def centImage (T : Finset (Factors Q)) : Subgroup (Module.End (ZMod p) (P.piece T))ˣ :=
  ((pieceRep P T).toHomUnits.comp (Subgroup.inclusion (cent_le_stab T))).range

/-- The perfect core of the centralizer of the factors of `T` acts trivially on the piece. -/
theorem fix_of_derived (hQ : IsPhaseA Q) (T : Finset (Factors Q)) {q : Q}
    (hq : q ∈ (derivedLimit (cent T)).map (cent T).subtype) {v : V} (hv : v ∈ P.piece T) :
    ρ q v = v := by
  set D : Subgroup Q := (derivedLimit (cent T)).map (cent T).subtype with hD
  have hperf : ⁅D, D⁆ = D := map_perfect (derivedLimit_perfect _) _
  have hDc : D ≤ cent T := Subgroup.map_subtype_le _
  have hDQ : D ≤ derivedLimit Q := perfect_le_derivedLimit hperf
  have h1 : D ≤ (⨆ k ∈ (T : Set (Factors Q))ᶜ,
      (k.1 : Subgroup (Q ⧸ solvRadical Q))).comap (rad Q) := fun d hd =>
    socle_mem_iSup_compl (solvRadical_quotient_eq_bot Q) (T : Set (Factors Q))
      (derivedLimit_le_socleLift hQ (hDQ hd)) fun i hi z hz => mem_cent.mp (hDc hd) i hi z hz
  have h2 := perfect_le_iSup_lift ((T : Set (Factors Q))ᶜ) hperf h1
  let F : Subgroup Q :=
    { carrier := {g | ∀ w ∈ P.piece T, ρ g w = w}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [map_mul, Module.End.mul_apply, hb w hw, ha w hw]
      one_mem' := fun w _ => by rw [map_one, Module.End.one_apply]
      inv_mem' := fun {a} ha w hw => by
        conv_lhs => rw [← ha w hw]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have h3 : (⨆ k ∈ (T : Set (Factors Q))ᶜ, lift k) ≤ F := by
    refine iSup₂_le fun k hk a ha w hw => ?_
    have h4 := P.sub_mem_fixed k w
    rw [hw.2 k hk, sub_zero] at h4
    exact h4 a ha
  exact h3 (h2 hq) v hv

theorem centImage_solvable (hQ : IsPhaseA Q) (T : Finset (Factors Q)) :
    Group.IsSolvable (centImage P T) := by
  set f := (pieceRep P T).toHomUnits.comp (Subgroup.inclusion (cent_le_stab T)) with hf
  have hker : derivedLimit (cent T) ≤ f.rangeRestrict.ker := by
    intro c hc
    refine MonoidHom.mem_ker.mpr (Subtype.ext (Units.ext (LinearMap.ext fun v => Subtype.ext ?_)))
    change ρ c.1 v.1 = v.1
    exact fix_of_derived P hQ T ⟨c, hc, rfl⟩ v.2
  have hs := (text_derivedLimit_proved (cent T)).1
  exact Group.isSolvable_of_surjective
    (f := QuotientGroup.lift (derivedLimit (cent T)) f.rangeRestrict hker) fun y => by
      obtain ⟨c, hc⟩ := f.rangeRestrict_surjective y
      exact ⟨QuotientGroup.mk c, hc⟩

/-- Conjugation of endomorphisms along a linear equivalence. -/
def conjMul {M N : Type*} [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup N]
    [Module (ZMod p) N] (L : M ≃ₗ[ZMod p] N) :
    Module.End (ZMod p) M ≃* Module.End (ZMod p) N where
  toFun f := L.toLinearMap ∘ₗ f ∘ₗ L.symm.toLinearMap
  invFun g := L.symm.toLinearMap ∘ₗ g ∘ₗ L.toLinearMap
  left_inv f := LinearMap.ext fun v => by simp
  right_inv g := LinearMap.ext fun v => by simp
  map_mul' f g := LinearMap.ext fun v => by simp [Module.End.mul_apply]

/-- Translates of a set of factors have isomorphic images of their centralizers. -/
theorem centImage_conj {T T' : Finset (Factors Q)} (q : Q)
    (hq : T.map (act q).toEmbedding = T') : Nonempty (centImage P T ≃* centImage P T') := by
  have hfwd : ∀ j ∈ T, act q j ∈ T' := fun j hj => hq ▸ Finset.mem_map_of_mem _ hj
  have hback : ∀ j ∈ T', act q⁻¹ j ∈ T := by
    intro j hj
    rw [← hq] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    change act q⁻¹ (act q i) ∈ T
    rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have h1 : ∀ v ∈ P.piece T, ρ q v ∈ P.piece T' := fun v hv => hq ▸ P.equivariant_piece q hv
  have h2 : ∀ v ∈ P.piece T', ρ q⁻¹ v ∈ P.piece T := by
    intro v hv
    have e : T'.map (act q⁻¹).toEmbedding = T :=
      Finset.eq_of_subset_of_card_le (fun j hj => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact hback i hi) (by rw [Finset.card_map, ← hq, Finset.card_map])
    exact e ▸ P.equivariant_piece q⁻¹ hv
  have hinv : ∀ (a b : Q), a * b = 1 → ∀ v : V, ρ a (ρ b v) = v := fun a b hab v => by
    rw [← Module.End.mul_apply, ← map_mul, hab, map_one, Module.End.one_apply]
  let L : P.piece T ≃ₗ[ZMod p] P.piece T' :=
    { toFun := fun v => ⟨ρ q v.1, h1 v.1 v.2⟩
      invFun := fun v => ⟨ρ q⁻¹ v.1, h2 v.1 v.2⟩
      map_add' := fun a b => Subtype.ext (map_add (ρ q) a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul (ρ q) r a.1)
      left_inv := fun v => Subtype.ext (hinv _ _ (inv_mul_cancel q) v.1)
      right_inv := fun v => Subtype.ext (hinv _ _ (mul_inv_cancel q) v.1) }
  let E := Units.mapEquiv (conjMul L)
  have hE : ∀ (c : cent T) (d : cent T'), d.1 = q * c.1 * q⁻¹ →
      E ((pieceRep P T).toHomUnits (Subgroup.inclusion (cent_le_stab T) c)) =
        (pieceRep P T').toHomUnits (Subgroup.inclusion (cent_le_stab T') d) := by
    intro c d hd
    refine Units.ext (LinearMap.ext fun v => Subtype.ext ?_)
    change ρ q (ρ c.1 (ρ q⁻¹ v.1)) = ρ d.1 v.1
    rw [hd, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  have hmap : (centImage P T).map E.toMonoidHom = centImage P T' := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      have hd : q * c.1 * q⁻¹ ∈ cent T' := cent_conj hback c.2
      exact ⟨⟨_, hd⟩, (hE c ⟨_, hd⟩ rfl).symm⟩
    · rintro _ ⟨d, rfl⟩
      have hc : q⁻¹ * d.1 * q ∈ cent T := by
        have := cent_conj (g := q⁻¹) (T := T') (T' := T)
          (fun j hj => by rw [inv_inv]; exact hfwd j hj) d.2
        rwa [inv_inv] at this
      refine ⟨_, ⟨⟨_, hc⟩, rfl⟩, hE ⟨_, hc⟩ d ?_⟩
      change d.1 = q * (q⁻¹ * d.1 * q) * q⁻¹
      group
  exact ⟨(E.subgroupMap (centImage P T)).trans (MulEquiv.subgroupCongr hmap)⟩

end Piece

/-! ## A family of surjections -/

/-- A family of surjections between finite groups with a Phase-A source. -/
structure Family (H Q X : Type) [Group H] [Group Q] where
  phaseA : IsPhaseA H
  map : X → H →* Q
  surj : ∀ x, Function.Surjective (map x)

namespace Family

variable {H Q X : Type} [Group H] [Finite H] [Group Q] [Finite Q] (F : Family H Q X)

/-- The factor of `H` which maps onto the factor `i` of `Q` at the index `x`. -/
noncomputable def tau (x : X) (i : Factors Q) : Factors H :=
  (exists_map_lift (F.map x) (F.surj x) F.phaseA i).choose

theorem map_tau (x : X) (i : Factors Q) : (lift (F.tau x i)).map (F.map x) = lift i :=
  (exists_map_lift (F.map x) (F.surj x) F.phaseA i).choose_spec

theorem eq_tau {x : X} {j : Factors H} {i : Factors Q} (h : (lift j).map (F.map x) = lift i) :
    j = F.tau x i :=
  map_lift_inj (F.map x) (F.surj x) F.phaseA h (F.map_tau x i)

theorem tau_injective (x : X) : Function.Injective (F.tau x) := fun i k h => by
  have e : lift i = lift k := by rw [← F.map_tau x i, ← F.map_tau x k, h]
  refine Subtype.ext ?_
  rw [← map_lift i, ← map_lift k, e]

theorem map_eq_bot {x : X} {j : Factors H} (h : ∀ i, F.tau x i ≠ j) :
    (lift j).map (F.map x) = ⊥ := by
  rcases map_lift_dichotomy (F.map x) (F.surj x) F.phaseA j with h0 | ⟨i, hi, -⟩
  · exact h0
  · exact absurd (F.eq_tau hi).symm (h i)

theorem act_tau (x : X) (g : H) (i : Factors Q) :
    act g (F.tau x i) = F.tau x (act (F.map x g) i) := by
  refine F.eq_tau ?_
  have e : (F.map x).comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (F.map x g)).toMonoidHom.comp (F.map x) := by
    ext h
    simp [MulAut.conj_apply]
  rw [← conj_lift g, Subgroup.map_map, e, ← Subgroup.map_map, F.map_tau, conj_lift]

/-- The factors of `Q` which come from factors in `Λ` at the index `x`. -/
noncomputable def back (x : X) (Λ : Finset (Factors H)) : Finset (Factors Q) :=
  Λ.preimage (F.tau x) (F.tau_injective x).injOn

theorem mem_back {x : X} {Λ : Finset (Factors H)} {i : Factors Q} :
    i ∈ F.back x Λ ↔ F.tau x i ∈ Λ :=
  Finset.mem_preimage

/-- Every factor in `Λ` maps onto a factor of `Q` at the index `x`. -/
def Full (x : X) (Λ : Finset (Factors H)) : Prop := ∀ j ∈ Λ, ∃ i, F.tau x i = j

theorem full_of_card {x : X} {Λ : Finset (Factors H)} (h : (F.back x Λ).card = Λ.card) :
    F.Full x Λ := by
  have hsub : (F.back x Λ).map ⟨F.tau x, F.tau_injective x⟩ ⊆ Λ := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact F.mem_back.mp hi
  have e := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, h])
  intro j hj
  rw [← e] at hj
  obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hj
  exact ⟨i, hi⟩

theorem map_stab {x : X} {Λ : Finset (Factors H)} (hf : F.Full x Λ) :
    (stab Λ).map (F.map x) = stab (F.back x Λ) := by
  refine le_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨g, hg, rfl⟩ i
    rw [F.mem_back, F.mem_back, ← F.act_tau]
    exact hg _
  · obtain ⟨g, rfl⟩ := F.surj x q
    refine ⟨g, mem_stab_of fun j hj => ?_, rfl⟩
    obtain ⟨i, rfl⟩ := hf j hj
    rw [F.act_tau]
    exact F.mem_back.mp ((hq i).mpr (F.mem_back.mpr hj))

/-- At an index where `Λ` is full, an element centralizes `Λ` if its image centralizes the
corresponding factors. -/
theorem comap_cent {x : X} {Λ : Finset (Factors H)} (hf : F.Full x Λ) :
    (cent (F.back x Λ)).comap (F.map x) ≤ cent Λ := by
  intro h hh
  refine mem_cent_iff.mpr fun j hj d hd => ?_
  obtain ⟨i, rfl⟩ := hf j hj
  have hi : i ∈ F.back x Λ := F.mem_back.mpr hj
  have hfix : act h (F.tau x i) = F.tau x i := by
    rw [F.act_tau, act_of_mem_cent hh hi]
  set W : Subgroup H := lift (F.tau x i) ⊓ (solvRadical Q).comap (F.map x) with hW
  have hn : ∀ a ∈ lift (F.tau x i), ∀ w ∈ W, a * w * a⁻¹ ∈ W := by
    intro a ha w hw
    obtain ⟨hw1, hw2⟩ := Subgroup.mem_inf.mp hw
    refine Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem ha hw1) (inv_mem ha), ?_⟩
    change F.map x (a * w * a⁻¹) ∈ solvRadical Q
    rw [map_mul, map_mul, map_inv]
    exact (inferInstance : (solvRadical Q).Normal).conj_mem _ hw2 _
  rcases lift_le_or_le_radical (F.tau x i) (W := W) inf_le_left hn with h1 | h1
  · have h2 : lift i ≤ solvRadical Q := by
      rw [← F.map_tau x i]
      exact Subgroup.map_le_iff_le_comap.mpr (h1.trans inf_le_right)
    have := (text_solvRadical_proved Q).1
    have : Group.IsSolvable (lift i) :=
      solvable_of_solvable_injective (f := Subgroup.inclusion h2)
        (Subgroup.inclusion_injective h2)
    exact absurd (eq_bot_of_perfect_solvable (lift_perfect i)) (lift_ne_bot i)
  · refine h1 (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · have e : ⁅h, d⁆ = h * d * h⁻¹ * d⁻¹ := commutatorElement_def _ _
      rw [e]
      exact mul_mem (conj_mem_lift hfix hd) (inv_mem hd)
    · change F.map x ⁅h, d⁆ ∈ solvRadical Q
      rw [map_commutatorElement]
      refine mem_cent_iff.mp hh i hi _ ?_
      rw [← F.map_tau x i]
      exact Subgroup.mem_map_of_mem _ hd

theorem map_cent {x : X} {Λ : Finset (Factors H)} (hf : F.Full x Λ) :
    (cent Λ).map (F.map x) = cent (F.back x Λ) := by
  refine le_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨h, hh, rfl⟩
    refine mem_cent_iff.mpr fun i hi d hd => ?_
    rw [← F.map_tau x i] at hd
    obtain ⟨d0, hd0, rfl⟩ := hd
    rw [← map_commutatorElement]
    exact solvRadical_map_le (F.map x) (F.surj x) (Subgroup.mem_map_of_mem _
      (mem_cent_iff.mp hh _ (F.mem_back.mp hi) _ hd0))
  · obtain ⟨h, rfl⟩ := F.surj x q
    exact ⟨h, F.comap_cent hf hq, rfl⟩

/-- An element which lies in all the lifts of `Λ` acts trivially on every piece of the same size
other than the one belonging to `Λ`. -/
theorem off_support {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ) {Λ : Finset (Factors H)}
    {u : H}
    (hu : ∀ j ∈ Λ, u ∈ lift j) (x : X) {S : Finset (Factors Q)} (hS : S.card = Λ.card)
    (hne : F.back x Λ ≠ S) {v : V} (hv : v ∈ P.piece S) : ρ (F.map x u) v = v := by
  have hex : ∃ j ∈ Λ, ∀ i ∈ S, F.tau x i ≠ j := by
    by_contra hno
    have hsub : Λ ⊆ S.map ⟨F.tau x, F.tau_injective x⟩ := fun j hj => by
      by_contra h
      exact hno ⟨j, hj, fun i hi e => h (Finset.mem_map.mpr ⟨i, hi, e⟩)⟩
    have e := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hS])
    refine hne (Finset.ext fun i => ?_)
    rw [F.mem_back, e]
    exact Finset.mem_map' ⟨F.tau x, F.tau_injective x⟩
  obtain ⟨j, hj, hnot⟩ := hex
  by_cases h : ∃ i, F.tau x i = j
  · obtain ⟨i, rfl⟩ := h
    have hi : i ∉ S := fun hi => hnot i hi rfl
    have h1 : F.map x u ∈ lift i := by
      rw [← F.map_tau x i]
      exact Subgroup.mem_map_of_mem _ (hu _ hj)
    have h2 := P.sub_mem_fixed i v
    rw [hv.2 i hi, sub_zero] at h2
    exact h2 _ h1
  · have h1 : F.map x u ∈ (lift j).map (F.map x) := Subgroup.mem_map_of_mem _ (hu j hj)
    rw [F.map_eq_bot fun i e => h ⟨i, e⟩, Subgroup.mem_bot] at h1
    rw [h1, map_one, Module.End.one_apply]

/-! ## The elements of the group algebra -/

section Algebra

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ)

omit [Finite V] in
theorem asAlgebraHom_comp {G G' : Type*} [Group G] [Group G']
    (τ : Representation (ZMod p) G' V) (f : G →* G') (a : MonoidAlgebra (ZMod p) G) :
    Representation.asAlgebraHom (τ.comp f) a =
      τ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) f a) := by
  refine MonoidAlgebra.induction_on (motive := fun a => Representation.asAlgebraHom (τ.comp f) a =
    τ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) f a)) a (fun g => ?_)
    (fun a b ha hb => ?_) (fun r a ha => ?_)
  · have e : MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) f (MonoidAlgebra.of (ZMod p) G g) =
        MonoidAlgebra.of (ZMod p) G' (f g) := by
      simp [MonoidAlgebra.of_apply]
    rw [e, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    rfl
  · simp only [map_add, ha, hb]
  · simp only [map_smul, ha]

/-- Every element of the augmentation ideal of a lift of `Q` comes from the corresponding lift of
`H`. -/
theorem exists_liftAug (x : X) (j : Factors H) :
    ∃ a ∈ aug p (lift j), ∀ i, F.tau x i = j →
      MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (F.map x) a = P.c i := by
  by_cases h : ∃ i, F.tau x i = j
  · obtain ⟨i, hi⟩ := h
    have hle : aug p (lift i) ≤ (aug p (lift j)).map
        (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (F.map x)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      rw [← F.map_tau x i, hi] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      refine ⟨MonoidAlgebra.of (ZMod p) H g - 1, Submodule.subset_span ⟨g, hg, rfl⟩, ?_⟩
      change MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (F.map x)
        (MonoidAlgebra.of (ZMod p) H g - 1) = _
      rw [map_sub, map_one]
      congr 1
      simp [MonoidAlgebra.of_apply]
    obtain ⟨a, ha, e⟩ := hle (P.mem_aug i)
    refine ⟨a, ha, fun k hk => ?_⟩
    have : k = i := F.tau_injective x (hk.trans hi.symm)
    rw [this]
    exact e
  · exact ⟨0, zero_mem _, fun i hi => absurd ⟨i, hi⟩ h⟩

/-- The chosen preimage of the projector. -/
noncomputable def liftAug (x : X) (j : Factors H) : MonoidAlgebra (ZMod p) H :=
  (F.exists_liftAug P x j).choose

variable [Fintype X]

/-- The element of the augmentation ideal of the lift `j` which acts at every index as the
projector of the corresponding factor. -/
noncomputable def omega (j : Factors H) : MonoidAlgebra (ZMod p) H :=
  1 - (Finset.univ.toList.map fun x : X => 1 - F.liftAug P x j).prod

theorem omega_mem (j : Factors H) : F.omega P j ∈ aug p (lift j) := by
  have key : ∀ l : List X, 1 - (l.map fun x => 1 - F.liftAug P x j).prod ∈ aug p (lift j) := by
    intro l
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, sub_self]
      exact zero_mem _
    | cons x l ih =>
      have ha : F.liftAug P x j ∈ aug p (lift j) := (F.exists_liftAug P x j).choose_spec.1
      rw [List.map_cons, List.prod_cons]
      set a := F.liftAug P x j
      set b := (l.map fun x => 1 - F.liftAug P x j).prod
      have e : 1 - (1 - a) * b = (1 - b) + (a - a * (1 - b)) := by
        rw [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [e]
      exact add_mem ih (sub_mem ha (aug_mul p ha ih))
  exact key _

theorem prod_absorb {M : Type*} [Monoid M] (z : M) (hz : z * z = z) (L : List M)
    (h : ∀ f ∈ L, f * z = z ∧ z * f = z) (hm : z ∈ L) : L.prod = z := by
  have hleft : ∀ L : List M, (∀ f ∈ L, z * f = z) → z * L.prod = z := by
    intro L
    induction L with
    | nil => intro _; rw [List.prod_nil, mul_one]
    | cons f L ih =>
      intro h
      rw [List.prod_cons, ← mul_assoc, h f List.mem_cons_self,
        ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
  induction L with
  | nil => exact absurd hm List.not_mem_nil
  | cons f L ih =>
    rw [List.prod_cons]
    have h' : ∀ g ∈ L, g * z = z ∧ z * g = z := fun g hg => h g (List.mem_cons_of_mem _ hg)
    by_cases hz' : z ∈ L
    · rw [ih h' hz']
      exact (h f List.mem_cons_self).1
    · have : z = f := (List.mem_cons.mp hm).resolve_right hz'
      rw [← this]
      exact hleft L fun g hg => (h' g hg).2

open scoped Classical in
theorem omega_apply (y : X) (j : Factors H) {S : Finset (Factors Q)} {v : V}
    (hv : v ∈ P.piece S) :
    Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omega P j) v =
      if ∃ i ∈ S, F.tau y i = j then v else 0 := by
  set φ := Representation.asAlgebraHom (ρ.comp (F.map y)) with hφ
  have hω : φ (F.omega P j) =
      1 - (Finset.univ.toList.map fun x : X => 1 - φ (F.liftAug P x j)).prod := by
    rw [omega, map_sub, map_one, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun x _ => ?_
    change φ (1 - F.liftAug P x j) = _
    rw [map_sub, map_one]
  have haug : ∀ x, F.liftAug P x j ∈ aug p (lift j) := fun x =>
    (F.exists_liftAug P x j).choose_spec.1
  by_cases h : ∃ i, F.tau y i = j
  · obtain ⟨i, hi⟩ := h
    have hb : ∀ x, MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (F.map y)
        (F.liftAug P x j) ∈ aug p (lift i) := by
      intro x
      have key : ∀ a ∈ aug p (lift j),
          MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (F.map y) a ∈ aug p (lift i) := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨g, hg, rfl⟩ := ha
          have h1 : F.map y g ∈ lift i := by
            rw [← F.map_tau y i, hi]
            exact Subgroup.mem_map_of_mem _ hg
          refine Submodule.subset_span ⟨_, h1, ?_⟩
          rw [map_sub, map_one]
          congr 1
          simp [MonoidAlgebra.of_apply]
        | zero => rw [map_zero]; exact zero_mem _
        | add a b _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
        | smul r a _ h1 => rw [map_smul]; exact Submodule.smul_mem _ r h1
      exact key _ (haug x)
    set e : Module.End (ZMod p) V := P.e i with he
    have heb : ∀ x, e * φ (F.liftAug P x j) = φ (F.liftAug P x j) := by
      intro x
      refine LinearMap.ext fun w => ?_
      rw [Module.End.mul_apply, hφ, asAlgebraHom_comp]
      exact P.e_aug i (hb x) w
    have hbe : ∀ x, φ (F.liftAug P x j) * e = φ (F.liftAug P x j) := by
      intro x
      refine LinearMap.ext fun w => ?_
      rw [Module.End.mul_apply, hφ, asAlgebraHom_comp]
      exact P.aug_e i (hb x) w
    have hee : e * e = e := LinearMap.ext fun w => P.idem i w
    have hy : φ (F.liftAug P y j) = e := by
      rw [hφ, asAlgebraHom_comp, liftAug, (F.exists_liftAug P y j).choose_spec.2 i hi]
    have hz : (1 - e) * (1 - e) = 1 - e := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hee]
      abel
    have hprod : (Finset.univ.toList.map fun x : X => 1 - φ (F.liftAug P x j)).prod = 1 - e := by
      refine prod_absorb (1 - e) hz _ (fun f hf => ?_) ?_
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hf
        constructor
        · rw [mul_sub, mul_one, sub_mul, one_mul, hbe]
          abel
        · rw [mul_sub, mul_one, sub_mul, one_mul, heb]
          abel
      · exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), by rw [hy]⟩
    rw [hω, hprod, sub_sub_cancel]
    by_cases hiS : i ∈ S
    · rw [if_pos ⟨i, hiS, hi⟩]
      exact hv.1 i hiS
    · rw [if_neg]
      · exact hv.2 i hiS
      rintro ⟨k, hk, e⟩
      exact hiS (F.tau_injective y (e.trans hi.symm) ▸ hk)
  · have h0 : ∀ x, φ (F.liftAug P x j) = 0 := by
      intro x
      refine LinearMap.ext fun w => ?_
      refine aug_apply_fixed p (ρ.comp (F.map y)) (haug x) fun g hg => ?_
      have h1 : F.map y g ∈ (lift j).map (F.map y) := Subgroup.mem_map_of_mem _ hg
      rw [F.map_eq_bot fun i e => h ⟨i, e⟩, Subgroup.mem_bot] at h1
      change ρ (F.map y g) w = w
      rw [h1, map_one, Module.End.one_apply]
    have hprod : (Finset.univ.toList.map fun x : X => 1 - φ (F.liftAug P x j)).prod = 1 := by
      refine List.prod_eq_one fun f hf => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hf
      rw [h0, sub_zero]
    rw [hω, hprod, sub_self, if_neg fun ⟨i, _, e⟩ => h ⟨i, e⟩]
    rfl

/-- The product of the elements of the factors in `Λ`. -/
noncomputable def omegaSet (Λ : Finset (Factors H)) : MonoidAlgebra (ZMod p) H :=
  (Λ.toList.map (F.omega P)).prod

open scoped Classical in
theorem omegaList_apply (y : X) {S : Finset (Factors Q)} {v : V} (hv : v ∈ P.piece S)
    (l : List (Factors H)) :
    Representation.asAlgebraHom (ρ.comp (F.map y)) (l.map (F.omega P)).prod v =
      if ∀ j ∈ l, ∃ i ∈ S, F.tau y i = j then v else 0 := by
  induction l with
  | nil =>
    rw [if_pos fun j hj => absurd hj List.not_mem_nil, List.map_nil, List.prod_nil, map_one,
      Module.End.one_apply]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
    by_cases h : ∀ k ∈ l, ∃ i ∈ S, F.tau y i = k
    · rw [if_pos h, F.omega_apply P y j hv]
      exact if_congr ⟨fun hj => List.forall_mem_cons.mpr ⟨hj, h⟩,
        fun h' => (List.forall_mem_cons.mp h').1⟩ rfl rfl
    · rw [if_neg h, map_zero, if_neg fun h' => h (List.forall_mem_cons.mp h').2]

open scoped Classical in
/-- On the pieces of the right size the product is the projector onto the piece belonging to
`Λ`. -/
theorem omegaSet_apply {t : ℕ} (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t)
    {Λ : Finset (Factors H)} (hΛ : Λ.card = t) (y : X) {S : Finset (Factors Q)} {v : V}
    (hv : v ∈ P.piece S) :
    Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ) v =
      if F.back y Λ = S then v else 0 := by
  classical
  by_cases h0 : v = 0
  · rw [h0, map_zero, ite_self]
  have hS : S.card = Λ.card :=
    (ht S fun e => h0 ((Submodule.mem_bot _).mp (e ▸ hv))).trans hΛ.symm
  rw [omegaSet, F.omegaList_apply P y hv]
  refine if_congr ⟨fun h => ?_, fun h j hj => ?_⟩ rfl rfl
  · have hsub : Λ ⊆ S.map ⟨F.tau y, F.tau_injective y⟩ := fun j hj =>
      Finset.mem_map.mpr (h j (Finset.mem_toList.mpr hj))
    have e := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, hS])
    refine Finset.ext fun i => ?_
    rw [F.mem_back, e]
    exact Finset.mem_map' ⟨F.tau y, F.tau_injective y⟩
  · have hf : F.Full y Λ := F.full_of_card (by rw [h, hS])
    obtain ⟨i, hi⟩ := hf j (Finset.mem_toList.mp hj)
    refine ⟨i, h ▸ F.mem_back.mpr ?_, hi⟩
    rw [hi]
    exact Finset.mem_toList.mp hj

theorem omegaSet_mem (hc : Projectors.Commuting ρ) [Finite V] {t : ℕ}
    (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t) {Λ : Finset (Factors H)} (hΛ : Λ.card = t) (y : X)
    (v : V) : Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ) v ∈
      P.piece (F.back y Λ) := by
  classical
  have h : (⨆ S, P.piece S) ≤ (P.piece (F.back y Λ)).comap
      (Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ)) := by
    refine iSup_le fun S w hw => ?_
    rw [Submodule.mem_comap, F.omegaSet_apply P ht hΛ y hw]
    split
    · next e => exact e ▸ hw
    · exact zero_mem _
  rw [P.iSup_piece hc] at h
  exact h Submodule.mem_top

theorem omegaSet_of_mem {t : ℕ} (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t)
    {Λ : Finset (Factors H)} (hΛ : Λ.card = t) (y : X) {v : V}
    (hv : v ∈ P.piece (F.back y Λ)) :
    Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ) v = v := by
  classical
  rw [F.omegaSet_apply P ht hΛ y hv, if_pos rfl]

/-- The products over all sets of the right size add up to the identity. -/
theorem sum_omegaSet (hc : Projectors.Commuting ρ) [Finite V] {t : ℕ}
    (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t) [Fintype (Factors H)] (y : X) (v : V) :
    ∑ Λ ∈ (Finset.univ : Finset (Factors H)).powersetCard t,
      Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ) v = v := by
  classical
  have h : (⨆ S, P.piece S) ≤ LinearMap.ker
      ((∑ Λ ∈ (Finset.univ : Finset (Factors H)).powersetCard t,
        Representation.asAlgebraHom (ρ.comp (F.map y)) (F.omegaSet P Λ)) - 1) := by
    refine iSup_le fun S w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
      sub_eq_zero]
    by_cases h0 : w = 0
    · rw [h0]
      exact Finset.sum_eq_zero fun _ _ => map_zero _
    have hS : S.card = t := ht S fun e => h0 ((Submodule.mem_bot _).mp (e ▸ hw))
    set Λ0 := S.map ⟨F.tau y, F.tau_injective y⟩ with hΛ0
    have hc0 : Λ0.card = t := by rw [hΛ0, Finset.card_map, hS]
    have hb0 : F.back y Λ0 = S := Finset.ext fun i => by
      rw [F.mem_back, hΛ0]
      exact Finset.mem_map' ⟨F.tau y, F.tau_injective y⟩
    rw [Finset.sum_eq_single_of_mem Λ0
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc0⟩)]
    · rw [F.omegaSet_apply P ht hc0 y hw, if_pos hb0]
    intro Λ hΛ hne
    have hcard := (Finset.mem_powersetCard.mp hΛ).2
    rw [F.omegaSet_apply P ht hcard y hw, if_neg]
    intro hb
    refine hne (Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by rw [hcard, hc0])).symm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [← hb, F.mem_back] at hi
    exact hi
  rw [P.iSup_piece hc] at h
  have h1 := h (Submodule.mem_top (x := v))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply,
    sub_eq_zero] at h1

end Algebra

/-! ## The blocks of a set of factors -/

section Blocks

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ) (Λ : Finset (Factors H))

/-- The indices at which `Λ` carries a non-zero piece. -/
abbrev Active : Type := {x : X // P.piece (F.back x Λ) ≠ ⊥}

/-- The piece belonging to `Λ` at an active index. -/
abbrev Mod (x : F.Active P Λ) : Type := P.piece (F.back x.1 Λ)

variable {t : ℕ} (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t) (hΛ : Λ.card = t)

include ht hΛ in
theorem full_active (x : F.Active P Λ) : F.Full x.1 Λ :=
  F.full_of_card ((ht _ x.2).trans hΛ.symm)

/-- The surjection restricted to the stabilizers. -/
noncomputable def onStab {x : X} (hf : F.Full x Λ) : stab Λ →* stab (F.back x Λ) :=
  ((F.map x).comp (stab Λ).subtype).codRestrict _ fun g =>
    (F.map_stab hf).le (Subgroup.mem_map_of_mem (F.map x) g.2)

include ht hΛ in
/-- The action of the stabilizer of `Λ` on the piece at an active index. -/
noncomputable def blockRep (x : F.Active P Λ) : Representation (ZMod p) (stab Λ) (F.Mod P Λ x) :=
  (pieceRep P (F.back x.1 Λ)).comp (F.onStab Λ (F.full_active P Λ ht hΛ x))

variable (hc : Projectors.Commuting ρ)
  (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)

include hc hirr in
theorem blockRep_irreducible (x : F.Active P Λ) (W : Submodule (ZMod p) (F.Mod P Λ x))
    (hW : ∀ g, ∀ v ∈ W, F.blockRep P Λ ht hΛ x g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine pieceRep_irreducible P hc hirr _ W fun q w hw => ?_
  have hq : q.1 ∈ (stab Λ).map (F.map x.1) :=
    (F.map_stab (F.full_active P Λ ht hΛ x)).ge q.2
  obtain ⟨g, hg, e⟩ := hq
  have : F.onStab Λ (F.full_active P Λ ht hΛ x) ⟨g, hg⟩ = q := Subtype.ext e
  rw [← this]
  exact hW ⟨g, hg⟩ w hw

theorem image_eq (x : F.Active P Λ) :
    ((cent Λ).subgroupOf (stab Λ)).map
        (BlockAux.unitsAct p (F.Mod P Λ) (F.blockRep P Λ ht hΛ) x) =
      centImage P (F.back x.1 Λ) := by
  have hf := F.full_active P Λ ht hΛ x
  refine le_antisymm ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩
    have h1 : F.map x.1 n.1 ∈ cent (F.back x.1 Λ) :=
      (F.map_cent hf).le (Subgroup.mem_map_of_mem _ hn)
    exact ⟨⟨_, h1⟩, Units.ext rfl⟩
  · rintro _ ⟨c, rfl⟩
    have h1 : c.1 ∈ (cent Λ).map (F.map x.1) := (F.map_cent hf).ge c.2
    obtain ⟨h, hh, e⟩ := h1
    refine ⟨⟨h, cent_le_stab Λ hh⟩, hh, Units.ext (LinearMap.ext fun v => Subtype.ext ?_)⟩
    change ρ (F.map x.1 h) v.1 = ρ c.1 v.1
    rw [e]

/-- `h` acts trivially at the index `x` on the piece belonging to `Λ`. -/
def Quiet (x : X) (h : H) : Prop := ∀ v ∈ P.piece (F.back x Λ), ρ (F.map x h) v = v

theorem apply_map_mul (x : X) (a b : H) (v : V) :
    ρ (F.map x (a * b)) v = ρ (F.map x a) (ρ (F.map x b) v) := by
  rw [map_mul, map_mul]
  rfl

theorem apply_map_one (x : X) (v : V) : ρ (F.map x 1) v = v := by
  rw [map_one, map_one]
  rfl

theorem quiet_mul {x : X} {a b : H} (ha : F.Quiet P Λ x a) (hb : F.Quiet P Λ x b) :
    F.Quiet P Λ x (a * b) := fun v hv => by
  rw [F.apply_map_mul, hb v hv, ha v hv]

theorem quiet_inv {x : X} {a : H} (ha : F.Quiet P Λ x a) : F.Quiet P Λ x a⁻¹ := fun v hv => by
  conv_lhs => rw [← ha v hv]
  rw [← F.apply_map_mul, inv_mul_cancel, F.apply_map_one]

theorem quiet_conj {x : X} (hf : F.Full x Λ) {a h : H} (ha : a ∈ stab Λ)
    (hh : F.Quiet P Λ x h) : F.Quiet P Λ x (a * h * a⁻¹) := fun v hv => by
  have h1 : ρ (F.map x a⁻¹) v ∈ P.piece (F.back x Λ) :=
    piece_stab P ((F.map_stab hf).le (Subgroup.mem_map_of_mem _ (inv_mem ha))) hv
  rw [F.apply_map_mul, F.apply_map_mul, hh _ h1, ← F.apply_map_mul, mul_inv_cancel,
    F.apply_map_one]

theorem quiet_comm {x : X} (hf : F.Full x Λ) {a h : H} (ha : a ∈ stab Λ)
    (hh : F.Quiet P Λ x h) : F.Quiet P Λ x ⁅a, h⁆ := by
  rw [commutatorElement_def]
  exact F.quiet_mul P Λ (F.quiet_conj P Λ hf ha hh) (F.quiet_inv P Λ hh)

theorem blockRep_eq_one_iff (x : F.Active P Λ) (g : stab Λ) :
    F.blockRep P Λ ht hΛ x g = 1 ↔ F.Quiet P Λ x.1 g.1 := by
  constructor
  · intro h v hv
    exact congrArg (fun f : Module.End (ZMod p) (F.Mod P Λ x) => (f ⟨v, hv⟩).1) h
  · intro h
    exact LinearMap.ext fun v => Subtype.ext (h v.1 v.2)

include hc hirr in
/-- The active indices split into blocks, with elements of the group algebra separating them. -/
theorem exists_blocks (hQ : IsPhaseA Q) [Fintype (F.Active P Λ)] :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (blk : F.Active P Λ → I)
      (e : I → MonoidAlgebra (ZMod p) (stab Λ)),
      (∀ x i, (F.blockRep P Λ ht hΛ x).asAlgebraHom (e i) = if blk x = i then 1 else 0) ∧
      ∀ u0 x, blk x = blk u0 → ∀ s : H, F.map u0.1 s = 1 → s ∈ cent Λ ∧ F.Quiet P Λ x.1 s := by
  obtain ⟨I, hI, hD, blk, e, h1, h2⟩ := BlockAux.exists_blocks p
    ((cent Λ).subgroupOf (stab Λ)) (F.Mod P Λ) (F.blockRep P Λ ht hΛ)
    (F.blockRep_irreducible P Λ ht hΛ hc hirr)
    (fun x => by
      rw [F.image_eq P Λ ht hΛ x]
      exact centImage_solvable P hQ _) Finset.univ
  refine ⟨I, hI, hD, blk, e, fun x i => h1 x (Finset.mem_univ x) i, fun u0 x hx s hs => ?_⟩
  have hsc : s ∈ cent Λ := F.comap_cent (F.full_active P Λ ht hΛ u0)
    (show F.map u0.1 s ∈ cent (F.back u0.1 Λ) from hs ▸ one_mem _)
  refine ⟨hsc, ?_⟩
  have h3 : F.blockRep P Λ ht hΛ u0 ⟨s, cent_le_stab Λ hsc⟩ = 1 := by
    refine (F.blockRep_eq_one_iff P Λ ht hΛ u0 _).mpr fun v _ => ?_
    change ρ (F.map u0.1 s) v = v
    rw [hs, map_one, Module.End.one_apply]
  have h4 := h2 (blk u0) u0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    ⟨s, cent_le_stab Λ hsc⟩ hsc h3 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  exact (F.blockRep_eq_one_iff P Λ ht hΛ x _).mp h4

include ht hΛ hc hirr in
/-- Either every element which centralizes `Λ` acts trivially at all active indices, or there are
finitely many such elements, in number prime to `p`, whose commutator powers act trivially at all
active indices and whose sum vanishes on every active piece. -/
theorem exists_core (hQ : IsPhaseA Q) [Fintype (F.Active P Λ)] :
    (∀ x : F.Active P Λ, ∀ h ∈ cent Λ, F.Quiet P Λ x.1 h) ∨
      ∃ (J : Type) (_ : Fintype J) (n : J → H), (Fintype.card J : ZMod p) ≠ 0 ∧
        (∀ j, n j ∈ cent Λ) ∧
        (∀ j, ∀ u ∈ cent Λ, ∀ x : F.Active P Λ, F.Quiet P Λ x.1 (⁅n j, u⁆ ^ Fintype.card J)) ∧
        ∀ x : F.Active P Λ, ∀ v ∈ P.piece (F.back x.1 Λ), ∑ j, ρ (F.map x.1 (n j)) v = 0 := by
  classical
  set N := (cent Λ).subgroupOf (stab Λ) with hN
  set Φ := BlockAux.blockHom p N (F.Mod P Λ) (F.blockRep P Λ ht hΛ) Finset.univ with hΦ
  have hact : ∀ (m : N) (x : (Finset.univ : Finset (F.Active P Λ)))
      (v : F.Mod P Λ x.1), (((Φ m) x : Module.End (ZMod p) (F.Mod P Λ x.1)) v).1 =
        ρ (F.map x.1.1 m.1.1) v.1 := fun _ _ _ => rfl
  have hmemN : ∀ h (hh : h ∈ cent Λ), (⟨h, cent_le_stab Λ hh⟩ : stab Λ) ∈ N := fun _ hh => hh
  by_cases hbot : Φ.range = ⊥
  · refine Or.inl fun x h hh v hv => ?_
    have h1 : Φ ⟨_, hmemN h hh⟩ = 1 := by
      have : Φ ⟨_, hmemN h hh⟩ ∈ Φ.range := ⟨_, rfl⟩
      rwa [hbot, Subgroup.mem_bot] at this
    have h2 := hact ⟨_, hmemN h hh⟩ ⟨x, Finset.mem_univ x⟩ ⟨v, hv⟩
    rw [h1] at h2
    exact h2.symm
  right
  set L := pPrimeCore p Φ.range with hL
  have : Finite Φ.range := Finite.of_surjective _ Φ.rangeRestrict_surjective
  have : Fintype L := Fintype.ofFinite _
  have hpre : ∀ l : L, ∃ m : N, Φ m = l.1.1 := fun l => l.1.2
  choose m hm using hpre
  refine ⟨L, inferInstance, fun l => (m l).1.1, ?_, fun l => (m l).2, ?_, ?_⟩
  · intro h0
    have hco := BlockAux.pPrimeCore_coprime p (G := Φ.range)
    rw [← Nat.card_eq_fintype_card] at h0
    have hdvd : p ∣ Nat.card L := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := Nat.Coprime.coprime_dvd_left hdvd hco
    exact (Fact.out : p.Prime).one_lt.ne' ((Nat.coprime_self p).mp this)
  · intro l u hu x v hv
    set U : N := ⟨_, hmemN u hu⟩ with hU
    set uu : Φ.range := Φ.rangeRestrict U with huu
    have hcomm : ⁅l.1, uu⁆ ∈ L := by
      rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc uu]
      exact mul_mem l.2 ((inferInstance : L.Normal).conj_mem _ (inv_mem l.2) uu)
    have hpow : ⁅l.1, uu⁆ ^ Fintype.card L = 1 := by
      have h1 : (⟨_, hcomm⟩ : L) ^ Fintype.card L = 1 := pow_card_eq_one
      exact congrArg Subtype.val h1
    have h2 : Φ (⁅m l, U⁆ ^ Fintype.card L) = 1 := by
      have h3 : Φ.rangeRestrict (⁅m l, U⁆ ^ Fintype.card L) = 1 := by
        rw [map_pow, map_commutatorElement]
        have : Φ.rangeRestrict (m l) = l.1 := Subtype.ext (hm l)
        rw [this]
        exact hpow
      exact congrArg Subtype.val h3
    have h4 := hact (⁅m l, U⁆ ^ Fintype.card L) ⟨x, Finset.mem_univ x⟩ ⟨v, hv⟩
    rw [h2] at h4
    exact h4.symm
  · intro x v hv
    set xx : (Finset.univ : Finset (F.Active P Λ)) := ⟨x, Finset.mem_univ x⟩ with hxx
    set w : F.Mod P Λ x := ∑ l : L, ((l.1.1 xx : (Module.End (ZMod p) (F.Mod P Λ x))ˣ) :
      Module.End (ZMod p) (F.Mod P Λ x)) ⟨v, hv⟩ with hw
    have hfix : ∀ l' ∈ L, ((l'.1 xx : (Module.End (ZMod p) (F.Mod P Λ x))ˣ) :
        Module.End (ZMod p) (F.Mod P Λ x)) w = w := by
      intro l' hl'
      rw [hw, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨l', hl'⟩ : L)) _ _ fun l => rfl
    have h0 : w = 0 := BlockAux.fixed_pPrimeCore_eq_zero p N (F.Mod P Λ)
      (F.blockRep P Λ ht hΛ) (F.blockRep_irreducible P Λ ht hΛ hc hirr)
      (fun x => by
        rw [F.image_eq P Λ ht hΛ x]
        exact centImage_solvable P hQ _) Finset.univ
      (fun a _ b _ => by
        rw [F.image_eq P Λ ht hΛ a, F.image_eq P Λ ht hΛ b]
        obtain ⟨q, hq⟩ := P.exists_act_eq hirr hc a.2 b.2
        exact centImage_conj P q hq) hbot xx w hfix
    have h1 := congrArg Subtype.val h0
    rw [hw, AddSubmonoidClass.coe_finset_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h1
    have h2 := hact (m l) xx ⟨v, hv⟩
    rw [hm l] at h2
    exact h2.symm

end Blocks

end Family

end RadicalAux

end CosetCSP
