/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.RadicalStep
import CosetCSP.Proofs.Descent
import CosetCSP.Proofs.Pinning
import CosetCSP.Proofs.CocycleExact
import CosetCSP.Proofs.MaltsevClosure

/-!
# The instance step: lifting through a minimal normal subgroup with commuting factors

An instance in shifted form whose normal subgroups `Z x` are, at the new variables, copies of one
irreducible module over a Phase-A group on which the perfect lifts of distinct factors commute,
and trivial at the other variables, has a solution. The families `d` which are the discrepancies of
a global tuple acting trivially on every `Z x` form a submodule, and a solution exists as soon as
it contains `-z*`. The module splits into blocks, and on each block the pinned solutions of an
intermediate instance, turned into iterated commutators, put the corresponding part of `z*` into
the submodule.
-/

open scoped commutatorElement

namespace CosetCSP

namespace RadicalAux

open PhaseAAux SocleStructureAux LiftAux FactorAux SupportAux

/-! ## Images of coherent families -/

/-- The image of a `Coh_k`-family under maps of the domains which send it into the new relations is
a `Coh_k`-family. -/
theorem isCohFamily_image (J : Instance) (K' : J.X → Type) [∀ x, Group (K' x)]
    [∀ x, Fintype (K' x)] (C' : Type) [Fintype C'] (scope' : C' → Finset J.X)
    (rel' : ∀ c, Set (∀ x : scope' c, K' x)) (α : ∀ x, J.K x → K' x) {k : ℕ} {S : J.Family}
    (hS : J.IsCohFamily k S)
    (hα : ∀ c, ∀ t ∈ S (scope' c), (fun x : scope' c => α x.1 (t x)) ∈ rel' c) :
    (J.reDomain K' C' scope' rel').IsCohFamily k (Instance.imageFamily (J := J) α S) := by
  refine ⟨Instance.isConsistentFamily_image (J := J) (K' := K') (C' := C') (scope' := scope')
    (rel' := rel') hS.toIsConsistentFamily α hα, ?_⟩
  rintro U hu _ ⟨t, ht, rfl⟩
  obtain ⟨w, hw, hp⟩ := hS.exists_pinned U hu t ht
  refine ⟨Instance.imageWeights (J := J) α w, Instance.isAffineSol_image (J := J) (K' := K')
    (C' := C') (scope' := scope') (rel' := rel') hS.toIsConsistentFamily hw α, ?_⟩
  intro a
  unfold Instance.imageWeights
  have pin (b : J.Local U) : w U b = if b = t then 1 else 0 := hp b
  simp_rw [pin]
  classical
  rw [Finset.sum_eq_single t]
  · split_ifs <;> simp_all
  · intro b _ hb
    simp [hb]
  · simp

/-- The centralizer of a non-empty set of factors is a proper subgroup. -/
theorem cent_ne_top {Q : Type} [Group Q] [Finite Q] {T : Finset (Factors Q)} (hT : T.Nonempty) :
    cent T ≠ ⊤ := by
  intro h
  obtain ⟨i, hi⟩ := hT
  refine factor_nonab (solvRadical_quotient_eq_bot Q) i.2 fun a ha b _ => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical Q) b
  exact mem_cent.mp (h ▸ Subgroup.mem_top g : g ∈ cent T) i hi a ha

/-! ## Discrepancies -/

section Witness

variable {p : ℕ} [Fact p.Prime] (D : ShiftedForm p)

/-- The commutator of two lifts, in left normal form. -/
theorem commutator_ι (x : D.J.X) (a h : D.J.K x) (α d : D.A x) :
    ⁅D.ι x (Multiplicative.ofAdd α) * a, D.ι x (Multiplicative.ofAdd d) * h⁆ =
      D.ι x (Multiplicative.ofAdd (D.π x a • d - ⁅D.π x a, D.π x h⁆ • d + α -
        ⁅D.π x a, D.π x h⁆ • (D.π x h • α))) * ⁅a, h⁆ := by
  set e : D.A x → D.J.K x := fun b => D.ι x (Multiplicative.ofAdd b) with he
  have hadd : ∀ b c, e (b + c) = e b * e c := fun b c => by
    simp only [he, ofAdd_add, map_mul]
  have hneg : ∀ b, e (-b) = (e b)⁻¹ := fun b => by simp only [he, ofAdd_neg, map_inv]
  have hsmul : ∀ (g : D.J.K x) (b : D.A x), e (D.π x g • b) = g * e b * g⁻¹ := fun g b =>
    D.ι_smul x g b
  have hπe : D.π x (e α) = 1 := by
    have h1 : e α ∈ (D.π x).ker := by
      rw [← D.range_ι]
      exact ⟨_, rfl⟩
    exact h1
  set g : D.J.K x := e α * a with hg
  have hπg : D.π x g = D.π x a := by rw [hg, map_mul, hπe, one_mul]
  have h1 : ⁅g, e d * h⁆ = e (D.π x g • d) * ⁅g, h⁆ * (e d)⁻¹ := by
    rw [hsmul, commutatorElement_def, commutatorElement_def]
    group
  have h2 : ⁅g, h⁆ * (e d)⁻¹ = e (D.π x ⁅g, h⁆ • (-d)) * ⁅g, h⁆ := by
    rw [hsmul, hneg]
    group
  have h3 : ⁅g, h⁆ = e α * ⁅a, h⁆ * (h * (e α)⁻¹ * h⁻¹) := by
    rw [hg, commutatorElement_def, commutatorElement_def]
    group
  have h4 : h * (e α)⁻¹ * h⁻¹ = e (D.π x h • (-α)) := by rw [hsmul, hneg]
  have h5 : ∀ b, ⁅a, h⁆ * e b = e (D.π x ⁅a, h⁆ • b) * ⁅a, h⁆ := fun b => by
    rw [hsmul]
    group
  have hw : D.π x ⁅g, h⁆ = ⁅D.π x a, D.π x h⁆ := by rw [map_commutatorElement, hπg]
  have hw' : D.π x ⁅a, h⁆ = ⁅D.π x a, D.π x h⁆ := map_commutatorElement _ _ _
  change ⁅g, e d * h⁆ = e (D.π x a • d - ⁅D.π x a, D.π x h⁆ • d + α -
    ⁅D.π x a, D.π x h⁆ • (D.π x h • α)) * ⁅a, h⁆
  have e1 : D.π x a • d - ⁅D.π x a, D.π x h⁆ • d + α - ⁅D.π x a, D.π x h⁆ • (D.π x h • α) =
      D.π x a • d + ⁅D.π x a, D.π x h⁆ • (-d) + α +
        ⁅D.π x a, D.π x h⁆ • (D.π x h • (-α)) := by
    rw [smul_neg, smul_neg, smul_neg]
    abel
  rw [e1, hadd, hadd, hadd, h1, mul_assoc, h2, hπg, hw, h3, h4, mul_assoc (e α), h5, hw']
  simp only [mul_assoc]

/-- The global tuple `u` has the discrepancies `d` with the groups `H_C`. -/
def Witness (u : D.J.Assignment) (d : ∀ c, D.Vloc c) : Prop :=
  ∀ c, ∃ h ∈ D.Hc c, D.J.proj (D.J.scope c) u = D.incl c (d c) * h

/-- The global tuple `u` acts trivially on every `Z x`. -/
def Still (u : D.J.Assignment) : Prop :=
  ∀ x (a : D.A x), D.π x (u x) • a = a

/-- An element that acts trivially commutes with `Z x`. -/
theorem commute_of_still {u : D.J.Assignment} (hu : Still D u) (x : D.J.X) (a : D.A x) :
    u x * D.ι x (Multiplicative.ofAdd a) = D.ι x (Multiplicative.ofAdd a) * u x := by
  have h := D.ι_smul x (u x) a
  rw [hu x a] at h
  conv_rhs => rw [h]
  rw [inv_mul_cancel_right]

/-- Moving an element of `Z x` past a lift of an element which acts on it trivially. -/
theorem past {x : D.J.X} {g : D.J.K x} (a : D.A x) (hg : D.π x g • a = a) :
    g * D.ι x (Multiplicative.ofAdd a) = D.ι x (Multiplicative.ofAdd a) * g := by
  have h := D.ι_smul x g a
  rw [hg] at h
  conv_rhs => rw [h]
  rw [inv_mul_cancel_right]

theorem π_of_witness {u : D.J.Assignment} {d : ∀ c, D.Vloc c} {c : D.J.C}
    {h : D.J.Local (D.J.scope c)} (e : D.J.proj (D.J.scope c) u = D.incl c (d c) * h)
    (x : D.J.scope c) : D.π x.1 (h x) = D.π x.1 (u x.1) := by
  have h1 : D.π x.1 (D.ι x.1 (Multiplicative.ofAdd (d c x))) = 1 := by
    have h2 : D.ι x.1 (Multiplicative.ofAdd (d c x)) ∈ (D.π x.1).ker := by
      rw [← D.range_ι]
      exact ⟨_, rfl⟩
    exact h2
  have h3 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (d c x)) * h x := congrFun e x
  rw [h3, map_mul, h1, one_mul]

/-- The discrepancies of the global tuples which act trivially. -/
def witnessGroup : AddSubgroup (∀ c, D.Vloc c) where
  carrier := {d | ∃ u, Still D u ∧ Witness D u d}
  zero_mem' := ⟨1, fun x a => by rw [Pi.one_apply, map_one, one_smul], fun c =>
    ⟨1, one_mem _, by
      rw [mul_one]
      funext x
      change (1 : D.J.K x.1) = D.ι x.1 (Multiplicative.ofAdd (0 : D.A x.1))
      rw [ofAdd_zero, map_one]⟩⟩
  add_mem' := by
    rintro d e ⟨u, hu, hud⟩ ⟨v, hv, hve⟩
    refine ⟨u * v, fun x a => ?_, fun c => ?_⟩
    · rw [Pi.mul_apply, map_mul, mul_smul, hv x a, hu x a]
    obtain ⟨h, hh, eh⟩ := hud c
    obtain ⟨g, hg, eg⟩ := hve c
    refine ⟨h * g, mul_mem hh hg, funext fun x => ?_⟩
    have h1 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (d c x)) * h x := congrFun eh x
    have h2 : v x.1 = D.ι x.1 (Multiplicative.ofAdd (e c x)) * g x := congrFun eg x
    have h3 := past D (g := h x) (e c x) (by rw [π_of_witness D eh x]; exact hu _ _)
    change u x.1 * v x.1 =
      D.ι x.1 (Multiplicative.ofAdd (d c x + e c x)) * (h x * g x)
    rw [h1, h2, ofAdd_add, map_mul, mul_assoc, ← mul_assoc (h x), h3]
    simp only [mul_assoc]
  neg_mem' := by
    rintro d ⟨u, hu, hud⟩
    have hinv : ∀ x (a : D.A x), D.π x (u⁻¹ x) • a = a := fun x a => by
      conv_lhs => rw [← hu x a]
      rw [Pi.inv_apply, map_inv, inv_smul_smul]
    refine ⟨u⁻¹, hinv, fun c => ?_⟩
    obtain ⟨h, hh, eh⟩ := hud c
    refine ⟨h⁻¹, inv_mem hh, funext fun x => ?_⟩
    have h1 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (d c x)) * h x := congrFun eh x
    have h2 : D.π x.1 ((h x)⁻¹) • (-d c x) = -d c x := by
      rw [map_inv, π_of_witness D eh x, ← map_inv]
      exact hinv _ _
    have h3 := past D (g := (h x)⁻¹) (-d c x) h2
    change (u x.1)⁻¹ = D.ι x.1 (Multiplicative.ofAdd (-d c x)) * (h x)⁻¹
    rw [← h3, h1, mul_inv_rev, ofAdd_neg, map_inv]

/-- The discrepancies, as a submodule over the field with `p` elements. -/
def witnessSpace : Submodule (ZMod p) (∀ c, D.Vloc c) :=
  AddSubgroup.toZModSubmodule p (witnessGroup D)

theorem mem_witnessSpace {d : ∀ c, D.Vloc c} :
    d ∈ witnessSpace D ↔ ∃ u, Still D u ∧ Witness D u d :=
  Iff.rfl

/-- A solution exists when `-z*` is a discrepancy. -/
theorem sol_of_mem (h : (fun c => -D.zstar c) ∈ witnessSpace D) : D.J.Sol.Nonempty := by
  obtain ⟨u, hu, hw⟩ := (mem_witnessSpace D).mp h
  refine ⟨u⁻¹, fun c => ?_⟩
  obtain ⟨g, hg, eg⟩ := hw c
  rw [D.rel_eq c]
  refine ⟨g⁻¹, inv_mem hg, funext fun x => ?_⟩
  have h1 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (-D.zstar c x)) * g x := congrFun eg x
  rw [ofAdd_neg, map_inv] at h1
  have h2 := commute_of_still D hu x.1 (D.zstar c x)
  have h3 : g x = u x.1 * D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) := by
    rw [h2, h1, mul_inv_cancel_left]
  change D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) * (g x)⁻¹ = (u x.1)⁻¹
  rw [h3, mul_inv_rev, mul_inv_cancel_left]

/-- The coordinatewise action of `H̄` on the families. -/
def actRep : Representation (ZMod p) D.Hbar (∀ c, D.Vloc c) where
  toFun g := (AddMonoidHom.mk' (D.act (g : ∀ x, D.Q x)) fun a b => by
    funext c x
    exact smul_add _ _ _).toZModLinearMap p
  map_one' := by
    refine LinearMap.ext fun d => funext fun c => funext fun x => ?_
    exact one_smul _ _
  map_mul' a b := by
    refine LinearMap.ext fun d => funext fun c => funext fun x => ?_
    exact mul_smul _ _ _

theorem actRep_apply (g : D.Hbar) (d : ∀ c, D.Vloc c) (c : D.J.C) (x : D.J.scope c) :
    actRep D g d c x = (g : ∀ x, D.Q x) x.1 • d c x := rfl

theorem actRep_mem (g : D.Hbar) {d : ∀ c, D.Vloc c} (hd : d ∈ witnessSpace D) :
    actRep D g d ∈ witnessSpace D := by
  obtain ⟨u, hu, hw⟩ := (mem_witnessSpace D).mp hd
  choose l hl using fun x => D.π_surjective x ((g : ∀ x, D.Q x) x)
  have hconj : ∀ x (a : D.A x), D.π x (l x * u x * (l x)⁻¹) • a = a := fun x a => by
    rw [map_mul, map_mul, mul_smul, mul_smul, hu x, map_inv, smul_inv_smul]
  refine (mem_witnessSpace D).mpr ⟨fun x => l x * u x * (l x)⁻¹, hconj, fun c => ?_⟩
  obtain ⟨h, hh, eh⟩ := hw c
  obtain ⟨gc, hgc, egc⟩ := D.exists_lift_Hc g c
  have hα : ∀ x : D.J.scope c, ∃ α : D.A x.1,
      D.ι x.1 (Multiplicative.ofAdd α) * gc x = l x.1 := by
    intro x
    have h1 : l x.1 * (gc x)⁻¹ ∈ (D.π x.1).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hl, egc x, mul_inv_cancel]
    rw [← D.range_ι] at h1
    obtain ⟨a, ha⟩ := h1
    refine ⟨a.toAdd, ?_⟩
    rw [ofAdd_toAdd, ha, inv_mul_cancel_right]
  choose α hα using hα
  refine ⟨gc * h * gc⁻¹, mul_mem (mul_mem hgc hh) (inv_mem hgc), funext fun x => ?_⟩
  have h1 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (d c x)) * h x := congrFun eh x
  have h2 : D.π x.1 (gc x * h x * (gc x)⁻¹) • (-α x) = -α x := by
    have e : D.π x.1 (gc x * h x * (gc x)⁻¹) = D.π x.1 (l x.1 * u x.1 * (l x.1)⁻¹) := by
      simp only [map_mul, map_inv, π_of_witness D eh x, egc x, hl]
    rw [e]
    exact hconj _ _
  have h3 := past D (g := gc x * h x * (gc x)⁻¹) (-α x) h2
  have h4 : gc x * D.ι x.1 (Multiplicative.ofAdd (d c x)) =
      D.ι x.1 (Multiplicative.ofAdd ((g : ∀ x, D.Q x) x.1 • d c x)) * gc x := by
    have := D.ι_smul x.1 (gc x) (d c x)
    rw [egc x] at this
    rw [this, inv_mul_cancel_right]
  change l x.1 * u x.1 * (l x.1)⁻¹ =
    D.ι x.1 (Multiplicative.ofAdd ((g : ∀ x, D.Q x) x.1 • d c x)) *
      (gc x * h x * (gc x)⁻¹)
  rw [← hα x, h1]
  calc D.ι x.1 (Multiplicative.ofAdd (α x)) * gc x *
        (D.ι x.1 (Multiplicative.ofAdd (d c x)) * h x) *
        (D.ι x.1 (Multiplicative.ofAdd (α x)) * gc x)⁻¹
      = D.ι x.1 (Multiplicative.ofAdd (α x)) *
          (gc x * D.ι x.1 (Multiplicative.ofAdd (d c x))) * (h x * (gc x)⁻¹) *
          D.ι x.1 (Multiplicative.ofAdd (-α x)) := by
        rw [ofAdd_neg, map_inv, mul_inv_rev]
        simp only [mul_assoc]
    _ = D.ι x.1 (Multiplicative.ofAdd (α x)) *
          D.ι x.1 (Multiplicative.ofAdd ((g : ∀ x, D.Q x) x.1 • d c x)) *
          (gc x * h x * (gc x)⁻¹ * D.ι x.1 (Multiplicative.ofAdd (-α x))) := by
        rw [h4]
        simp only [mul_assoc]
    _ = D.ι x.1 (Multiplicative.ofAdd ((g : ∀ x, D.Q x) x.1 • d c x)) *
          (gc x * h x * (gc x)⁻¹) := by
        rw [h3, ← mul_assoc, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add,
          add_right_comm, add_neg_cancel, zero_add]

theorem asAlgebraHom_mem (r : MonoidAlgebra (ZMod p) D.Hbar) {d : ∀ c, D.Vloc c}
    (hd : d ∈ witnessSpace D) : Representation.asAlgebraHom (actRep D) r d ∈ witnessSpace D := by
  refine MonoidAlgebra.induction_on
    (motive := fun r => Representation.asAlgebraHom (actRep D) r d ∈ witnessSpace D) r
    (fun g => ?_) (fun a b ha hb => ?_) (fun s a ha => ?_)
  · rw [Representation.asAlgebraHom_of]
    exact actRep_mem D g hd
  · rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  · rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ s ha

end Witness

/-! ## The new variables -/

section New

variable {p : ℕ} [Fact p.Prime] (D : ShiftedForm p) [∀ x, Finite (D.Q x)] {Q : Type} [Group Q]
  [Finite Q] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ) (new : D.J.X → Prop)
  (F : Family D.Hbar Q {x // new x}) (ψ : ∀ x : {x // new x}, D.A x.1 ≃ₗ[ZMod p] V)
  (hψ : ∀ (x : {x // new x}) (g : D.Hbar) (a : D.A x.1),
    ψ x ((g : ∀ x, D.Q x) x.1 • a) = ρ (F.map x g) (ψ x a))
  (hold : ∀ x, ¬ new x → Subsingleton (D.A x))

include hold in
theorem coord_ext {d e : ∀ c, D.Vloc c}
    (h : ∀ (c : D.J.C) (x : D.J.scope c) (hx : new x.1),
      ψ ⟨x.1, hx⟩ (d c x) = ψ ⟨x.1, hx⟩ (e c x)) : d = e := by
  funext c x
  by_cases hx : new x.1
  · exact (ψ ⟨x.1, hx⟩).injective (h c x hx)
  · have := hold x.1 hx
    exact Subsingleton.elim _ _

/-- On a new variable an element of the group algebra acts on a family through the representation
of the variable. -/
theorem coord_alg (f : {x // new x} → D.Hbar →* Q)
    (hf : ∀ (x : {x // new x}) (g : D.Hbar) (a : D.A x.1),
      ψ x ((g : ∀ x, D.Q x) x.1 • a) = ρ (f x g) (ψ x a))
    (r : MonoidAlgebra (ZMod p) D.Hbar) (d : ∀ c, D.Vloc c) (c : D.J.C)
    (x : D.J.scope c) (hx : new x.1) :
    ψ ⟨x.1, hx⟩ (Representation.asAlgebraHom (actRep D) r d c x) =
      Representation.asAlgebraHom (ρ.comp (f ⟨x.1, hx⟩)) r (ψ ⟨x.1, hx⟩ (d c x)) := by
  refine MonoidAlgebra.induction_on
    (motive := fun r => ψ ⟨x.1, hx⟩ (Representation.asAlgebraHom (actRep D) r d c x) =
      Representation.asAlgebraHom (ρ.comp (f ⟨x.1, hx⟩)) r (ψ ⟨x.1, hx⟩ (d c x))) r
    (fun g => ?_) (fun a b ha hb => ?_) (fun s a ha => ?_)
  · rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
    exact hf ⟨x.1, hx⟩ g (d c x)
  · simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]
  · simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, ha]

variable [Fintype {x // new x}] {t : ℕ} (ht : ∀ S, P.piece S ≠ ⊥ → S.card = t)
  {Λ : Finset (Factors D.Hbar)} (hΛ : Λ.card = t) (hc : Projectors.Commuting ρ)

/-- The projector onto the piece belonging to `Λ` at the index `x`. -/
noncomputable abbrev proj (Λ : Finset (Factors D.Hbar)) (x : {x // new x}) :
    Module.End (ZMod p) V :=
  Representation.asAlgebraHom (ρ.comp (F.map x)) (F.omegaSet P Λ)

include ht hΛ hc

theorem proj_mem (x : {x // new x}) (v : V) : proj D P new F Λ x v ∈ P.piece (F.back x Λ) :=
  F.omegaSet_mem P hc ht hΛ x v

theorem proj_of_mem (x : {x // new x}) {v : V} (hv : v ∈ P.piece (F.back x Λ)) :
    proj D P new F Λ x v = v :=
  F.omegaSet_of_mem P ht hΛ x hv

/-- The projector commutes with the stabilizer of `Λ`. -/
theorem proj_comm (x : {x // new x}) {g : D.Hbar} (hg : g ∈ stab Λ) (v : V) :
    proj D P new F Λ x (ρ (F.map x g) v) = ρ (F.map x g) (proj D P new F Λ x v) := by
  classical
  have h : (⨆ S, P.piece S) ≤ LinearMap.ker
      (proj D P new F Λ x * ρ (F.map x g) - ρ (F.map x g) * proj D P new F Λ x) := by
    refine iSup_le fun S w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      sub_eq_zero]
    have h1 := P.equivariant_piece (F.map x g) hw
    have h2 : (F.back x Λ = S.map (act (F.map x g)).toEmbedding) ↔ F.back x Λ = S := by
      have h3 : (F.back x Λ).map (act (F.map x g)).toEmbedding = F.back x Λ := by
        refine map_eq_of_maps fun i hi => ?_
        rw [F.mem_back] at hi ⊢
        rw [← F.act_tau]
        exact (hg _).mpr hi
      constructor
      · intro e
        exact Finset.map_injective _ (h3.trans e)
      · intro e
        rw [← e, h3]
    unfold proj
    rw [F.omegaSet_apply P ht hΛ x h1, F.omegaSet_apply P ht hΛ x hw]
    by_cases e : F.back x Λ = S
    · rw [if_pos e, if_pos (h2.mpr e)]
    · rw [if_neg e, if_neg fun h => e (h2.mp h), map_zero]
  rw [P.iSup_piece hc] at h
  have h1 := h (Submodule.mem_top (x := v))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    sub_eq_zero] at h1

/-- On the projected part a quiet element of the stabilizer disappears. -/
theorem proj_quiet (x : {x // new x}) {g : D.Hbar} (hg : g ∈ stab Λ)
    (hq : F.Quiet P Λ x g) (v : V) :
    proj D P new F Λ x (ρ (F.map x g) v) = proj D P new F Λ x v := by
  rw [proj_comm D P new F ht hΛ hc x hg]
  exact hq _ (proj_mem D P new F ht hΛ hc x v)

/-- The projected discrepancy of a commutator: only the action of `a` on `d` survives. -/
theorem proj_discrepancy (x : {x // new x}) {a s : D.Hbar} (ha : a ∈ stab Λ) (hs : s ∈ cent Λ)
    (hf : F.Full x Λ) (hq : F.Quiet P Λ x s) (d α : V) :
    proj D P new F Λ x (ρ (F.map x a) d - ρ (F.map x ⁅a, s⁆) d + α -
        ρ (F.map x ⁅a, s⁆) (ρ (F.map x s) α)) =
      proj D P new F Λ x (ρ (F.map x a) d - d) := by
  have hw : ⁅a, s⁆ ∈ stab Λ := cent_le_stab Λ (comm_mem_cent ha hs)
  have hwq : F.Quiet P Λ x ⁅a, s⁆ := F.quiet_comm P Λ hf ha hq
  rw [map_sub, map_add, map_sub, map_sub, proj_quiet D P new F ht hΛ hc x hw hwq,
    proj_quiet D P new F ht hΛ hc x hw hwq,
    proj_quiet D P new F ht hΛ hc x (cent_le_stab Λ hs) hq]
  abel

/-- An element of all the lifts of `Λ` which is quiet on the piece of `Λ` acts trivially. -/
theorem act_trivial (x : {x // new x}) {s : D.Hbar} (hs : ∀ j ∈ Λ, s ∈ lift j)
    (hq : P.piece (F.back x Λ) ≠ ⊥ → F.Quiet P Λ x s) (v : V) : ρ (F.map x s) v = v := by
  have h : (⨆ S, P.piece S) ≤ LinearMap.ker (ρ (F.map x s) - 1) := by
    refine iSup_le fun S w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    by_cases h0 : w = 0
    · rw [h0, map_zero]
    have hne : P.piece S ≠ ⊥ := fun e => h0 ((Submodule.mem_bot _).mp (e ▸ hw))
    by_cases e : F.back x Λ = S
    · exact hq (e ▸ hne) w (e ▸ hw)
    · exact F.off_support P hs x ((ht S hne).trans hΛ.symm) e hw
  rw [P.iSup_piece hc] at h
  have h1 := h (Submodule.mem_top (x := v))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1

/-- The commutator of an element centralizing `Λ` with an element of all the lifts of `Λ`, raised
to a power which makes it quiet, acts trivially. -/
theorem act_trivial_comm (x : {x // new x}) {n s : D.Hbar} (hn : n ∈ cent Λ)
    (hs : ∀ j ∈ Λ, s ∈ lift j) (m : ℕ)
    (hq : P.piece (F.back x Λ) ≠ ⊥ → F.Quiet P Λ x (⁅n, s⁆ ^ m)) (v : V) :
    ρ (F.map x (⁅n, s⁆ ^ m)) v = v := by
  have hnst : n ∈ stab Λ := cent_le_stab Λ hn
  have h : (⨆ S, P.piece S) ≤ LinearMap.ker (ρ (F.map x (⁅n, s⁆ ^ m)) - 1) := by
    refine iSup_le fun S w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    by_cases h0 : w = 0
    · rw [h0, map_zero]
    have hne : P.piece S ≠ ⊥ := fun e => h0 ((Submodule.mem_bot _).mp (e ▸ hw))
    by_cases e : F.back x Λ = S
    · exact hq (e ▸ hne) w (e ▸ hw)
    have hS : S.card = Λ.card := (ht S hne).trans hΛ.symm
    have h1 : ρ (F.map x s⁻¹) w = w :=
      F.off_support P (fun j hj => inv_mem (hs j hj)) x hS e hw
    have h2 := P.equivariant_piece (F.map x n⁻¹) hw
    have h3 : F.back x Λ ≠ S.map (act (F.map x n⁻¹)).toEmbedding := by
      intro e'
      have h4 : (F.back x Λ).map (act (F.map x n⁻¹)).toEmbedding = F.back x Λ := by
        refine map_eq_of_maps fun i hi => ?_
        rw [F.mem_back] at hi ⊢
        rw [← F.act_tau]
        exact ((inv_mem hnst : n⁻¹ ∈ stab Λ) _).mpr hi
      exact e (Finset.map_injective _ (h4.trans e'))
    have h5 := F.off_support P hs x (S := S.map (act (F.map x n⁻¹)).toEmbedding)
      ((Finset.card_map _).trans hS) h3 h2
    have h6 : ρ (F.map x ⁅n, s⁆) w = w := by
      rw [commutatorElement_def, F.apply_map_mul, F.apply_map_mul, F.apply_map_mul, h1, h5,
        ← F.apply_map_mul, mul_inv_cancel, F.apply_map_one]
    have h7 : ∀ k : ℕ, ρ (F.map x (⁅n, s⁆ ^ k)) w = w := by
      intro k
      induction k with
      | zero => rw [pow_zero, F.apply_map_one]
      | succ k ih => rw [pow_succ, F.apply_map_mul, h6, ih]
    exact h7 m
  rw [P.iSup_piece hc] at h
  have h1 := h (Submodule.mem_top (x := v))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1

include hψ hold

/-- The commutator argument on one block: if a pinned global tuple has discrepancies equal to `z*`
on the block, then the part of `z*` on the block is a discrepancy. -/
theorem block_mem (hQ : IsPhaseA Q)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (op : MonoidAlgebra (ZMod p) D.Hbar) (C : {x // new x} → Prop)
    (hC : ∀ x, C x → P.piece (F.back x Λ) ≠ ⊥)
    (hop : ∀ x, C x → ∀ v, Representation.asAlgebraHom (ρ.comp (F.map x)) op v =
      proj D P new F Λ x v)
    (hop0 : ∀ x, ¬ C x → ∀ v, Representation.asAlgebraHom (ρ.comp (F.map x)) op v = 0)
    (s0 : D.J.Assignment) (δ0 : ∀ c, D.Vloc c) (s : D.Hbar)
    (hs0 : ∀ x, D.π x (s0 x) = (s : ∀ x, D.Q x) x) (hw0 : Witness D s0 δ0)
    (hsc : s ∈ cent Λ) (hsq : ∀ x, C x → F.Quiet P Λ x s)
    (hz : ∀ (c : D.J.C) (x : D.J.scope c) (hx : new x.1), C ⟨x.1, hx⟩ →
      δ0 c x = D.zstar c x) :
    Representation.asAlgebraHom (actRep D) op D.zstar ∈ witnessSpace D := by
  classical
  set τ := Representation.asAlgebraHom (actRep D) with hτ
  have hfull : ∀ x, C x → F.Full x Λ := fun x hx =>
    F.full_of_card ((ht _ (hC x hx)).trans hΛ.symm)
  -- equality after applying the operator is tested on the block
  have hopext : ∀ d e : ∀ c, D.Vloc c, (∀ (c : D.J.C) (x : D.J.scope c) (hx : new x.1),
      C ⟨x.1, hx⟩ → proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ (d c x)) =
        proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ (e c x))) → τ op d = τ op e := by
    intro d e h
    refine coord_ext D new ψ hold fun c x hx => ?_
    rw [hτ, coord_alg D new ψ F.map hψ, coord_alg D new ψ F.map hψ]
    by_cases hCx : C ⟨x.1, hx⟩
    · rw [hop _ hCx, hop _ hCx]
      exact h c x hx hCx
    · rw [hop0 _ hCx, hop0 _ hCx]
  -- good pairs
  let Good : List (Factors D.Hbar) → D.J.Assignment → (∀ c, D.Vloc c) → Prop := fun l u d =>
    Witness D u d ∧ ∃ g : D.Hbar, (∀ x, D.π x (u x) = (g : ∀ x, D.Q x) x) ∧ g ∈ cent Λ ∧
      (∀ x, C x → F.Quiet P Λ x g) ∧ ∀ j ∈ l, g ∈ lift j
  let Δ : List (Factors D.Hbar) → Submodule (ZMod p) (∀ c, D.Vloc c) := fun l =>
    Submodule.span (ZMod p) {d | ∃ u, Good l u d}
  -- one commutator
  have hcomm : ∀ (u : D.J.Assignment) (d : ∀ c, D.Vloc c) (g a : D.Hbar),
      Witness D u d → (∀ x, D.π x (u x) = (g : ∀ x, D.Q x) x) → g ∈ cent Λ →
      (∀ x, C x → F.Quiet P Λ x g) → a ∈ stab Λ →
      ∃ (ah : D.J.Assignment) (e : ∀ c, D.Vloc c) (hc' : ∀ c, D.J.Local (D.J.scope c)),
        (∀ x, D.π x (ah x) = (a : ∀ x, D.Q x) x) ∧ (∀ c, hc' c ∈ D.Hc c) ∧
        (∀ c, D.J.proj (D.J.scope c) (fun x => ⁅ah x, u x⁆) = D.incl c (e c) * hc' c) ∧
        (∀ c (x : D.J.scope c), D.π x.1 (hc' c x) =
          ⁅(a : ∀ x, D.Q x) x.1, (g : ∀ x, D.Q x) x.1⁆) ∧
        ∀ (c : D.J.C) (x : D.J.scope c) (hx : new x.1), C ⟨x.1, hx⟩ →
          proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ (e c x)) =
            proj D P new F Λ ⟨x.1, hx⟩
              (ρ (F.map ⟨x.1, hx⟩ a) (ψ ⟨x.1, hx⟩ (d c x)) - ψ ⟨x.1, hx⟩ (d c x)) := by
    intro u d g a hw hug hgc hgq ha
    choose ah hah using fun x => D.π_surjective x ((a : ∀ x, D.Q x) x)
    choose h hh eh using hw
    choose ac hac eac using fun c => D.exists_lift_Hc a c
    have hα : ∀ (c : D.J.C) (x : D.J.scope c), ∃ α : D.A x.1,
        D.ι x.1 (Multiplicative.ofAdd α) * ac c x = ah x.1 := by
      intro c x
      have h1 : ah x.1 * (ac c x)⁻¹ ∈ (D.π x.1).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hah, eac c x, mul_inv_cancel]
      rw [← D.range_ι] at h1
      obtain ⟨b, hb⟩ := h1
      refine ⟨b.toAdd, ?_⟩
      rw [ofAdd_toAdd, hb, inv_mul_cancel_right]
    choose α hα using hα
    have hπh : ∀ (c : D.J.C) (x : D.J.scope c), D.π x.1 (h c x) = (g : ∀ x, D.Q x) x.1 :=
      fun c x => (π_of_witness D (eh c) x).trans (hug x.1)
    refine ⟨ah, fun c x => D.π x.1 (ac c x) • d c x -
        ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • d c x + α c x -
        ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x),
      fun c => ⁅ac c, h c⁆, hah, fun c => ?_, fun c => funext fun x => ?_, fun c x => ?_, ?_⟩
    · change ⁅ac c, h c⁆ ∈ D.Hc c
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (hac c) (hh c)) (inv_mem (hac c))) (inv_mem (hh c))
    · have h1 : u x.1 = D.ι x.1 (Multiplicative.ofAdd (d c x)) * h c x := congrFun (eh c) x
      change ⁅ah x.1, u x.1⁆ = D.ι x.1 _ * ⁅ac c x, h c x⁆
      rw [h1, ← hα c x]
      exact commutator_ι D x.1 (ac c x) (h c x) (α c x) (d c x)
    · change D.π x.1 ⁅ac c x, h c x⁆ = _
      rw [map_commutatorElement, eac c x, hπh c x]
    · intro c x hx hCx
      have e1 : D.π x.1 (ac c x) = (a : ∀ x, D.Q x) x.1 := eac c x
      have e2 : ⁅(a : ∀ x, D.Q x) x.1, (g : ∀ x, D.Q x) x.1⁆ =
          ((⁅a, g⁆ : D.Hbar) : ∀ x, D.Q x) x.1 := rfl
      have e3 : ψ ⟨x.1, hx⟩ (D.π x.1 (ac c x) • d c x -
          ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • d c x + α c x -
          ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x)) =
          ρ (F.map ⟨x.1, hx⟩ a) (ψ ⟨x.1, hx⟩ (d c x)) -
            ρ (F.map ⟨x.1, hx⟩ ⁅a, g⁆) (ψ ⟨x.1, hx⟩ (d c x)) + ψ ⟨x.1, hx⟩ (α c x) -
            ρ (F.map ⟨x.1, hx⟩ ⁅a, g⁆)
              (ρ (F.map ⟨x.1, hx⟩ g) (ψ ⟨x.1, hx⟩ (α c x))) := by
        rw [e1, hπh c x, e2]
        simp only [map_sub, map_add, hψ ⟨x.1, hx⟩]
      refine (congrArg (proj D P new F Λ ⟨x.1, hx⟩) e3).trans ?_
      exact proj_discrepancy D P new F ht hΛ hc ⟨x.1, hx⟩ ha hgc (hfull _ hCx)
        (hgq _ hCx) _ _
  -- the operator commutes with the augmentation ideals of the lifts in `Λ`
  have hopcomm : ∀ j, ∀ θ ∈ aug p (lift j), ∀ d, τ op (τ θ d) = τ θ (τ op d) := by
    intro j θ hθ d
    induction hθ using Submodule.span_induction generalizing d with
    | mem θ hθ =>
      obtain ⟨a, ha, rfl⟩ := hθ
      have hast : a ∈ stab Λ := lift_le_stab j Λ ha
      have key : τ op (actRep D a d) = actRep D a (τ op d) := by
        refine coord_ext D new ψ hold fun c x hx => ?_
        rw [hτ, coord_alg D new ψ F.map hψ, actRep_apply, actRep_apply, hψ ⟨x.1, hx⟩,
          hψ ⟨x.1, hx⟩, coord_alg D new ψ F.map hψ]
        by_cases hCx : C ⟨x.1, hx⟩
        · rw [hop _ hCx, hop _ hCx]
          exact proj_comm D P new F ht hΛ hc _ hast _
        · rw [hop0 _ hCx, hop0 _ hCx, map_zero]
      have e : τ (MonoidAlgebra.of (ZMod p) D.Hbar a - 1) = actRep D a - 1 := by
        rw [hτ, map_sub, map_one, Representation.asAlgebraHom_of]
      rw [e, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply,
        Module.End.one_apply, map_sub, key]
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]
  -- one factor of `Λ`
  have hstep : ∀ j ∈ Λ, ∀ l, ∀ θ ∈ aug p (lift j), ∀ d ∈ Δ l,
      ∃ e ∈ Δ (j :: l), τ op e = τ op (τ θ d) := by
    intro j hj l θ hθ
    induction hθ using Submodule.span_induction with
    | mem θ hθ =>
      obtain ⟨a, ha, rfl⟩ := hθ
      have hast : a ∈ stab Λ := lift_le_stab j Λ ha
      have e : τ (MonoidAlgebra.of (ZMod p) D.Hbar a - 1) = actRep D a - 1 := by
        rw [hτ, map_sub, map_one, Representation.asAlgebraHom_of]
      intro d hd
      induction hd using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨u, hw, g, hug, hgc, hgq, hgl⟩ := hd
        obtain ⟨ah, e', hc', hah, hHc, heq, -, hproj⟩ := hcomm u d g a hw hug hgc hgq hast
        refine ⟨e', Submodule.subset_span ⟨fun x => ⁅ah x, u x⁆,
          fun c => ⟨hc' c, hHc c, heq c⟩, ⁅a, g⁆, fun x => ?_, comm_mem_cent hast hgc,
          fun x hx => F.quiet_comm P Λ (hfull x hx) hast (hgq x hx), fun k hk => ?_⟩, ?_⟩
        · rw [map_commutatorElement, hah, hug]
          rfl
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact comm_mem_lift_right hj ha hgc
          · exact comm_mem_lift_left ha (hgl k hk)
        · refine hopext _ _ fun c x hx hCx => ?_
          rw [hproj c x hx hCx, e]
          congr 1
          change _ = ψ ⟨x.1, hx⟩ (actRep D a d c x - d c x)
          rw [map_sub, actRep_apply, hψ ⟨x.1, hx⟩]
      | zero => exact ⟨0, zero_mem _, by simp only [map_zero]⟩
      | add d1 d2 _ _ h1 h2 =>
        obtain ⟨e1, he1, q1⟩ := h1
        obtain ⟨e2, he2, q2⟩ := h2
        exact ⟨e1 + e2, add_mem he1 he2, by simp only [map_add, q1, q2]⟩
      | smul r d _ h =>
        obtain ⟨e1, he1, q1⟩ := h
        exact ⟨r • e1, Submodule.smul_mem _ r he1, by simp only [map_smul, q1]⟩
    | zero =>
      exact fun d _ => ⟨0, zero_mem _, by simp only [map_zero, LinearMap.zero_apply]⟩
    | add a b _ _ ha hb =>
      intro d hd
      obtain ⟨e1, he1, q1⟩ := ha d hd
      obtain ⟨e2, he2, q2⟩ := hb d hd
      exact ⟨e1 + e2, add_mem he1 he2,
        by simp only [map_add, LinearMap.add_apply, q1, q2]⟩
    | smul r a _ h =>
      intro d hd
      obtain ⟨e1, he1, q1⟩ := h d hd
      exact ⟨r • e1, Submodule.smul_mem _ r he1,
        by simp only [map_smul, LinearMap.smul_apply, q1]⟩
  -- all the factors of `Λ`
  have hlist : ∀ l : List (Factors D.Hbar), (∀ j ∈ l, j ∈ Λ) →
      ∃ d ∈ Δ l, τ op d = τ op (τ (l.map (F.omega P)).prod δ0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨δ0, Submodule.subset_span ⟨s0, hw0, s, hs0, hsc, hsq,
        fun j hj => absurd hj List.not_mem_nil⟩, ?_⟩
      rw [List.map_nil, List.prod_nil, hτ, map_one, Module.End.one_apply]
    | cons j l ih =>
      intro hl
      have hj := hl j List.mem_cons_self
      obtain ⟨d, hd, q⟩ := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
      obtain ⟨e, he, q'⟩ := hstep j hj l _ (F.omega_mem P j) d hd
      refine ⟨e, he, ?_⟩
      rw [q', hopcomm j _ (F.omega_mem P j), q, ← hopcomm j _ (F.omega_mem P j),
        List.map_cons, List.prod_cons]
      congr 1
      rw [hτ, map_mul, Module.End.mul_apply]
  obtain ⟨df, hdf, qf⟩ := hlist Λ.toList fun j hj => Finset.mem_toList.mp hj
  have hdz : τ op df = τ op D.zstar := by
    rw [qf]
    refine hopext _ _ fun c x hx hCx => ?_
    have e : ψ ⟨x.1, hx⟩ (τ (Λ.toList.map (F.omega P)).prod δ0 c x) =
        proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ (δ0 c x)) := by
      rw [hτ, coord_alg D new ψ F.map hψ]
      rfl
    rw [e, proj_of_mem D P new F ht hΛ hc _ (proj_mem D P new F ht hΛ hc _ _),
      hz c x hx hCx]
  -- the discrepancies of good pairs for all of `Λ` are, after the operator, witnesses
  have hfinal : ∃ μ : ZMod p, μ ≠ 0 ∧ ∀ d ∈ Δ Λ.toList,
      ∃ v ∈ witnessSpace D, τ op v = μ • τ op d := by
    rcases F.exists_core P Λ ht hΛ hc hirr hQ with htriv | ⟨I, hI, n, hm, hnc, hnq, hsum⟩
    · refine ⟨1, one_ne_zero, fun d hd => ⟨d, ?_, (one_smul _ _).symm⟩⟩
      refine (Submodule.span_le.mpr ?_ : Δ Λ.toList ≤ witnessSpace D) hd
      rintro d ⟨u, hw, g, hug, hgc, -, hgl⟩
      refine (mem_witnessSpace D).mpr ⟨u, fun x a => ?_, hw⟩
      rw [hug x]
      by_cases hx : new x
      · refine (ψ ⟨x, hx⟩).injective ?_
        rw [hψ ⟨x, hx⟩]
        exact act_trivial D P new F ht hΛ hc ⟨x, hx⟩
          (fun j hj => hgl j (Finset.mem_toList.mpr hj))
          (fun hne => htriv ⟨⟨x, hx⟩, hne⟩ g hgc) _
      · have := hold x hx
        exact Subsingleton.elim _ _
    set m := Fintype.card I with hmI
    refine ⟨-((m : ZMod p) * (m : ZMod p)), neg_ne_zero.mpr (mul_ne_zero hm hm),
      fun d hd => ?_⟩
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨u, hw, g, hug, hgc, hgq, hgl⟩ := hd
      have hone : ∀ i : I, ∃ v ∈ witnessSpace D,
          τ op v = (m : ZMod p) • τ op (actRep D (n i) d - d) := by
        intro i
        have hnst : n i ∈ stab Λ := cent_le_stab Λ (hnc i)
        obtain ⟨ah, e, hc', hah, hHc, heq, hπc, hproj⟩ :=
          hcomm u d g (n i) hw hug hgc hgq hnst
        let v : ∀ c, D.Vloc c := fun c x => ∑ k ∈ Finset.range m,
          (D.π x.1 (hc' c x)) ^ k • e c x
        have hv : Witness D (fun x => ⁅ah x, u x⁆ ^ m) v := by
          intro c
          refine ⟨hc' c ^ m, pow_mem (hHc c) _, funext fun x => ?_⟩
          have h1 : ⁅ah x.1, u x.1⁆ =
              D.ι x.1 (Multiplicative.ofAdd (e c x)) * hc' c x := congrFun (heq c) x
          change ⁅ah x.1, u x.1⁆ ^ m = D.ι x.1 (Multiplicative.ofAdd (v c x)) * hc' c x ^ m
          rw [h1]
          exact D.ι_mul_pow x.1 (e c x) (hc' c x) m
        refine ⟨v, (mem_witnessSpace D).mpr ⟨_, fun x a => ?_, hv⟩, ?_⟩
        · have h1 : D.π x (⁅ah x, u x⁆ ^ m) =
              ((⁅n i, g⁆ ^ m : D.Hbar) : ∀ x, D.Q x) x := by
            rw [map_pow, map_commutatorElement, hah, hug]
            rfl
          rw [h1]
          by_cases hx : new x
          · refine (ψ ⟨x, hx⟩).injective ?_
            rw [hψ ⟨x, hx⟩]
            exact act_trivial_comm D P new F ht hΛ hc ⟨x, hx⟩ (hnc i)
              (fun j hj => hgl j (Finset.mem_toList.mpr hj)) m
              (fun hne => hnq i g hgc ⟨⟨x, hx⟩, hne⟩) _
          · have := hold x hx
            exact Subsingleton.elim _ _
        · rw [← map_smul]
          refine hopext _ _ fun c x hx hCx => ?_
          have hwst : ⁅n i, g⁆ ∈ stab Λ := cent_le_stab Λ (comm_mem_cent hnst hgc)
          have hwq : F.Quiet P Λ ⟨x.1, hx⟩ ⁅n i, g⁆ :=
            F.quiet_comm P Λ (hfull _ hCx) hnst (hgq _ hCx)
          have h1 : ∀ (k : ℕ) (y : D.A x.1),
              proj D P new F Λ ⟨x.1, hx⟩
                  (ψ ⟨x.1, hx⟩ ((D.π x.1 (hc' c x)) ^ k • y)) =
                proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ y) := by
            intro k y
            have h2 : (D.π x.1 (hc' c x)) ^ k =
                ((⁅n i, g⁆ ^ k : D.Hbar) : ∀ x, D.Q x) x.1 := by
              rw [hπc c x]
              rfl
            rw [h2, hψ ⟨x.1, hx⟩]
            have hqk : ∀ j : ℕ, F.Quiet P Λ ⟨x.1, hx⟩ (⁅n i, g⁆ ^ j) := by
              intro j
              induction j with
              | zero =>
                intro z _
                rw [pow_zero, F.apply_map_one]
              | succ j ih =>
                rw [pow_succ]
                exact F.quiet_mul P Λ ih hwq
            exact proj_quiet D P new F ht hΛ hc _ (pow_mem hwst k) (hqk k) _
          have h3 : ψ ⟨x.1, hx⟩ (((m : ZMod p) • (actRep D (n i) d - d)) c x) =
              (m : ZMod p) • (ρ (F.map ⟨x.1, hx⟩ (n i)) (ψ ⟨x.1, hx⟩ (d c x)) -
                ψ ⟨x.1, hx⟩ (d c x)) := by
            change ψ ⟨x.1, hx⟩ ((m : ZMod p) • (actRep D (n i) d c x - d c x)) = _
            rw [map_smul, map_sub, actRep_apply, hψ ⟨x.1, hx⟩]
          rw [h3, map_smul, ← hproj c x hx hCx]
          change proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ (∑ k ∈ Finset.range m,
            (D.π x.1 (hc' c x)) ^ k • e c x)) = _
          rw [map_sum, map_sum, Finset.sum_congr rfl fun k _ => h1 k (e c x),
            Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      choose v hv hvq using hone
      refine ⟨∑ i, v i, Submodule.sum_mem _ fun i _ => hv i, ?_⟩
      have hzero : τ op (∑ i, actRep D (n i) d) = τ op 0 := by
        refine hopext _ _ fun c x hx hCx => ?_
        have h1 : ψ ⟨x.1, hx⟩ ((∑ i, actRep D (n i) d) c x) =
            ∑ i, ρ (F.map ⟨x.1, hx⟩ (n i)) (ψ ⟨x.1, hx⟩ (d c x)) := by
          rw [Finset.sum_apply, Finset.sum_apply, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [actRep_apply, hψ ⟨x.1, hx⟩]
        rw [h1, map_sum, Finset.sum_congr rfl fun i _ =>
          proj_comm D P new F ht hΛ hc _ (cent_le_stab Λ (hnc i)) _]
        rw [hsum ⟨⟨x.1, hx⟩, hC _ hCx⟩ _ (proj_mem D P new F ht hΛ hc _ _)]
        change 0 = proj D P new F Λ ⟨x.1, hx⟩ (ψ ⟨x.1, hx⟩ 0)
        rw [map_zero, map_zero]
      have h1 : ∑ i, (actRep D (n i) d - d) = (∑ i, actRep D (n i) d) - (m : ZMod p) • d := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
      rw [map_sum, Finset.sum_congr rfl fun i _ => hvq i, ← Finset.smul_sum, ← map_sum, h1,
        map_sub, hzero, map_zero, zero_sub, map_smul, smul_neg, smul_smul, neg_smul]
    | zero => exact ⟨0, zero_mem _, by simp only [map_zero, smul_zero]⟩
    | add d1 d2 _ _ h1 h2 =>
      obtain ⟨v1, hv1, q1⟩ := h1
      obtain ⟨v2, hv2, q2⟩ := h2
      exact ⟨v1 + v2, add_mem hv1 hv2, by simp only [map_add, q1, q2, smul_add]⟩
    | smul r d _ h =>
      obtain ⟨v, hv, q⟩ := h
      exact ⟨r • v, Submodule.smul_mem _ r hv, by
        rw [map_smul, q, map_smul, smul_comm]⟩
  obtain ⟨μ, hμ, h⟩ := hfinal
  obtain ⟨v, hv, q⟩ := h df hdf
  have h1 : μ • τ op D.zstar ∈ witnessSpace D := by
    rw [← hdz, ← q]
    exact asAlgebraHom_mem D op hv
  have h2 := Submodule.smul_mem _ μ⁻¹ h1
  rwa [inv_smul_smul₀ hμ] at h2

end New

/-! ## The pinned intermediate instance -/

section Pinned

variable {p : ℕ} [Fact p.Prime] (D : ShiftedForm p) (new : D.J.X → Prop)

/-- A pinned global tuple. Let `W x` be a proper subgroup of the quotient domain, for every
variable `x` of a set `Kept` of new variables, such that the elements of `H̄` that are trivial at
the new variable `u0` lie in `W x` at `x`. Then some global tuple has its image in `H̄`, trivial
at `u0`, and its discrepancies agree with `z*` on the kept variables. -/
theorem exists_kept_witness (R k₀ k : ℕ) (hR : 2 ≤ R) (hk : k₀ + R + 1 ≤ k)
    (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsolve : CohSolves 𝒦 R k₀) (har : D.J.Arity R) (S : D.J.Family)
    (hS : D.J.IsCohFamily k S)
    (hmal : ∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U)
    (hrel : ∀ c, D.J.rel c = S (D.J.scope c))
    (hscopes : ∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U)
    [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)]
    (hbar : (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    (hQK : ∀ x, 𝒦 (D.Q x)) (holdK : ∀ x, ¬ new x → 𝒦 (D.J.K x))
    (hnewK : ∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → 𝒦 M)
    (u0 : {x // new x}) (Kept : D.J.X → Prop) (hKept : ∀ x, Kept x → new x)
    (W : ∀ x, Subgroup (D.Q x))
    (hW : ∀ x, Kept x → ∀ q ∈ D.Hbar, q u0.1 = 1 → q x ∈ W x)
    (hWne : ∀ x, Kept x → W x ≠ ⊤)
    (hstart : ∃ z ∈ S {u0.1}, D.π u0.1 (z ⟨u0.1, Finset.mem_singleton_self u0.1⟩) = 1) :
    ∃ (s0 : D.J.Assignment) (δ0 : ∀ c, D.Vloc c) (s : D.Hbar),
      (∀ x, D.π x (s0 x) = (s : ∀ x, D.Q x) x) ∧ Witness D s0 δ0 ∧
        (s : ∀ x, D.Q x) u0.1 = 1 ∧
        ∀ (c : D.J.C) (x : D.J.scope c), Kept x.1 → δ0 c x = D.zstar c x := by
  classical
  obtain ⟨z, hz, hπz⟩ := hstart
  set z0 : D.J.K u0.1 := z ⟨u0.1, Finset.mem_singleton_self u0.1⟩ with hz0
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set S1 := PinningAux.sliceFamily D.J u0.1 z0 S with hS1
  have hS1c := PinningAux.slice_isCoh D.J u0.1 z0 hS
  have hRn : R ≤ n := by omega
  have hins : ∀ U : Finset D.J.X, U.card ≤ n → (insert u0.1 U).card ≤ n + 1 := fun U hU =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hU)
  -- the pinned family is non-empty at every small set
  have h0 : (S1 ∅).Nonempty := by
    have h1 : ∃ u ∈ S (insert u0.1 ∅),
        u ⟨u0.1, Finset.mem_insert_self u0.1 ∅⟩ = z0 := by
      have key : ∀ (W : Finset D.J.X) (e : W = {u0.1}) (hm : u0.1 ∈ W),
          ∃ u ∈ S W, u ⟨u0.1, hm⟩ = z0 := by
        rintro W rfl hm
        exact ⟨z, hz, rfl⟩
      exact key _ rfl _
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨_, u, hu, rfl, e⟩
  have hne : ∀ U : Finset D.J.X, U.card ≤ n → (S1 U).Nonempty := by
    intro U hU
    obtain ⟨s, hs⟩ := h0
    obtain ⟨t', ht', -⟩ := hS1c.exists_extension U ∅ (Finset.empty_subset U) hU s hs
    exact ⟨t', ht'⟩
  have hsub : ∀ U : Finset D.J.X, U.card ≤ n → ∀ v ∈ S1 U, v ∈ S U := by
    rintro U hU v ⟨u, hu, rfl, -⟩
    exact hS.restrict_mem _ _ (Finset.subset_insert u0.1 U) (hins U hU) u hu
  have hm1 : ∀ U : Finset D.J.X, U.card ≤ n → ∀ a ∈ S1 U, ∀ b ∈ S1 U, ∀ c ∈ S1 U,
      a * b⁻¹ * c ∈ S1 U := by
    rintro U hU _ ⟨a, ha, rfl, ea⟩ _ ⟨b, hb, rfl, eb⟩ _ ⟨c, hc, rfl, ec⟩
    refine ⟨a * b⁻¹ * c, hmal _ (hins U hU) a ha b hb c hc, rfl, ?_⟩
    change a ⟨u0.1, Finset.mem_insert_self u0.1 U⟩ *
      (b ⟨u0.1, Finset.mem_insert_self u0.1 U⟩)⁻¹ *
      c ⟨u0.1, Finset.mem_insert_self u0.1 U⟩ = z0
    rw [ea, eb, ec, mul_inv_cancel, one_mul]
  -- the subgroups on the kept variables
  let Pre : ∀ x, Subgroup (D.J.K x) := fun x => ⨅ _ : Kept x, (W x).comap (D.π x)
  have hPre : ∀ x (y : D.J.K x), y ∈ Pre x ↔ (Kept x → D.π x y ∈ W x) := by
    intro x y
    simp only [Pre, Subgroup.mem_iInf, Subgroup.mem_comap]
  have hPmem : ∀ U : Finset D.J.X, U.card ≤ R → ∀ v ∈ S1 U, ∀ x : U, v x ∈ Pre x.1 := by
    rintro U hU _ ⟨u, hu, rfl, hux⟩ x
    refine (hPre _ _).mpr fun hkx => ?_
    have hpair : ({x.1, u0.1} : Finset D.J.X).card ≤ R :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]; exact hR)
    obtain ⟨c, hc⟩ := hscopes _ hpair
    have hsubc : D.J.scope c ⊆ insert u0.1 U := by
      rw [hc]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_insert_of_mem x.2
      · rw [Finset.mem_singleton.mp hy]
        exact Finset.mem_insert_self _ _
    have hmemc := hS.restrict_mem _ _ hsubc (hins U (hU.trans hRn)) u hu
    rw [← hrel c, D.rel_eq c] at hmemc
    obtain ⟨g, hg, eg⟩ := hmemc
    have hxc : x.1 ∈ D.J.scope c := by
      rw [hc]
      exact Finset.mem_insert_self _ _
    have huc : u0.1 ∈ D.J.scope c := by
      rw [hc]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmem : (fun y : D.J.scope c => D.π y.1 (g y)) ∈
        (fun (h : ∀ x, D.Q x) (y : D.J.scope c) => h y.1) '' (D.Hbar : Set (∀ x, D.Q x)) := by
      rw [← D.proj_Hc c]
      exact ⟨g, hg, rfl⟩
    obtain ⟨q, hq, eq⟩ := hmem
    have hπ : ∀ (y : D.J.X) (hy : y ∈ D.J.scope c),
        D.π y (u ⟨y, hsubc hy⟩) = q y := by
      intro y hy
      have h1 : D.ι y (Multiplicative.ofAdd (D.zstar c ⟨y, hy⟩)) * g ⟨y, hy⟩ =
          u ⟨y, hsubc hy⟩ := congrFun eg ⟨y, hy⟩
      have h2 : D.π y (D.ι y (Multiplicative.ofAdd (D.zstar c ⟨y, hy⟩))) = 1 := by
        have h3 : D.ι y (Multiplicative.ofAdd (D.zstar c ⟨y, hy⟩)) ∈ (D.π y).ker := by
          rw [← D.range_ι]
          exact ⟨_, rfl⟩
        exact h3
      rw [← h1, map_mul, h2, one_mul]
      exact (congrFun eq ⟨y, hy⟩).symm
    have h1 : q u0.1 = 1 := by
      rw [← hπ u0.1 huc]
      have h2 : u ⟨u0.1, hsubc huc⟩ = z0 := hux
      rw [h2]
      exact hπz
    have h4 : q x.1 ∈ W x.1 := hW x.1 hkx q hq h1
    change D.π x.1 (u ⟨x.1, _⟩) ∈ W x.1
    rw [hπ x.1 hxc]
    exact h4
  -- the intermediate instance
  let φ : ∀ x, D.J.K x →* D.J.K x × D.Q x := fun x =>
    if new x ∧ ¬ Kept x then MonoidHom.prod 1 (D.π x)
    else MonoidHom.prod (MonoidHom.id _) 1
  have hφ1 : ∀ x, new x ∧ ¬ Kept x → φ x = MonoidHom.prod 1 (D.π x) := fun x h => if_pos h
  have hφ2 : ∀ x, ¬ (new x ∧ ¬ Kept x) → φ x = MonoidHom.prod (MonoidHom.id _) 1 :=
    fun x h => if_neg h
  have hφπ : ∀ x (a b : D.J.K x), φ x a = φ x b → D.π x a = D.π x b ∧
      (¬ (new x ∧ ¬ Kept x) → a = b) := by
    intro x a b h
    by_cases hx : new x ∧ ¬ Kept x
    · rw [hφ1 x hx] at h
      exact ⟨congrArg Prod.snd h, fun h' => absurd hx h'⟩
    · rw [hφ2 x hx] at h
      have : a = b := congrArg Prod.fst h
      exact ⟨by rw [this], fun _ => this⟩
  let M : D.J.X → Type := fun x => (Pre x).map (φ x)
  let : ∀ x : (D.J.pin u0.1 z0).X, Fintype (M x) := fun x =>
    Fintype.ofFinite ((Pre (show D.J.X from x)).map (φ (show D.J.X from x)))
  let α : ∀ x, D.J.K x → M x := fun x y =>
    if hy : y ∈ Pre x then ⟨φ x y, Subgroup.mem_map_of_mem _ hy⟩ else 1
  have hα : ∀ x (y : D.J.K x), y ∈ Pre x → (α x y : D.J.K x × D.Q x) = φ x y := by
    intro x y hy
    simp only [α, dif_pos hy]
  let rel' : ∀ T : {T : Finset D.J.X // T.card ≤ R}, Set (∀ x : T.1, M x.1) := fun T =>
    (fun (v : D.J.Local T.1) (x : T.1) => α x.1 (v x)) '' S1 T.1
  set Jm := (D.J.pin u0.1 z0).reDomain M {T : Finset D.J.X // T.card ≤ R} (fun T => T.1) rel'
    with hJm
  have hcos : Jm.IsCoset := by
    intro (T : {T : Finset D.J.X // T.card ≤ R})
    have hTn : T.1.card ≤ n := T.2.trans hRn
    obtain ⟨H, g, e⟩ := MaltsevClosure.exists_coset_of_maltsev (rel' T)
      ((hne _ hTn).image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
      refine ⟨a * b⁻¹ * c, hm1 _ hTn a ha b hb c hc, funext fun x => Subtype.ext ?_⟩
      have h1 := hPmem T.1 T.2 a ha x
      have h2 := hPmem T.1 T.2 b hb x
      have h3 := hPmem T.1 T.2 c hc x
      have h4 : a x * (b x)⁻¹ * c x ∈ Pre x.1 := mul_mem (mul_mem h1 (inv_mem h2)) h3
      change (α x.1 (a x * (b x)⁻¹ * c x) : D.J.K x.1 × D.Q x.1) =
        (α x.1 (a x) : D.J.K x.1 × D.Q x.1) * (α x.1 (b x) : D.J.K x.1 × D.Q x.1)⁻¹ *
          (α x.1 (c x) : D.J.K x.1 × D.Q x.1)
      rw [hα _ _ h4, hα _ _ h1, hα _ _ h2, hα _ _ h3, map_mul, map_mul, map_inv])
    exact ⟨H, g, e⟩
  have hover : Jm.Over 𝒦 := by
    intro (x : D.J.X)
    change 𝒦 ((Pre x).map (φ x))
    by_cases hx : new x ∧ ¬ Kept x
    · have htop : Pre x = ⊤ := top_le_iff.mp fun y _ =>
        (hPre x y).mpr fun hk => absurd hk hx.2
      let f : (Pre x).map (φ x) →* D.Q x :=
        (MonoidHom.snd _ _).comp ((Pre x).map (φ x)).subtype
      have hinj : Function.Injective f := by
        rintro ⟨_, a, _, rfl⟩ ⟨_, b, _, rfl⟩ h
        refine Subtype.ext ?_
        change φ x a = φ x b
        change (φ x a).2 = (φ x b).2 at h
        rw [hφ1 x hx] at h ⊢
        exact Prod.ext rfl h
      have hsurj : Function.Surjective f := by
        intro q
        obtain ⟨y, hy⟩ := D.π_surjective x q
        refine ⟨⟨φ x y, Subgroup.mem_map_of_mem _ (htop ▸ Subgroup.mem_top y)⟩, ?_⟩
        change (φ x y).2 = q
        rw [hφ1 x hx]
        exact hy
      exact hiso _ _ (hQK x) ⟨(MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩
    · have hinj : Function.Injective (φ x) := fun a b h => (hφπ x a b h).2 hx
      refine hiso (Pre x) _ ?_ ⟨(Pre x).equivMapOfInjective (φ x) hinj⟩
      by_cases hK : Kept x
      · refine hnewK x (hKept x hK) _ fun htop => ?_
        refine hWne x hK (top_le_iff.mp fun q _ => ?_)
        obtain ⟨y, hy⟩ := D.π_surjective x q
        rw [← hy]
        exact (hPre x y).mp (htop ▸ Subgroup.mem_top y) hK
      · have hold : ¬ new x := fun h => hx ⟨h, hK⟩
        have htop : Pre x = ⊤ := top_le_iff.mp fun y _ =>
          (hPre x y).mpr fun h => absurd h hK
        exact hiso (D.J.K x) _ (holdK x hold)
          ⟨(Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr htop.symm)⟩
  have hJar : Jm.Arity R := fun T => T.2
  have hJacc : Jm.Accepts k₀ := by
    have h1 : Jm.IsCohFamily n (Instance.imageFamily (J := D.J.pin u0.1 z0) α S1) :=
      isCohFamily_image (D.J.pin u0.1 z0) M {T : Finset D.J.X // T.card ≤ R}
        (fun T => T.1) rel' α hS1c fun _ v hv => ⟨v, hv, rfl⟩
    have h2 := PinningAux.cohFamily_mono Jm (show k₀ ≤ n by omega) h1
    exact PinningAux.accepts_of_family Jm h2 (h0.image _)
  obtain ⟨sm, hsm⟩ := hsolve.2 Jm hcos hover hJar hJacc
  -- lift the solution
  have hlift : ∀ x, ∃ y ∈ Pre x, φ x y = (sm x : D.J.K x × D.Q x) := fun x => (sm x).2
  choose s0 hs0P hs0 using hlift
  have hagree : ∀ T : Finset D.J.X, T.card ≤ R → ∃ v ∈ S1 T, ∀ x : T,
      D.π x.1 (s0 x.1) = D.π x.1 (v x) ∧ (¬ (new x.1 ∧ ¬ Kept x.1) → s0 x.1 = v x) := by
    intro T hT
    obtain ⟨v, hv, e⟩ := hsm ⟨T, hT⟩
    refine ⟨v, hv, fun x => hφπ x.1 _ _ ?_⟩
    have h1 : α x.1 (v x) = sm x.1 := congrFun e x
    rw [hs0, ← h1, hα _ _ (hPmem T hT v hv x)]
  have hsH : (fun x => D.π x (s0 x)) ∈ D.Hbar := by
    have h1 : (fun x => D.π x (s0 x)) ∈ (D.J.quotInst D.Q D.π S R).Sol := by
      intro c
      rcases c with c | U
      · obtain ⟨v, hv, h⟩ := hagree (D.J.scope c) (har c)
        refine ⟨v, hsub _ ((har c).trans hRn) v hv, funext fun x => ?_⟩
        exact ((h x).1).symm
      · obtain ⟨v, hv, h⟩ := hagree U.1 U.2
        refine ⟨v, hsub _ (U.2.trans hRn) v hv, funext fun x => ?_⟩
        exact ((h x).1).symm
    rw [hbar] at h1
    exact h1
  have hc : ∀ c : D.J.C, ∃ δ : D.Vloc c, (∃ h ∈ D.Hc c,
      D.J.proj (D.J.scope c) s0 = D.incl c δ * h) ∧
      ∀ x : D.J.scope c, ¬ (new x.1 ∧ ¬ Kept x.1) → δ x = D.zstar c x := by
    intro c
    obtain ⟨v, hv, hag⟩ := hagree (D.J.scope c) (har c)
    have hvS := hsub _ ((har c).trans hRn) v hv
    rw [← hrel c, D.rel_eq c] at hvS
    obtain ⟨g, hg, eg⟩ := hvS
    have hev : ∀ x : D.J.scope c,
        D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) * g x = v x := fun x => congrFun eg x
    have hδ : ∀ x : D.J.scope c, ∃ δ : D.A x.1,
        D.ι x.1 (Multiplicative.ofAdd δ) * g x = s0 x.1 := by
      intro x
      have h1 : s0 x.1 * (g x)⁻¹ ∈ (D.π x.1).ker := by
        have h2 : D.π x.1 (D.ι x.1 (Multiplicative.ofAdd (D.zstar c x))) = 1 := by
          have h3 : D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) ∈ (D.π x.1).ker := by
            rw [← D.range_ι]
            exact ⟨_, rfl⟩
          exact h3
        rw [MonoidHom.mem_ker, map_mul, map_inv, (hag x).1, ← hev x, map_mul, h2, one_mul,
          mul_inv_cancel]
      rw [← D.range_ι] at h1
      obtain ⟨b, hb⟩ := h1
      refine ⟨b.toAdd, ?_⟩
      rw [ofAdd_toAdd, hb, inv_mul_cancel_right]
    choose δ hδ using hδ
    refine ⟨δ, ⟨g, hg, funext fun x => (hδ x).symm⟩, fun x hx => ?_⟩
    have h1 : D.ι x.1 (Multiplicative.ofAdd (δ x)) * g x =
        D.ι x.1 (Multiplicative.ofAdd (D.zstar c x)) * g x := by
      rw [hδ x, hev x, (hag x).2 hx]
    exact Multiplicative.ofAdd.injective (D.ι_injective x.1 (mul_right_cancel h1))
  choose δ0 hδw hδz using hc
  refine ⟨s0, δ0, ⟨_, hsH⟩, fun _ => rfl, hδw, ?_, fun c x hk => ?_⟩
  · obtain ⟨v, hv, h⟩ := hagree {u0.1} (by rw [Finset.card_singleton]; omega)
    obtain ⟨w, hw, e, hwz⟩ := hv
    have h1 : v ⟨u0.1, Finset.mem_singleton_self u0.1⟩ = z0 := by
      rw [← e]
      exact hwz
    change D.π u0.1 (s0 u0.1) = 1
    rw [(h ⟨u0.1, Finset.mem_singleton_self u0.1⟩).1, h1, hπz]
  · exact hδz c x fun h => h.2 hk

/-- For a set of factors `Λ`, a pinned global tuple: its image lies in `H̄`, it is trivial at the
pinned variable, and its discrepancies agree with `z*` wherever `Λ` carries a non-zero piece. -/
theorem exists_pinned_witness {Q : Type} [Group Q] [Finite Q] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] {ρ : Representation (ZMod p) Q V} (P : Projectors p ρ)
    (R k₀ k : ℕ) (hR : 2 ≤ R) (hk : k₀ + R + 1 ≤ k)
    (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsolve : CohSolves 𝒦 R k₀) (har : D.J.Arity R) (S : D.J.Family)
    (hS : D.J.IsCohFamily k S)
    (hmal : ∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U)
    (hrel : ∀ c, D.J.rel c = S (D.J.scope c))
    (hscopes : ∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U)
    [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)]
    (hbar : (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    (F : Family D.Hbar Q {x // new x}) (θ : ∀ x : {x // new x}, D.Q x.1 ≃* Q)
    (hF : ∀ (x : {x // new x}) (g : D.Hbar), F.map x g = θ x ((g : ∀ x, D.Q x) x.1))
    (hQK : ∀ x, 𝒦 (D.Q x)) (holdK : ∀ x, ¬ new x → 𝒦 (D.J.K x))
    (hnewK : ∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → 𝒦 M)
    {t : ℕ} (ht0 : 0 < t) (ht : ∀ T, P.piece T ≠ ⊥ → T.card = t)
    {Λ : Finset (Factors D.Hbar)} (hΛ : Λ.card = t) (u0 : {x // new x})
    (hu0 : P.piece (F.back u0 Λ) ≠ ⊥)
    (hstart : ∃ z ∈ S {u0.1}, D.π u0.1 (z ⟨u0.1, Finset.mem_singleton_self u0.1⟩) = 1) :
    ∃ (s0 : D.J.Assignment) (δ0 : ∀ c, D.Vloc c) (s : D.Hbar),
      (∀ x, D.π x (s0 x) = (s : ∀ x, D.Q x) x) ∧ Witness D s0 δ0 ∧ F.map u0 s = 1 ∧
        ∀ (c : D.J.C) (x : D.J.scope c) (hx : new x.1),
          P.piece (F.back ⟨x.1, hx⟩ Λ) ≠ ⊥ → δ0 c x = D.zstar c x := by
  classical
  have hf : ∀ y : {x // new x}, P.piece (F.back y Λ) ≠ ⊥ → F.Full y Λ := fun y hy =>
    F.full_of_card ((ht _ hy).trans hΛ.symm)
  let Kept : D.J.X → Prop := fun x => ∃ h : new x, P.piece (F.back ⟨x, h⟩ Λ) ≠ ⊥
  let W : ∀ x, Subgroup (D.Q x) := fun x =>
    ⨅ (h : new x) (_ : P.piece (F.back ⟨x, h⟩ Λ) ≠ ⊥),
      (cent (F.back ⟨x, h⟩ Λ)).comap (θ ⟨x, h⟩).toMonoidHom
  have hW : ∀ x, Kept x → ∀ q ∈ D.Hbar, q u0.1 = 1 → q x ∈ W x := by
    intro x _ q hq h1
    refine Subgroup.mem_iInf.mpr fun h => Subgroup.mem_iInf.mpr fun hpc => ?_
    have hq0 : F.map u0 ⟨q, hq⟩ = 1 := by
      rw [hF]
      change θ u0 (q u0.1) = 1
      rw [h1, map_one]
    have hqc : (⟨q, hq⟩ : D.Hbar) ∈ cent Λ := F.comap_cent (hf u0 hu0)
      (show F.map u0 ⟨q, hq⟩ ∈ cent (F.back u0 Λ) from hq0 ▸ one_mem _)
    have h4 : F.map ⟨x, h⟩ ⟨q, hq⟩ ∈ cent (F.back ⟨x, h⟩ Λ) :=
      (F.map_cent (hf _ hpc)).le (Subgroup.mem_map_of_mem _ hqc)
    rw [hF] at h4
    exact h4
  have hWne : ∀ x, Kept x → W x ≠ ⊤ := by
    rintro x ⟨h, hpc⟩ htop
    have hT : (F.back ⟨x, h⟩ Λ).Nonempty := Finset.card_pos.mp (by rw [ht _ hpc]; exact ht0)
    refine cent_ne_top hT (top_le_iff.mp fun q _ => ?_)
    have h1 : (θ ⟨x, h⟩).symm q ∈ W x := htop ▸ Subgroup.mem_top _
    have h2 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h1 h) hpc
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h2
    exact h2
  obtain ⟨s0, δ0, s, h1, h2, h3, h4⟩ := exists_kept_witness D new R k₀ k hR hk 𝒦 hiso hsolve
    har S hS hmal hrel hscopes hbar hQK holdK hnewK u0 Kept (fun _ h => h.1) W hW hWne hstart
  refine ⟨s0, δ0, s, h1, h2, ?_, fun c x hx hpc => h4 c x ⟨hx, hpc⟩⟩
  rw [hF]
  change θ u0 ((s : ∀ x, D.Q x) u0.1) = 1
  rw [h3, map_one]

end Pinned

/-! ## The instance step -/

/-- An instance in shifted form with commuting factors on the new variables has a solution. -/
theorem shifted_sol {p : ℕ} [Fact p.Prime] (R k₀ k : ℕ) (hR : 2 ≤ R) (hk : k₀ + R + 1 ≤ k)
    (𝒦 : GroupClass)
    (hiso : ∀ (K K' : Type) [Group K] [Group K'], 𝒦 K → Nonempty (K ≃* K') → 𝒦 K')
    (hsolve : CohSolves 𝒦 R k₀) (D : ShiftedForm p) (har : D.J.Arity R) (S : D.J.Family)
    (hS : D.J.IsCohFamily k S)
    (hmal : ∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U)
    (hrel : ∀ c, D.J.rel c = S (D.J.scope c))
    (hscopes : ∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U)
    [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)]
    (hbar : (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPhaseA Q) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] [Nontrivial V] (ρ : Representation (ZMod p) Q V)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcomm : Projectors.Commuting ρ) (hnt : ∃ g ∈ derivedLimit Q, ρ g ≠ 1)
    (new : D.J.X → Prop) (θ : ∀ x : {x // new x}, D.Q x.1 ≃* Q)
    (ψ : ∀ x : {x // new x}, D.A x.1 ≃ₗ[ZMod p] V)
    (hψ : ∀ (x : {x // new x}) (q : D.Q x.1) (a : D.A x.1),
      ψ x (q • a) = ρ (θ x q) (ψ x a))
    (hold : ∀ x, ¬ new x → Subsingleton (D.A x))
    (hQK : ∀ x, 𝒦 (D.Q x)) (hQA : ∀ x, IsPhaseA (D.Q x))
    (holdK : ∀ x, ¬ new x → 𝒦 (D.J.K x))
    (hnewK : ∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → 𝒦 M)
    (hstart : ∀ x, new x → ∃ z ∈ S {x},
      D.π x (z ⟨x, Finset.mem_singleton_self x⟩) = 1) :
    D.J.Sol.Nonempty := by
  classical
  have : Fintype {x // new x} := Fintype.ofFinite _
  have hHA : IsPhaseA D.Hbar := lem_4_9_subdirect_proved D.Q hQA D.Hbar
  let F : Family D.Hbar Q {x // new x} :=
    { phaseA := hHA
      map := fun x => (θ x).toMonoidHom.comp ((Pi.evalMonoidHom D.Q x.1).comp D.Hbar.subtype)
      surj := fun x q => by
        obtain ⟨h, hh⟩ := D.Hbar_surjective x.1 ((θ x).symm q)
        refine ⟨h, ?_⟩
        change θ x ((h : ∀ x, D.Q x) x.1) = q
        have h1 : (h : ∀ x, D.Q x) x.1 = (θ x).symm q := hh
        rw [h1, MulEquiv.apply_symm_apply] }
  have hF : ∀ (x : {x // new x}) (g : D.Hbar), F.map x g = θ x ((g : ∀ x, D.Q x) x.1) :=
    fun _ _ => rfl
  have hψ' : ∀ (x : {x // new x}) (g : D.Hbar) (a : D.A x.1),
      ψ x ((g : ∀ x, D.Q x) x.1 • a) = ρ (F.map x g) (ψ x a) := fun x g a => by
    rw [hF]
    exact hψ x _ a
  obtain ⟨P⟩ := exists_projectors (p := p) (ρ := ρ) hQ hirr
  obtain ⟨t, ht0, ht⟩ := P.exists_size hirr hQ hcomm hnt
  have : Fintype (Factors D.Hbar) := Fintype.ofFinite _
  -- the blocks of every set of factors
  have hblocks : ∀ Λ : {Λ : Finset (Factors D.Hbar) // Λ.card = t},
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (blk : F.Active P Λ.1 → I)
        (e : I → MonoidAlgebra (ZMod p) (stab Λ.1)),
        (∀ x i, (F.blockRep P Λ.1 ht Λ.2 x).asAlgebraHom (e i) =
          if blk x = i then 1 else 0) ∧
        ∀ u0 x, blk x = blk u0 → ∀ s : D.Hbar, F.map u0.1 s = 1 →
          s ∈ cent Λ.1 ∧ F.Quiet P Λ.1 x.1 s := by
    intro Λ
    have : Fintype (F.Active P Λ.1) := Fintype.ofFinite _
    exact F.exists_blocks P Λ.1 ht Λ.2 hcomm hirr hQ
  choose I hI hD blk e hact hterm using hblocks
  let op : ∀ Λ, I Λ → MonoidAlgebra (ZMod p) D.Hbar := fun Λ i =>
    MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (stab Λ.1).subtype (e Λ i) *
      F.omegaSet P Λ.1
  -- the operator of a block on every index
  have hop : ∀ Λ i (x : {x // new x}) (v : V),
      Representation.asAlgebraHom (ρ.comp (F.map x)) (op Λ i) v =
        if ∃ h : P.piece (F.back x Λ.1) ≠ ⊥, blk Λ ⟨x, h⟩ = i then
          proj D P new F Λ.1 x v else 0 := by
    intro Λ i x v
    have hmem := proj_mem D P new F ht Λ.2 hcomm x v
    have h1 : Representation.asAlgebraHom (ρ.comp (F.map x)) (op Λ i) v =
        Representation.asAlgebraHom (ρ.comp (F.map x))
          (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (stab Λ.1).subtype (e Λ i))
          (proj D P new F Λ.1 x v) := by
      change Representation.asAlgebraHom (ρ.comp (F.map x)) (_ * _) v = _
      rw [map_mul]
      rfl
    rw [h1]
    by_cases hpc : P.piece (F.back x Λ.1) ≠ ⊥
    · have h2 : ∀ (r : MonoidAlgebra (ZMod p) (stab Λ.1))
          (w : P.piece (F.back x Λ.1)),
          Representation.asAlgebraHom (ρ.comp (F.map x))
              (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (stab Λ.1).subtype r) w.1 =
            ((F.blockRep P Λ.1 ht Λ.2 ⟨x, hpc⟩).asAlgebraHom r w).1 := by
        intro r w
        refine MonoidAlgebra.induction_on (motive := fun r =>
          Representation.asAlgebraHom (ρ.comp (F.map x))
              (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (stab Λ.1).subtype r) w.1 =
            ((F.blockRep P Λ.1 ht Λ.2 ⟨x, hpc⟩).asAlgebraHom r w).1) r
          (fun g => ?_) (fun a b ha hb => ?_) (fun s a ha => ?_)
        · have e1 : MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (stab Λ.1).subtype
              (MonoidAlgebra.of (ZMod p) (stab Λ.1) g) =
              MonoidAlgebra.of (ZMod p) D.Hbar g.1 := by
            simp [MonoidAlgebra.of_apply]
          rw [e1, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
          rfl
        · simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]
        · simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, ha]
      have h3 := h2 (e Λ i) ⟨_, hmem⟩
      rw [hact Λ ⟨x, hpc⟩ i] at h3
      refine h3.trans ?_
      by_cases hb : blk Λ ⟨x, hpc⟩ = i
      · rw [if_pos hb, if_pos ⟨hpc, hb⟩]
        rfl
      · rw [if_neg hb, if_neg fun ⟨_, h⟩ => hb h]
        rfl
    · rw [if_neg fun ⟨h, _⟩ => hpc h]
      have h0 : proj D P new F Λ.1 x v = 0 := by
        rw [not_not.mp hpc] at hmem
        exact (Submodule.mem_bot _).mp hmem
      rw [h0, map_zero]
  -- every block part of `z*` is a discrepancy
  have hpart : ∀ Λ i, Representation.asAlgebraHom (actRep D) (op Λ i) D.zstar ∈
      witnessSpace D := by
    intro Λ i
    by_cases hC : ∃ u0 : F.Active P Λ.1, blk Λ u0 = i
    · obtain ⟨u0, hu0⟩ := hC
      obtain ⟨s0, δ0, s, hs0, hw0, hs1, hz⟩ := exists_pinned_witness D new P R k₀ k hR hk 𝒦
        hiso hsolve har S hS hmal hrel hscopes hbar F θ hF hQK holdK hnewK ht0 ht Λ.2 u0.1
        u0.2 (hstart u0.1.1 u0.1.2)
      refine block_mem D P new F ψ hψ' hold ht Λ.2 hcomm hQ hirr (op Λ i)
        (fun x => ∃ h : P.piece (F.back x Λ.1) ≠ ⊥, blk Λ ⟨x, h⟩ = i)
        (fun x ⟨h, _⟩ => h) (fun x hx v => by rw [hop, if_pos hx])
        (fun x hx v => by rw [hop, if_neg hx]) s0 δ0 s hs0 hw0 ?_ ?_
        (fun c x hx ⟨h, _⟩ => hz c x hx h)
      · exact (hterm Λ u0 u0 rfl s hs1).1
      · rintro x ⟨h, hb⟩
        exact (hterm Λ u0 ⟨x, h⟩ (hb.trans hu0.symm) s hs1).2
    · have h0 : Representation.asAlgebraHom (actRep D) (op Λ i) D.zstar = 0 := by
        refine coord_ext D new ψ hold fun c x hx => ?_
        rw [coord_alg D new ψ F.map hψ', hop, if_neg fun ⟨h, hb⟩ => hC ⟨⟨_, h⟩, hb⟩]
        change 0 = ψ ⟨x.1, hx⟩ 0
        rw [map_zero]
      rw [h0]
      exact zero_mem _
  -- the block parts add up to `z*`
  have hsum : ∑ Λ, ∑ i, Representation.asAlgebraHom (actRep D) (op Λ i) D.zstar = D.zstar := by
    refine coord_ext D new ψ hold fun c x hx => ?_
    set y : {x // new x} := ⟨x.1, hx⟩ with hy
    set v : V := ψ y (D.zstar c x) with hv
    have h1 : ψ y ((∑ Λ, ∑ i, Representation.asAlgebraHom (actRep D) (op Λ i) D.zstar) c x) =
        ∑ Λ, ∑ i, Representation.asAlgebraHom (ρ.comp (F.map y)) (op Λ i) v := by
      simp only [Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun Λ _ => Finset.sum_congr rfl fun i _ =>
        coord_alg D new ψ F.map hψ' (op Λ i) D.zstar c x hx
    have h2 : ∀ Λ, ∑ i, Representation.asAlgebraHom (ρ.comp (F.map y)) (op Λ i) v =
        proj D P new F Λ.1 y v := by
      intro Λ
      by_cases hpc : P.piece (F.back y Λ.1) ≠ ⊥
      · rw [Finset.sum_eq_single (blk Λ ⟨y, hpc⟩)]
        · rw [hop, if_pos ⟨hpc, rfl⟩]
        · intro i _ hi
          rw [hop, if_neg fun ⟨_, h⟩ => hi h.symm]
        · exact fun h => absurd (Finset.mem_univ _) h
      · have h0 : proj D P new F Λ.1 y v = 0 := by
          have hmem := proj_mem D P new F ht Λ.2 hcomm y v
          rw [not_not.mp hpc] at hmem
          exact (Submodule.mem_bot _).mp hmem
        rw [h0]
        exact Finset.sum_eq_zero fun i _ => by rw [hop, if_neg fun ⟨h, _⟩ => hpc h]
    rw [h1, Finset.sum_congr rfl fun Λ _ => h2 Λ]
    refine Eq.trans ?_ (F.sum_omegaSet P hcomm ht y v)
    exact (Finset.sum_subtype _ (fun Λ => by
      rw [Finset.mem_powersetCard]
      exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩) fun Λ =>
        proj D P new F Λ y v).symm
  refine sol_of_mem D ?_
  have h1 : D.zstar ∈ witnessSpace D := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun Λ _ => Submodule.sum_mem _ fun i _ => hpart Λ i
  exact neg_mem h1

end RadicalAux

end CosetCSP
