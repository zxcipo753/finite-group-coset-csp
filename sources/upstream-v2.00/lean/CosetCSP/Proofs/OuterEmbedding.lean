/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.SocleStructure

/-!
# The embedding of the quotient by the socle into wreath products

Let `G` be a finite group with trivial solvable radical. Its socle is the direct product of its
simple direct factors. Sort the factors by isomorphism type, with representatives `E i` and
multiplicities `m i`. An element of `G` permutes the factors of each type, and between two factors it
induces an isomorphism, which read through fixed identifications with `E i` is an automorphism of
`E i`, well defined up to inner automorphisms on the socle. This gives an injective homomorphism from
`G ⧸ Soc(G)` into the product of the wreath products `Out(E i) ≀ Sym(m i)`.
-/

namespace CosetCSP

namespace OuterEmbeddingAux

open SocleStructureAux

variable {G : Type} [Group G] [Finite G]

/-- The elements which act on `F` by conjugation as some element of `F` does. -/
def innerOn (F : Subgroup G) : Subgroup G where
  carrier := {g | ∃ u ∈ F, ∀ x ∈ F, g * x * g⁻¹ = u * x * u⁻¹}
  one_mem' := ⟨1, one_mem F, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨u * v, mul_mem hu hv, fun x hx => ?_⟩
    have hmem : v * x * v⁻¹ ∈ F := mul_mem (mul_mem hv hx) (inv_mem hv)
    calc a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
      _ = u * (v * x * v⁻¹) * u⁻¹ := by rw [hb x hx, ha _ hmem]
      _ = u * v * x * (u * v)⁻¹ := by group
  inv_mem' := by
    rintro a ⟨u, hu, ha⟩
    refine ⟨u⁻¹, inv_mem hu, fun x hx => ?_⟩
    have hmem : u⁻¹ * x * u ∈ F := mul_mem (mul_mem (inv_mem hu) hx) hu
    have h1 : a * (u⁻¹ * x * u) * a⁻¹ = x := by
      rw [ha _ hmem]
      group
    calc a⁻¹ * x * a⁻¹⁻¹ = a⁻¹ * (a * (u⁻¹ * x * u) * a⁻¹) * a := by rw [h1, inv_inv]
      _ = u⁻¹ * x * u⁻¹⁻¹ := by group

/-- The socle acts on every simple direct factor by inner automorphisms of that factor. -/
theorem socle_le_innerOn (hG : solvRadical G = ⊥) (F : socleFactors G) :
    socle G ≤ innerOn F.1 := by
  refine (socle_le_iSup_factors hG).trans (iSup_le fun F' x hx => ?_)
  by_cases h : F' = F
  · subst h
    exact ⟨x, hx, fun _ _ => rfl⟩
  · refine ⟨1, one_mem _, fun y hy => ?_⟩
    have hc := part_commute hG h ⟨x, F'.2.1 hx⟩ ⟨y, F.2.1 hy⟩ hx hy
    have e : x * y = y * x := congrArg Subtype.val hc.eq
    rw [e, mul_inv_cancel_right, one_mul, inv_one, mul_one]

/-- An element which acts on a factor as an element of the factor does fixes the factor. -/
theorem factorPerm_of_innerOn {g : G} {F : socleFactors G} (hg : g ∈ innerOn F.1) :
    factorPerm g F = F := by
  obtain ⟨u, hu, h⟩ := hg
  refine Subtype.ext ?_
  change F.1.map (MulAut.conj g).toMonoidHom = F.1
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    change g * x * g⁻¹ ∈ F.1
    rw [h x hx]
    exact mul_mem (mul_mem hu hx) (inv_mem hu)
  · have hx : u⁻¹ * y * u ∈ F.1 := mul_mem (mul_mem (inv_mem hu) hy) hu
    refine ⟨u⁻¹ * y * u, hx, ?_⟩
    change g * (u⁻¹ * y * u) * g⁻¹ = y
    rw [h _ hx]
    group

section Types

variable {ι : Type} (E : ι → Type) [∀ i, Group (E i)] (m : ι → ℕ)
  (σ : (Σ i, Fin (m i)) ≃ socleFactors G) (φ : ∀ i j, E i ≃* (σ ⟨i, j⟩).1)
  (perm : ∀ i, G →* Equiv.Perm (Fin (m i)))
  (hperm : ∀ i g j, σ ⟨i, perm i g j⟩ = factorPerm g (σ ⟨i, j⟩))

include hperm

theorem conj_map_eq (i : ι) (g : G) (j : Fin (m i)) :
    (σ ⟨i, (perm i g)⁻¹ j⟩).1.map (MulAut.conj g).toMonoidHom = (σ ⟨i, j⟩).1 := by
  have h := hperm i g ((perm i g)⁻¹ j)
  rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

/-- The automorphism of `E i` that `g` induces from the factor at `(perm g)⁻¹ j` to the factor
at `j`. -/
noncomputable def twist (i : ι) (g : G) (j : Fin (m i)) : MulAut (E i) :=
  (φ i ((perm i g)⁻¹ j)).trans
    ((((MulAut.conj g).subgroupMap _).trans
      (MulEquiv.subgroupCongr (conj_map_eq m σ perm hperm i g j))).trans (φ i j).symm)

theorem twist_spec (i : ι) (g : G) (j : Fin (m i)) (x : E i) :
    ((φ i j (twist E m σ φ perm hperm i g j x)).1 : G) =
      g * (φ i ((perm i g)⁻¹ j) x).1 * g⁻¹ := by
  change ((φ i j ((φ i j).symm _)).1 : G) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem twist_mul (i : ι) (a b : G) (j : Fin (m i)) :
    twist E m σ φ perm hperm i (a * b) j =
      twist E m σ φ perm hperm i a j * twist E m σ φ perm hperm i b ((perm i a)⁻¹ j) := by
  refine MulEquiv.ext fun x => (φ i j).injective (Subtype.ext ?_)
  rw [MulAut.mul_apply, twist_spec, twist_spec, twist_spec]
  have h : (perm i (a * b))⁻¹ j = (perm i b)⁻¹ ((perm i a)⁻¹ j) := by
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  rw [h]
  group

/-- The homomorphism into the wreath product of the outer automorphism group of `E i` with the
symmetric group on the factors of type `i`. -/
noncomputable def toWreath (i : ι) :
    G →* Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
      (⊤ : Subgroup (Equiv.Perm (Fin (m i)))) :=
  MonoidHom.mk'
    (fun g => ⟨fun j => QuotientGroup.mk (twist E m σ φ perm hperm i g j),
      ⟨perm i g, Subgroup.mem_top _⟩⟩)
    fun a b => by
      refine SemidirectProduct.ext (funext fun j => ?_) (Subtype.ext (map_mul (perm i) a b))
      change (QuotientGroup.mk (twist E m σ φ perm hperm i (a * b) j) :
          MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range) =
        QuotientGroup.mk (twist E m σ φ perm hperm i a j) *
          QuotientGroup.mk (twist E m σ φ perm hperm i b ((perm i a)⁻¹ j))
      rw [twist_mul, QuotientGroup.mk_mul]

theorem mem_ker_toWreath_of_socle (hG : solvRadical G = ⊥) (i : ι) {g : G} (hg : g ∈ socle G) :
    toWreath E m σ φ perm hperm i g = 1 := by
  have hfix : ∀ j, perm i g j = j := by
    intro j
    have h := (hperm i g j).trans
      (factorPerm_of_innerOn (socle_le_innerOn hG (σ ⟨i, j⟩) hg))
    exact eq_of_heq (Sigma.mk.inj_iff.mp (σ.injective h)).2
  have h1 : perm i g = 1 := Equiv.ext hfix
  refine SemidirectProduct.ext (funext fun j => ?_) (Subtype.ext h1)
  change (QuotientGroup.mk (twist E m σ φ perm hperm i g j) :
    MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range) = 1
  have hj : (perm i g)⁻¹ j = j := by rw [h1, inv_one, Equiv.Perm.one_apply]
  obtain ⟨u, hu, h⟩ := socle_le_innerOn hG (σ ⟨i, j⟩) hg
  refine (QuotientGroup.eq_one_iff _).mpr ⟨(φ i j).symm ⟨u, hu⟩, ?_⟩
  refine MulEquiv.ext fun x => (φ i j).injective (Subtype.ext ?_)
  rw [twist_spec, hj, h _ (φ i j x).2, MulAut.conj_apply, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply]
  rfl

theorem mem_socle_of_ker (hG : solvRadical G = ⊥) {g : G}
    (hg : ∀ i, toWreath E m σ φ perm hperm i g = 1) : g ∈ socle G := by
  refine mem_socle_of_inner hG g fun F => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := σ.surjective F
  have h1 : perm i g = 1 :=
    congrArg (fun w : Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
      (⊤ : Subgroup (Equiv.Perm (Fin (m i)))) => (w.right : Equiv.Perm (Fin (m i)))) (hg i)
  have h2 : (QuotientGroup.mk (twist E m σ φ perm hperm i g j) :
      MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range) = 1 :=
    congrArg (fun w : Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
      (⊤ : Subgroup (Equiv.Perm (Fin (m i)))) => w.left j) (hg i)
  obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff _).mp h2
  have hj : (perm i g)⁻¹ j = j := by rw [h1, inv_one, Equiv.Perm.one_apply]
  refine ⟨(φ i j e).1, (φ i j e).2, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := (φ i j).surjective ⟨y, hy⟩
  have hs := twist_spec E m σ φ perm hperm i g j x
  rw [hj, ← he, MulAut.conj_apply, map_mul, map_mul, map_inv, hx] at hs
  exact hs.symm

end Types

/-- The quotient of a finite group with trivial solvable radical by its socle embeds in the product,
over the isomorphism types `E i` of the simple direct factors of the socle with multiplicities
`m i`, of the wreath products of `Out(E i)` with the symmetric groups of degree `m i`. -/
theorem embedding (G : Type) [Group G] [Finite G] (hG : solvRadical G = ⊥) :
    ∃ (l : ℕ) (E : Fin l → Type) (_ : ∀ i, Group (E i)) (m : Fin l → ℕ),
      (∀ i, IsSimpleGroup (E i) ∧ ¬ ∀ a b : E i, a * b = b * a) ∧
      (∀ i j, Nonempty (E i ≃* E j) → i = j) ∧
      (∀ i, 0 < m i) ∧
      Nonempty (socle G ≃* ∀ i, Fin (m i) → E i) ∧
      ∃ f : G ⧸ socle G →* ∀ i,
          Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
            (⊤ : Subgroup (Equiv.Perm (Fin (m i)))),
        Function.Injective f := by
  classical
  have : Fintype (socleFactors G) := Fintype.ofFinite _
  -- the isomorphism types of the factors
  let s : Setoid (socleFactors G) :=
    { r := fun A B => Nonempty (A.1 ≃* B.1)
      iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  have : Finite (Quotient s) := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  obtain ⟨l, ⟨en⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let rep : Fin l → socleFactors G := fun i => (en.symm i).out
  let m : Fin l → ℕ := fun i => Nat.card {F : socleFactors G // Quotient.mk s F = en.symm i}
  let num : ∀ i, Fin (m i) ≃ {F : socleFactors G // Quotient.mk s F = en.symm i} := fun i =>
    (Finite.equivFin _).symm
  let σ : (Σ i, Fin (m i)) ≃ socleFactors G :=
    (Equiv.sigmaCongrRight num).trans
      ((Equiv.sigmaCongrLeft (β := fun q => {F : socleFactors G // Quotient.mk s F = q})
        en.symm).trans (Equiv.sigmaFiberEquiv (Quotient.mk s)))
  have hσ : ∀ i j, σ ⟨i, j⟩ = (num i j).1 := fun _ _ => rfl
  have hrep : ∀ i, Quotient.mk s (rep i) = en.symm i := fun i => Quotient.out_eq _
  have hiso : ∀ i j, Nonempty ((rep i).1 ≃* (σ ⟨i, j⟩).1) := fun i j =>
    Quotient.exact ((hrep i).trans (num i j).2.symm)
  let φ : ∀ i j, (rep i).1 ≃* (σ ⟨i, j⟩).1 := fun i j => Classical.choice (hiso i j)
  -- conjugation keeps the isomorphism type
  have htype : ∀ (i : Fin l) (g : G) (F : socleFactors G),
      Quotient.mk s F = en.symm i ↔ Quotient.mk s (factorPerm g F) = en.symm i := by
    intro i g F
    have h : Quotient.mk s F = Quotient.mk s (factorPerm g F) :=
      Quotient.sound ⟨(MulAut.conj g).subgroupMap F.1⟩
    rw [h]
  let act : ∀ i, G →* Equiv.Perm {F : socleFactors G // Quotient.mk s F = en.symm i} := fun i =>
    MonoidHom.mk' (fun g => (factorPerm g).subtypeEquiv (htype i g)) fun a b =>
      Equiv.ext fun x => Subtype.ext (by
        change factorPerm (a * b) x.1 = factorPerm a (factorPerm b x.1)
        rw [map_mul]
        rfl)
  let perm : ∀ i, G →* Equiv.Perm (Fin (m i)) := fun i =>
    (num i).symm.permCongrHom.toMonoidHom.comp (act i)
  have hperm : ∀ i g j, σ ⟨i, perm i g j⟩ = factorPerm g (σ ⟨i, j⟩) := by
    intro i g j
    rw [hσ, hσ]
    change (num i ((num i).symm (act i g (num i j)))).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨l, fun i => (rep i).1, fun _ => inferInstance, m, fun i => ?_, fun i j h => ?_,
    fun i => ?_, ?_, ?_⟩
  · exact ⟨(rep i).2.2.2, fun hab => factor_nonab hG (rep i).2 fun a ha b hb =>
      congrArg Subtype.val (hab ⟨a, ha⟩ ⟨b, hb⟩)⟩
  · have h1 : Quotient.mk s (rep i) = Quotient.mk s (rep j) := Quotient.sound h
    rw [hrep, hrep] at h1
    exact en.symm.injective h1
  · have : Nonempty {F : socleFactors G // Quotient.mk s F = en.symm i} := ⟨⟨rep i, hrep i⟩⟩
    exact Nat.card_pos
  · obtain ⟨d⟩ := (text_socle_decomposition_proved G hG).2
    let d1 : (∀ F : socleFactors G, (F.1 : Subgroup G)) ≃*
        (∀ p : Σ i, Fin (m i), (σ p).1) :=
      { Equiv.piCongrLeft' (fun F : socleFactors G => (F.1 : Subgroup G)) σ.symm with
        map_mul' := fun _ _ => rfl }
    let d2 : (∀ p : Σ i, Fin (m i), (σ p).1) ≃* (∀ p : Σ i, Fin (m i), (rep p.1).1) :=
      MulEquiv.piCongrRight fun p => (φ p.1 p.2).symm
    let d3 : (∀ p : Σ i, Fin (m i), (rep p.1).1) ≃* (∀ i, Fin (m i) → (rep i).1) :=
      { toFun := fun t i j => t ⟨i, j⟩
        invFun := fun t p => t p.1 p.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact ⟨((d.trans d1).trans d2).trans d3⟩
  · let ψ : G →* ∀ i, Wreath (MulAut (rep i).1 ⧸
        (MulAut.conj : (rep i).1 →* MulAut (rep i).1).range)
        (⊤ : Subgroup (Equiv.Perm (Fin (m i)))) :=
      MonoidHom.pi fun i => toWreath (fun i => (rep i).1) m σ φ perm hperm i
    have hker : socle G ≤ ψ.ker := fun g hg => MonoidHom.mem_ker.mpr (funext fun i =>
      mem_ker_toWreath_of_socle (fun i => (rep i).1) m σ φ perm hperm hG i hg)
    refine ⟨QuotientGroup.lift (socle G) ψ hker, ?_⟩
    refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (socle G) x
    refine (QuotientGroup.eq_one_iff g).mpr ?_
    exact mem_socle_of_ker (fun i => (rep i).1) m σ φ perm hperm hG fun i => congrFun hx i

end OuterEmbeddingAux

/-- The embedding of `H̄_rad / Soc(H̄_rad)` into the product of the wreath products
`Out(E_i) ≀ S_{m_i}`, for a finite group `H` with `H̄_rad = H / O_solv(H)`. -/
theorem text_outer_embedding_proved (H : Type) [Group H] [Finite H] :
    ∃ (l : ℕ) (E : Fin l → Type) (_ : ∀ i, Group (E i)) (m : Fin l → ℕ),
      (∀ i, IsSimpleGroup (E i) ∧ ¬ ∀ a b : E i, a * b = b * a) ∧
      (∀ i j, Nonempty (E i ≃* E j) → i = j) ∧
      (∀ i, 0 < m i) ∧
      Nonempty (socle (H ⧸ solvRadical H) ≃* ∀ i, Fin (m i) → E i) ∧
      ∃ f : (H ⧸ solvRadical H) ⧸ socle (H ⧸ solvRadical H) →* ∀ i,
          Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
            (⊤ : Subgroup (Equiv.Perm (Fin (m i)))),
        Function.Injective f :=
  OuterEmbeddingAux.embedding (H ⧸ solvRadical H) (PhaseAAux.solvRadical_quotient_eq_bot H)

end CosetCSP
