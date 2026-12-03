/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Orthogonal
import CosetCSP.Cited.PublishedTheorems
import CosetCSP.Proofs.OrthogonalForms
import CosetCSP.Proofs.SocleStructure

/-!
# Theorem 5.1(3): low-dimensional orthogonal groups

A group of isometries of a non-degenerate quadratic form over a finite field `F` acts on the
quadratic space over the algebraic closure of `F`. The perfect lifts of the simple direct factors
of the socle modulo the solvable radical form families of the kind treated in
`CosetCSP.Proofs.OrthogonalForms`.

* Characteristic `2`, dimension `10`: at most four factors.
* Odd characteristic, dimension at most `14`: a semisimilarity group has solvable outer-socle
  quotients. The derived limit consists of isometries; if it moved a factor, it would permute at
  least five of them transitively.
-/

namespace CosetCSP

namespace OrthoAux

open QuadraticMap LiftAux PhaseAAux FactorAux
open scoped commutatorElement Matrix

/-- The input on pairs in every prime characteristic. -/
def CoreAll : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (H : Type) [Group H]
    [Finite H], Core k H p

/-- A matrix with zero diagonal and `N i j + N j i = 0` gives the zero quadratic form. -/
theorem dot_mulVec_eq_zero {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hd : ∀ i, N i i = 0) (hs : ∀ i j, N i j + N j i = 0) (x : Fin n → R) :
    x ⬝ᵥ N *ᵥ x = 0 := by
  have e : x ⬝ᵥ N *ᵥ x = ∑ ij : Fin n × Fin n, x ij.1 * N ij.1 ij.2 * x ij.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x i * ∑ j, N i j * x j = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [e]
  refine Finset.sum_involution (fun ij _ => ij.swap) (fun ij _ => ?_) (fun ij _ h0 h => ?_)
    (fun _ _ => Finset.mem_univ _) (fun ij _ => Prod.swap_swap ij)
  · have : x ij.1 * N ij.1 ij.2 * x ij.2 + x ij.2 * N ij.2 ij.1 * x ij.1 =
        x ij.1 * x ij.2 * (N ij.1 ij.2 + N ij.2 ij.1) := by ring
    change x ij.1 * N ij.1 ij.2 * x ij.2 + x ij.2 * N ij.2 ij.1 * x ij.1 = 0
    rw [this, hs, mul_zero]
  · have h1 : ij.2 = ij.1 := congrArg Prod.fst h
    exact h0 (by rw [h1, hd, mul_zero, zero_mul])

theorem toMatrix_basisFun {K : Type*} [Field K] {n : ℕ} (B : LinearMap.BilinForm K (Fin n → K)) :
    LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin n)) B = LinearMap.toMatrix₂' K B := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.toMatrix₂'_apply]
  simp [Pi.basisFun_apply]

/-- A group of isometries over `F` acts faithfully by isometries on the quadratic space over the
algebraic closure of `F`. -/
theorem exists_base_change {F : Type} [Field F] (n : ℕ) (Q : QuadraticForm F (Fin n → F))
    (hQ : (polarBilin Q : LinearMap.BilinForm F (Fin n → F)).Nondegenerate) {G : Type} [Group G]
    (φ : G →* Equiv.Perm (Fin n → F)) (hφ : ∀ g, φ g ∈ isometryGroup Q) :
    ∃ (ρ : Representation (AlgebraicClosure F) G (Fin n → AlgebraicClosure F))
      (Q' : QuadraticForm (AlgebraicClosure F) (Fin n → AlgebraicClosure F)),
      Preserves ρ Q' ∧
      (polarBilin Q' : LinearMap.BilinForm (AlgebraicClosure F)
        (Fin n → AlgebraicClosure F)).Nondegenerate ∧
      ∀ g, ρ g = 1 → φ g = 1 := by
  classical
  set f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F) with hf
  let lin : G → (Fin n → F) →ₗ[F] (Fin n → F) := fun g =>
    { toFun := φ g
      map_add' := (hφ g).1
      map_smul' := (hφ g).2.1 }
  let A : G → Matrix (Fin n) (Fin n) F := fun g => LinearMap.toMatrix' (lin g)
  have hAv : ∀ g x, A g *ᵥ x = φ g x := fun g x => LinearMap.toMatrix'_mulVec (lin g) x
  have hA1 : A 1 = 1 := by
    have : lin 1 = LinearMap.id := LinearMap.ext fun x => by
      change φ 1 x = x
      rw [map_one]
      rfl
    change LinearMap.toMatrix' (lin 1) = 1
    rw [this, LinearMap.toMatrix'_id]
  have hAmul : ∀ g h, A (g * h) = A g * A h := by
    intro g h
    have : lin (g * h) = lin g ∘ₗ lin h := LinearMap.ext fun x => by
      change φ (g * h) x = φ g (φ h x)
      rw [map_mul]
      rfl
    change LinearMap.toMatrix' (lin (g * h)) = _
    rw [this, LinearMap.toMatrix'_comp]
  let ρ : Representation (AlgebraicClosure F) G (Fin n → AlgebraicClosure F) :=
    { toFun := fun g => Matrix.toLin' ((A g).map f)
      map_one' := by
        change Matrix.toLin' ((A 1).map f) = 1
        rw [hA1, Matrix.map_one f f.map_zero f.map_one, Matrix.toLin'_one]
        rfl
      map_mul' := fun g h => by
        rw [hAmul, Matrix.map_mul, Matrix.toLin'_mul]
        rfl }
  let B₀ : LinearMap.BilinForm F (Fin n → F) := Q.toBilin (Pi.basisFun F (Fin n))
  let M : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix₂' F B₀
  have hQM : ∀ x, Q x = x ⬝ᵥ M *ᵥ x := by
    intro x
    have h1 : B₀.toQuadraticMap = Q := Q.toQuadraticMap_toBilin (Pi.basisFun F (Fin n))
    have h2 : Matrix.toLinearMap₂' F M = B₀ := Matrix.toLinearMap₂'_toMatrix' B₀
    rw [← h1, LinearMap.BilinMap.toQuadraticMap_apply, ← h2, Matrix.toLinearMap₂'_apply']
  let Mk : Matrix (Fin n) (Fin n) (AlgebraicClosure F) := M.map f
  let Q' : QuadraticForm (AlgebraicClosure F) (Fin n → AlgebraicClosure F) :=
    LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' (AlgebraicClosure F) Mk)
  have hQ' : ∀ x, Q' x = x ⬝ᵥ Mk *ᵥ x := fun x => by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  refine ⟨ρ, Q', ?_, ?_, ?_⟩
  · intro g x
    set N : Matrix (Fin n) (Fin n) F := (A g)ᵀ * M * A g - M with hN
    have hNform : ∀ y : Fin n → F, y ⬝ᵥ N *ᵥ y = 0 := by
      intro y
      have h1 : y ⬝ᵥ ((A g)ᵀ * M * A g) *ᵥ y = (A g *ᵥ y) ⬝ᵥ M *ᵥ (A g *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hN, Matrix.sub_mulVec, dotProduct_sub, h1, ← hQM, ← hQM, hAv, (hφ g).2.2, sub_self]
    have hentry : ∀ i j : Fin n,
        (Pi.single i (1 : F)) ⬝ᵥ N *ᵥ (Pi.single j (1 : F)) = N i j := by
      intro i j
      rw [Matrix.mulVec_single_one, single_one_dotProduct]
      rfl
    have hd : ∀ i, N i i = 0 := fun i => by
      rw [← hentry i i]
      exact hNform _
    have hs : ∀ i j, N i j + N j i = 0 := fun i j => by
      have h := hNform (Pi.single i 1 + Pi.single j 1)
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hentry, hentry,
        hentry, hentry, hd, hd] at h
      simpa using h
    have hk := dot_mulVec_eq_zero (N.map f) (fun i => by simp [hd i])
      (fun i j => by rw [Matrix.map_apply, Matrix.map_apply, ← map_add, hs, map_zero]) x
    have hNk : N.map f = ((A g).map f)ᵀ * Mk * (A g).map f - Mk := by
      rw [hN, Matrix.map_sub f (map_sub f), Matrix.map_mul, Matrix.map_mul,
        Matrix.transpose_map]
    rw [hNk, Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] at hk
    rw [hQ', hQ']
    change ((A g).map f *ᵥ x) ⬝ᵥ Mk *ᵥ ((A g).map f *ᵥ x) = x ⬝ᵥ Mk *ᵥ x
    rw [← hk, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      Matrix.vecMul_transpose]
  · have hP : (LinearMap.toMatrix₂' F
        (polarBilin Q : LinearMap.BilinForm F (Fin n → F))) = M + Mᵀ := by
      ext i j
      have h1 : ∀ y z : Fin n → F, polar Q y z = y ⬝ᵥ M *ᵥ z + z ⬝ᵥ M *ᵥ y := by
        intro y z
        rw [polar, hQM, hQM, hQM, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
          dotProduct_add]
        ring
      rw [LinearMap.toMatrix₂'_apply, polarBilin_apply_apply, h1, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, single_one_dotProduct, single_one_dotProduct]
      rfl
    have hPk : (LinearMap.toMatrix₂' (AlgebraicClosure F)
        (polarBilin Q' : LinearMap.BilinForm (AlgebraicClosure F)
          (Fin n → AlgebraicClosure F))) = (M + Mᵀ).map f := by
      ext i j
      have h1 : ∀ y z : Fin n → AlgebraicClosure F,
          polar Q' y z = y ⬝ᵥ Mk *ᵥ z + z ⬝ᵥ Mk *ᵥ y := by
        intro y z
        rw [polar, hQ', hQ', hQ', Matrix.mulVec_add, add_dotProduct, dotProduct_add,
          dotProduct_add]
        ring
      rw [LinearMap.toMatrix₂'_apply, polarBilin_apply_apply, h1, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, single_one_dotProduct, single_one_dotProduct]
      simp [Mk]
    have hdet : (M + Mᵀ).det ≠ 0 := by
      have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
        (Pi.basisFun F (Fin n))).mp hQ
      rwa [toMatrix_basisFun, hP] at h
    refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (Pi.basisFun (AlgebraicClosure F) (Fin n))).mpr ?_
    rw [toMatrix_basisFun, hPk, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hdet ((map_eq_zero f).mp h)
  · intro g hg
    have h1 : (A g).map f = 1 := by
      have : Matrix.toLin' ((A g).map f) = Matrix.toLin' 1 := by
        rw [Matrix.toLin'_one]
        exact hg
      exact Matrix.toLin'.injective this
    have h2 : A g = 1 := by
      refine Matrix.map_injective f.injective ?_
      change (A g).map f = (1 : Matrix (Fin n) (Fin n) F).map f
      rw [h1, Matrix.map_one f f.map_zero f.map_one]
    refine Equiv.ext fun x => ?_
    rw [← hAv, h2, Matrix.one_mulVec]
    rfl

/-- The automorphisms of a finite field commute. -/
theorem ringAut_commute {F : Type*} [Field F] [Finite F] (σ τ : F ≃+* F) :
    σ * τ = τ * σ := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpow : ∀ α : F ≃+* F, ∃ m : ℤ, α (z : F) = (z : F) ^ m := by
    intro α
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz (Units.map (α : F →* F) z))
    exact ⟨m, by simpa using (congrArg Units.val hm).symm⟩
  obtain ⟨a, ha⟩ := hpow σ
  obtain ⟨b, hb⟩ := hpow τ
  refine RingEquiv.ext fun x => ?_
  change σ (τ x) = τ (σ x)
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz (Units.mk0 x hx))
  have hxz : x = (z : F) ^ m := by
    have := congrArg Units.val hm
    simpa using this.symm
  rw [hxz]
  simp only [map_zpow₀, ha, hb, ← zpow_mul]
  congr 1
  ring

/-- A perfect group of semisimilarities of a non-degenerate form over a finite field consists of
isometries. -/
theorem mem_isometry_of_perfect {F : Type} [Field F] [Finite F] (n : ℕ)
    (Q : QuadraticForm F (Fin n → F))
    (hQ : (polarBilin Q : LinearMap.BilinForm F (Fin n → F)).Nondegenerate) {D : Type} [Group D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (φ : D →* semisimilarityGroup Q) (d : D) :
    (φ d : Equiv.Perm (Fin n → F)) ∈ isometryGroup Q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (φ d : Equiv.Perm (Fin 0 → F)) = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
    rw [this]
    exact one_mem _
  have : NeZero n := ⟨hn.ne'⟩
  have hdata : ∀ e : D, ∃ (σ : F ≃+* F) (μ : Fˣ),
      (∀ (a : F) (v : Fin n → F), (φ e).1 (a • v) = σ a • (φ e).1 v) ∧
        ∀ v : Fin n → F, Q ((φ e).1 v) = μ * σ (Q v) := fun e => (φ e).2.2
  choose σ μ hs hq using hdata
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Fin n → F)
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, Q v₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv₀ (hQ.1 v₀ fun y => by simp [polar, hc])
  have happ : ∀ (a b : D) (v : Fin n → F), (φ (a * b)).1 v = (φ a).1 ((φ b).1 v) := by
    intro a b v
    rw [map_mul]
    rfl
  have hne : ∀ e : D, (φ e).1 v₀ ≠ 0 := by
    intro e h0
    have h00 : (φ e).1 0 = 0 := by
      have := (φ e).2.1 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    exact hv₀ ((φ e).1.injective (h0.trans h00.symm))
  have hσmul : ∀ a b, σ (a * b) = σ a * σ b := by
    intro a b
    refine RingEquiv.ext fun c => ?_
    have h1 := hs (a * b) c v₀
    rw [happ, happ, hs b, hs a] at h1
    refine smul_left_injective F (hne (a * b)) ?_
    change σ (a * b) c • (φ (a * b)).1 v₀ = σ a (σ b c) • (φ (a * b)).1 v₀
    rw [happ]
    exact h1.symm
  have hσ : ∀ e, σ e = 1 := fun e =>
    PermBoundAux.hom_trivial_of_commute hD (MonoidHom.mk' σ hσmul)
      (fun _ _ => ringAut_commute _ _) e
  have hq' : ∀ e v, Q ((φ e).1 v) = μ e * Q v := by
    intro e v
    rw [hq, hσ]
    rfl
  have hμmul : ∀ a b, μ (a * b) = μ a * μ b := by
    intro a b
    refine Units.ext (mul_right_cancel₀ hv₁ ?_)
    rw [← hq', happ, hq', hq', Units.val_mul, mul_assoc]
  have hμ : ∀ e, μ e = 1 := fun e =>
    PermBoundAux.hom_comm_trivial hD (MonoidHom.mk' μ hμmul) e
  refine ⟨(φ d).2.1, fun a v => ?_, fun v => ?_⟩
  · rw [hs d, hσ]
    rfl
  · rw [hq', hμ, Units.val_one, one_mul]

/-- If the derived limit of a finite group fixes every factor, the outer-socle quotient is
solvable, GIVEN Schreier's conjecture. -/
theorem outerSolvable_of_act (hOut : SchreierConjecture) (K : Type) [Group K] [Finite K]
    (h : ∀ d ∈ derivedLimit K, ∀ i : Factors K, FactorAux.act d i = i) :
    OuterSocleQuotientSolvable K := by
  change Group.IsSolvable (K ⧸ socleLift K)
  have hle : derivedLimit K ≤ (FactorAux.act (G := K)).ker := fun d hd =>
    MonoidHom.mem_ker.mpr (Equiv.ext (h d hd))
  have hsolv := (text_derivedLimit_proved K).1
  have hGN : Group.IsSolvable ((K ⧸ solvRadical K) ⧸
      (SocleStructureAux.factorPerm (G := K ⧸ solvRadical K)).ker) := by
    let ψ : K ⧸ derivedLimit K →* (K ⧸ solvRadical K) ⧸
        (SocleStructureAux.factorPerm (G := K ⧸ solvRadical K)).ker :=
      QuotientGroup.lift (derivedLimit K)
        ((QuotientGroup.mk' _).comp (QuotientGroup.mk' (solvRadical K))) fun d hd =>
          (QuotientGroup.eq_one_iff _).mpr (show _ from hle hd)
    refine Group.isSolvable_of_surjective (f := ψ) fun y => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical K) x
    exact ⟨QuotientGroup.mk a, rfl⟩
  have h1 := SocleStructureAux.solvable_quotient_socle_of_perm
    (solvRadical_quotient_eq_bot K) hOut hGN
  obtain ⟨e⟩ := text_outer_quotient_iso_proved K
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

section Lifts

variable {K : Type} [Group K] [Finite K]

theorem lift_norm (i j : Factors K) : ∀ b ∈ FactorAux.lift j, ∀ a ∈ FactorAux.lift i,
    b * a * b⁻¹ ∈ FactorAux.lift i := fun _ hb _ ha =>
  conj_mem_lift (act_of_mem_lift hb i) ha

/-- The perfect lifts of factors, seen in a subgroup which contains them. -/
theorem lift_data (D : Subgroup K) (hD : ∀ i : Factors K, FactorAux.lift i ≤ D) :
    (∀ i : Factors K, ⁅(FactorAux.lift i).subgroupOf D, (FactorAux.lift i).subgroupOf D⁆ =
      (FactorAux.lift i).subgroupOf D) ∧
    (∀ i j : Factors K, ∀ b ∈ (FactorAux.lift j).subgroupOf D,
      ∀ a ∈ (FactorAux.lift i).subgroupOf D,
      b * a * b⁻¹ ∈ (FactorAux.lift i).subgroupOf D) ∧
    (∀ i j : Factors K, i ≠ j → Group.IsSolvable
      (⁅(FactorAux.lift i).subgroupOf D, (FactorAux.lift j).subgroupOf D⁆ : Subgroup D)) := by
  have hmap : ∀ i : Factors K,
      ((FactorAux.lift i).subgroupOf D).map D.subtype = FactorAux.lift i := fun i =>
    Subgroup.map_subgroupOf_eq_of_le (hD i)
  refine ⟨fun i => ?_, fun i j b hb a ha => lift_norm i j _ hb _ ha, fun i j hij => ?_⟩
  · refine Subgroup.map_injective D.subtype_injective ?_
    rw [Subgroup.map_commutator, hmap, lift_perfect]
  · have := (CosetCSP.pair_lifts K i j hij).solv
    have hle : (⁅(FactorAux.lift i).subgroupOf D, (FactorAux.lift j).subgroupOf D⁆).map
        D.subtype ≤ ⁅FactorAux.lift i, FactorAux.lift j⁆ := by
      rw [Subgroup.map_commutator, hmap, hmap]
    let ψ : (⁅(FactorAux.lift i).subgroupOf D, (FactorAux.lift j).subgroupOf D⁆ :
        Subgroup D) →* (⁅FactorAux.lift i, FactorAux.lift j⁆ : Subgroup K) :=
      (D.subtype.comp (Subgroup.subtype _)).codRestrict _ fun x =>
        hle (Subgroup.mem_map_of_mem _ x.2)
    have hψ : Function.Injective ψ := fun x y e =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
    exact Group.isSolvable_of_isSolvable_injective hψ

end Lifts

/-- **Characteristic `2`.** A group of isometries in dimension `10` has at most four factors. -/
theorem count_le_four (hcore : CoreAll) {F : Type} [Field F] [CharP F 2]
    (Q : QuadraticForm F (Fin 10 → F))
    (hQ : (polarBilin Q : LinearMap.BilinForm F (Fin 10 → F)).Nondegenerate) (K : Type)
    [Group K] [Finite K] (φ : K →* Equiv.Perm (Fin 10 → F)) (hφ : ∀ g, φ g ∈ isometryGroup Q)
    (hinj : Function.Injective φ) : simpleFactorCount K ≤ 4 := by
  change Nat.card (Factors K) ≤ 4
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  obtain ⟨ρ, Q', hpres, hnd, hfaith⟩ := exists_base_change 10 Q hQ φ hφ
  set D : Subgroup K := ⊤ with hDtop
  obtain ⟨hperf, hnorm, hsolv⟩ := lift_data (K := K) ⊤ fun _ => le_top
  set J : Factors K → Subgroup (⊤ : Subgroup K) :=
    fun i => (FactorAux.lift i).subgroupOf ⊤ with hJ
  have hfam := family_iSup J hperf hnorm hsolv
  set L : Subgroup (⊤ : Subgroup K) := ⨆ j, J j with hL
  let ρL : Representation (AlgebraicClosure F) L (Fin 10 → AlgebraicClosure F) :=
    ρ.comp ((Subgroup.subtype ⊤).comp L.subtype)
  have hcount := active_le_bnd (hcore 2 Nat.prime_two (AlgebraicClosure F) L) hfam 10 le_rfl
    (Fin 10 → AlgebraicClosure F) ρL Q' (fun g v => hpres _ v) hnd (Module.finrank_fin_fun _)
  have hall : active ρL (fun i => (J i).subgroupOf L) = Set.univ := by
    refine Set.eq_univ_of_forall fun i hf => lift_ne_bot i ?_
    refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha => ?_
    have haJ : (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup K)) ∈ J i := ha
    have h1 : ρ a = 1 :=
      LinearMap.ext fun v => hf ⟨_, le_iSup J i haJ⟩ haJ v
    exact hinj ((hfaith a h1).trans (map_one φ).symm)
  rw [hall, Set.ncard_univ] at hcount
  exact hcount

/-- **Odd characteristic**, GIVEN Schreier's conjecture: a finite group of semisimilarities in
dimension at most `14` has a solvable outer-socle quotient. -/
theorem outerSolvable_of_semisimilarities (hcore : CoreAll) (hOut : SchreierConjecture)
    {F : Type} [Field F] [Finite F] (hF : ringChar F ≠ 2) (n : ℕ) (hn : n ≤ 14)
    (Q : QuadraticForm F (Fin n → F))
    (hQ : (polarBilin Q : LinearMap.BilinForm F (Fin n → F)).Nondegenerate) (K : Type)
    [Group K] [Finite K] (φ : K →* semisimilarityGroup Q) (hinj : Function.Injective φ) :
    OuterSocleQuotientSolvable K := by
  refine outerSolvable_of_act hOut K fun d₀ hd₀ i₀ => ?_
  by_contra hmoved
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  have hprime : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  set D : Subgroup K := derivedLimit K with hDdef
  have hDperf : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ :=
    PermBoundAux.perfect_type (derivedLimit_perfect K)
  have hlift : ∀ i : Factors K, FactorAux.lift i ≤ D := fun i =>
    perfect_le_derivedLimit (lift_perfect i)
  obtain ⟨hperf, hnorm, hsolv⟩ := lift_data D hlift
  let actD : MulAction D (Factors K) :=
    MulAction.compHom (Factors K) ((FactorAux.act (G := K)).comp D.subtype)
  let ι := MulAction.orbit D i₀
  let J : ι → Subgroup D := fun i => (FactorAux.lift (i.1 : Factors K)).subgroupOf D
  have h5 : 5 ≤ Nat.card ι := by
    by_contra hlt
    have h1 := PermBoundAux.perm_four (α := ι) (by omega) hDperf (MulAction.toPermHom D ι)
      ⟨d₀, hd₀⟩
    have h2 := Equiv.Perm.ext_iff.mp h1 ⟨i₀, MulAction.mem_orbit_self i₀⟩
    exact hmoved (congrArg Subtype.val h2)
  have hconj : ∀ (g : D) (i : ι) (a : D), a ∈ J (g • i) ↔ g⁻¹ * a * g ∈ J i := by
    intro g i a
    change (a : K) ∈ FactorAux.lift (FactorAux.act (g : K) i.1) ↔
      (g : K)⁻¹ * (a : K) * (g : K) ∈ FactorAux.lift i.1
    rw [← conj_lift]
    constructor
    · rintro ⟨x, hx, hxa⟩
      have e : (g : K)⁻¹ * (a : K) * (g : K) = x := by
        rw [← hxa]
        change (g : K)⁻¹ * ((g : K) * x * (g : K)⁻¹) * (g : K) = x
        group
      rwa [e]
    · intro hx
      refine ⟨_, hx, ?_⟩
      change (g : K) * ((g : K)⁻¹ * (a : K) * (g : K)) * (g : K)⁻¹ = a
      group
  have hiso : ∀ d : D, ((φ.comp D.subtype) d : Equiv.Perm (Fin n → F)) ∈ isometryGroup Q :=
    mem_isometry_of_perfect n Q hQ hDperf (φ.comp D.subtype)
  obtain ⟨ρ, Q', hpres, hnd, hfaith⟩ := exists_base_change n Q hQ
    ((semisimilarityGroup Q).subtype.comp (φ.comp D.subtype)) hiso
  have hfix := fixes_of_transitive (J := J) p hF (hcore p hprime (AlgebraicClosure F)) hDperf
    h5 hconj (fun i => hperf i.1) (fun i j => hnorm i.1 j.1)
    (fun i j hij => hsolv i.1 j.1 fun e => hij (Subtype.ext e)) n hn
    (Fin n → AlgebraicClosure F) ρ Q' hpres hnd (Module.finrank_fin_fun _)
    ⟨i₀, MulAction.mem_orbit_self i₀⟩
  refine lift_ne_bot i₀ ((Subgroup.eq_bot_iff_forall _).mpr fun a ha => ?_)
  have h1 : ρ ⟨a, hlift i₀ ha⟩ = 1 := LinearMap.ext fun v => hfix _ ha v
  have h2 : (φ a : Equiv.Perm (Fin n → F)) = 1 := hfaith _ h1
  exact hinj ((Subtype.ext h2 : φ a = 1).trans (map_one φ).symm)

end OrthoAux

open OrthoAux in
/-- Theorem 5.1(3), odd characteristic, from the input on pairs. -/
theorem thm_5_1_3_odd_of_core (hcore : CoreAll) (hOut : SchreierConjecture) (F : Type) [Field F]
    [Finite F] (hF : ringChar F ≠ 2) (n : ℕ) (hn : n ≤ 14) (Q : QuadraticForm F (Fin n → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (semisimilarityGroup Q)) : IsPhaseA H := fun K =>
  outerSolvable_of_semisimilarities hcore hOut hF n hn Q hQ K (H.subtype.comp K.subtype)
    (H.subtype_injective.comp K.subtype_injective)

open OrthoAux in
/-- Theorem 5.1(3), the factor count in characteristic `2`, from the input on pairs. -/
theorem thm_5_1_3_even_of_core (hcore : CoreAll) (F : Type) [Field F] [Finite F] [CharP F 2]
    (Q : QuadraticForm F (Fin 10 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : simpleFactorCount H ≤ 4 :=
  count_le_four hcore Q hQ H ((isometryGroup Q).subtype.comp H.subtype) (fun g => g.1.2)
    ((isometryGroup Q).subtype_injective.comp H.subtype_injective)

open OrthoAux in
/-- Theorem 5.1(3), Phase A in characteristic `2`, from the input on pairs. -/
theorem thm_5_1_3_even_phaseA_of_core (hcore : CoreAll) (hOut : SchreierConjecture) (F : Type)
    [Field F] [Finite F] [CharP F 2] (Q : QuadraticForm F (Fin 10 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : IsPhaseA H := by
  refine text_mmax_phaseA_proved hOut H fun K E _ => ?_
  have hK : simpleFactorCount K ≤ 4 :=
    count_le_four hcore Q hQ K (((isometryGroup Q).subtype.comp H.subtype).comp K.subtype)
      (fun g => g.1.1.2)
      (((isometryGroup Q).subtype_injective.comp H.subtype_injective).comp K.subtype_injective)
  refine le_trans ?_ hK
  exact Nat.card_le_card_of_injective
    (fun E' => (⟨E'.1, E'.2.1⟩ : socleFactors (K ⧸ solvRadical K)))
    fun x y e => Subtype.ext (congrArg Subtype.val e :)

end CosetCSP
