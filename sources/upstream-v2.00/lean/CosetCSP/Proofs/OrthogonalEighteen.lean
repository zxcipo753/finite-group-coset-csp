/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.LargeDimensions

/-!
# Orthogonal groups of minus type in dimension eighteen

Groups of semisimilarities of a quadratic form of minus type in `18` variables over a finite
field, and the automorphism groups of their finite simple quotients, are solved at every arity,
given Schreier's conjecture.

In odd characteristic let `D` be a perfect group of semisimilarities; it consists of isometries.
Over the algebraic closure, either all commutators of normalized pairs are `p`-groups, or `D` has
a non-zero fixed vector, which may then be taken over the finite field (`fixed_or_pairs`,
`exists_base_change_odd`). If the fixed vector is non-singular, `D` acts faithfully on its
orthogonal complement, of dimension `17`. If it is singular, then `D` acts on its orthogonal
complement modulo the line, a space of dimension `16` and again of minus type, where
factor-commutativity holds modulo `O_p` (Theorem 5.2(3)), with a `p`-group as kernel.
-/

open scoped commutatorElement Matrix

namespace CosetCSP

namespace EighteenAux

open QuadraticMap FactorAux PermBoundAux LinearFCAux OrthoAux LargeAux

/-! ## Over an algebraically closed field -/

/-- A perfect group of isometries in dimension `18` either has only `p`-groups as commutators of
normalized pairs, or fixes a non-zero vector. -/
theorem fixed_or_pairs (p : ℕ) [Fact p.Prime] {k V X : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Group X] [Finite X] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤) (ρ : Representation k X V)
    (hρ : Function.Injective ρ) (hd : Module.finrank k V = 18) (Q : QuadraticForm k V)
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm k V).Nondegenerate)
    (hpres : Preserves ρ Q) :
    (∀ J K : Subgroup X, Pair J K → Normalized J K → IsPGroup p (⁅J, K⁆ : Subgroup X)) ∨
      ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  have hp : p.Prime := Fact.out
  by_cases hfix : ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v
  · exact Or.inr hfix
  refine Or.inl fun J K hP hN => ?_
  by_cases hirr : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
  · obtain ⟨T, hTn, hJT, hKT, hTJ, hTK⟩ := hN
    by_cases h0 : ⁅J, K⁆ = ⊥
    · rw [h0]
      exact IsPGroup.of_bot
    have h := UniqueAux.to_sixteen hp (d := 18) (by norm_num) hd ρ hρ hirr T hP hJT hKT hTJ
      hTK h0
    exact absurd h.2.1 (by norm_num)
  push Not at hirr
  obtain ⟨W, hW, hb, ht⟩ := hirr
  -- there is no invariant line
  have hline : ∀ L : Submodule k V, Inv ρ L → Module.finrank k L ≠ 1 := by
    intro L hL h1
    apply hfix
    have hLne : L ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at h1
      omega
    obtain ⟨v, hv, hv0⟩ := L.exists_mem_ne_zero_of_ne_bot hLne
    exact ⟨v, hv0, fun g => congrArg Subtype.val
      (DFunLike.congr_fun (line_trivial hX (subRep ρ L hL) h1 g) (⟨v, hv⟩ : L))⟩
  -- an invariant subspace of dimension between `2` and `15`
  have hlt := Submodule.finrank_lt ht
  have hpos : 0 < Module.finrank k W := Submodule.one_le_finrank_iff.mpr hb
  obtain ⟨U, hU, h2, h15⟩ : ∃ U : Submodule k V, Inv ρ U ∧ 2 ≤ Module.finrank k U ∧
      Module.finrank k U ≤ 15 := by
    have hperp : Module.finrank k (perp Q W) = Module.finrank k V - Module.finrank k W :=
      LinearMap.BilinForm.finrank_orthogonal hQ W
    have h1 := hline W hW
    by_cases h : Module.finrank k W ≤ 15
    · exact ⟨W, hW, by omega, h⟩
    have h17 : Module.finrank k W ≠ 17 := fun h =>
      hline _ (inv_perp hpres hW) (by omega)
    exact ⟨perp Q W, inv_perp hpres hW, by omega, by omega⟩
  have hUq := Submodule.finrank_quotient_add_finrank U
  by_cases h3 : 3 ≤ Module.finrank k U
  · exact isPGroup_of_split p hP ρ hρ U hU h15 (by omega)
  have hU2 : Module.finrank k U = 2 := by omega
  have hS : Inv ρ (U ⊓ perp Q U) := fun g v hv =>
    ⟨hU g v hv.1, inv_perp hpres hU g v hv.2⟩
  have hSle : Module.finrank k (U ⊓ perp Q U : Submodule k V) ≤ 2 :=
    hU2 ▸ Submodule.finrank_mono inf_le_left
  have hS1 := hline _ hS
  by_cases h0 : Module.finrank k (U ⊓ perp Q U : Submodule k V) = 0
  · -- a non-degenerate plane
    refine absurd ?_ hfix
    have hdis : Disjoint U (perp Q U) := disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0)
    have hfx := fixes_of_finrank_two hU2 (nondeg_restrict U hdis) (preserves_sub hpres U hU)
      ⊤ hX
    have hUne : U ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hU2
      omega
    obtain ⟨v, hv, hv0⟩ := U.exists_mem_ne_zero_of_ne_bot hUne
    exact ⟨v, hv0, fun g => congrArg Subtype.val (hfx g (Subgroup.mem_top g) ⟨v, hv⟩)⟩
  -- a totally isotropic plane
  have hle : U ≤ perp Q U := by
    have : U ⊓ perp Q U = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    exact this.symm.le.trans inf_le_right
  obtain ⟨M, hMdef⟩ : ∃ M : Submodule k V, M = perp Q U := ⟨_, rfl⟩
  have hM : Inv ρ M := hMdef ▸ inv_perp hpres hU
  have hM16 : Module.finrank k M = 16 := by
    have h1 : Module.finrank k (perp Q U) = Module.finrank k V - Module.finrank k U :=
      LinearMap.BilinForm.finrank_orthogonal hQ U
    rw [hMdef]
    omega
  have hUM : U ≤ M := hMdef ▸ hle
  refine isPGroup_of_coprime p _ fun g hg hcop => hρ ?_
  rw [map_one]
  let σ := subRep ρ M hM
  let L' : Submodule k M := U.comap M.subtype
  have hL' : Inv σ L' := fun x v hv => hU x _ hv
  have hL'2 : Module.finrank k L' = 2 := by
    rw [← hU2]
    exact (Submodule.comapSubtypeEquivOfLe hUM).finrank_eq
  have hq : Module.finrank k (M ⧸ L') ≤ 15 := by
    have := Submodule.finrank_quotient_add_finrank L'
    omega
  have hM1 : σ g = 1 := act_eq_one p σ L' hL' g hcop
    (LinearFCAux.core_all _ p hp (Or.inl (by omega)) k X J K hP L' rfl (subRep σ L' hL') g hg
      hcop)
    (LinearFCAux.core_all _ p hp (Or.inl hq) k X J K hP (M ⧸ L') rfl (quotRep σ L' hL') g hg
      hcop)
  have hV : Module.finrank k (V ⧸ M) ≤ 15 := by
    have := Submodule.finrank_quotient_add_finrank M
    omega
  exact act_eq_one p ρ M hM g hcop hM1
    (LinearFCAux.core_all _ p hp (Or.inl hV) k X J K hP (V ⧸ M) rfl (quotRep ρ M hM) g hg
      hcop)

/-! ## Base change in odd characteristic -/

/-- A finite group of isometries in odd characteristic, over the algebraic closure; a non-zero
fixed vector there gives one over the original field. -/
theorem exists_base_change_odd {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ)
    (Q : QuadraticForm F (Fin n → F))
    (hQ : (polarBilin Q : LinearMap.BilinForm F (Fin n → F)).Nondegenerate) {G : Type} [Group G]
    [Finite G] (τ : Representation F G (Fin n → F)) (hτ : Preserves τ Q) :
    ∃ (ρ : Representation (AlgebraicClosure F) G (Fin n → AlgebraicClosure F))
      (Q' : QuadraticForm (AlgebraicClosure F) (Fin n → AlgebraicClosure F)),
      Preserves ρ Q' ∧
      (polarBilin Q' : LinearMap.BilinForm (AlgebraicClosure F)
        (Fin n → AlgebraicClosure F)).Nondegenerate ∧
      (∀ g, ρ g = 1 → τ g = 1) ∧
      ((∃ v : Fin n → AlgebraicClosure F, v ≠ 0 ∧ ∀ g, ρ g v = v) →
        ∃ v : Fin n → F, v ≠ 0 ∧ ∀ g, τ g v = v) := by
  classical
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  let A : G → Matrix (Fin n) (Fin n) F := fun g => LinearMap.toMatrix' (τ g)
  have hA1 : A 1 = 1 := by
    change LinearMap.toMatrix' (τ 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix'_id
  have hAmul : ∀ g h, A (g * h) = A g * A h := by
    intro g h
    change LinearMap.toMatrix' (τ (g * h)) = _
    rw [map_mul]
    exact LinearMap.toMatrix'_comp (τ g) (τ h)
  let ρ : Representation (AlgebraicClosure F) G (Fin n → AlgebraicClosure F) :=
    { toFun := fun g => Matrix.toLin' ((A g).map f)
      map_one' := by
        change Matrix.toLin' ((A 1).map f) = 1
        rw [hA1, Matrix.map_one f f.map_zero f.map_one, Matrix.toLin'_one]
        rfl
      map_mul' := fun g h => by
        rw [hAmul, Matrix.map_mul, Matrix.toLin'_mul]
        rfl }
  set B : LinearMap.BilinForm F (Fin n → F) := polarBilin Q with hB
  set P : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix₂' F B with hP
  have hPsymm : Pᵀ = P := by
    ext i j
    rw [Matrix.transpose_apply, hP, LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply]
    exact polar_comm Q _ _
  have hPA : ∀ g, (A g)ᵀ * P * A g = P := by
    intro g
    have h1 : B.compl₁₂ (τ g) (τ g) = B :=
      LinearMap.ext₂ fun x y => polar_preserved hτ g x y
    have h3 := LinearMap.toMatrix₂'_compl₁₂ B (τ g) (τ g)
    rw [h1] at h3
    exact h3.symm
  let Pk : Matrix (Fin n) (Fin n) (AlgebraicClosure F) := P.map f
  let Q' : QuadraticForm (AlgebraicClosure F) (Fin n → AlgebraicClosure F) :=
    LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' (AlgebraicClosure F) Pk)
  have hQ' : ∀ x, Q' x = x ⬝ᵥ Pk *ᵥ x := fun x => by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  have hPks : Pkᵀ = Pk := by
    change (P.map f)ᵀ = P.map f
    rw [← Matrix.transpose_map, hPsymm]
  refine ⟨ρ, Q', ?_, ?_, ?_, ?_⟩
  · intro g x
    have hk : ((A g).map f)ᵀ * Pk * (A g).map f = Pk := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) F => M.map f) (hPA g)
      simpa only [Matrix.map_mul, Matrix.transpose_map] using h
    rw [hQ', hQ']
    change ((A g).map f *ᵥ x) ⬝ᵥ Pk *ᵥ ((A g).map f *ᵥ x) = x ⬝ᵥ Pk *ᵥ x
    conv_rhs => rw [← hk]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      Matrix.vecMul_transpose]
  · have hpolar : (LinearMap.toMatrix₂' (AlgebraicClosure F)
        (polarBilin Q' : LinearMap.BilinForm (AlgebraicClosure F)
          (Fin n → AlgebraicClosure F))) = (2 : AlgebraicClosure F) • Pk := by
      ext i j
      have h1 : ∀ y z : Fin n → AlgebraicClosure F,
          polar Q' y z = y ⬝ᵥ Pk *ᵥ z + z ⬝ᵥ Pk *ᵥ y := by
        intro y z
        rw [polar, hQ', hQ', hQ', Matrix.mulVec_add, add_dotProduct, dotProduct_add,
          dotProduct_add]
        ring
      have h3 : Pk j i = Pk i j := congrFun (congrFun hPks i) j
      rw [LinearMap.toMatrix₂'_apply, polarBilin_apply_apply, h1, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, single_one_dotProduct, single_one_dotProduct,
        Matrix.smul_apply, smul_eq_mul, two_mul]
      exact congrArg (Pk i j + ·) h3
    have hdet : P.det ≠ 0 := by
      have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
        (Pi.basisFun F (Fin n))).mp hQ
      rwa [LinearMap.BilinForm.toMatrix_basisFun] at h
    refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (Pi.basisFun (AlgebraicClosure F) (Fin n))).mpr ?_
    rw [LinearMap.BilinForm.toMatrix_basisFun]
    change (LinearMap.toMatrix₂' (AlgebraicClosure F) (polarBilin Q')).det ≠ 0
    rw [hpolar, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · rw [← map_ofNat f 2]
      exact fun h => h2 ((map_eq_zero f).mp h)
    · change (P.map f).det ≠ 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact fun h => hdet ((map_eq_zero f).mp h)
  · intro g hg
    have h1 : (A g).map f = 1 := by
      have : Matrix.toLin' ((A g).map f) = Matrix.toLin' 1 := by
        rw [Matrix.toLin'_one]
        exact hg
      exact Matrix.toLin'.injective this
    have h3 : A g = 1 := by
      refine Matrix.map_injective f.injective ?_
      change (A g).map f = (1 : Matrix (Fin n) (Fin n) F).map f
      rw [h1, Matrix.map_one f f.map_zero f.map_one]
    refine LinearMap.toMatrix'.injective ?_
    change A g = LinearMap.toMatrix' 1
    rw [h3]
    exact LinearMap.toMatrix'_id.symm
  · rintro ⟨v, hv0, hv⟩
    by_contra hno
    have : Fintype G := Fintype.ofFinite G
    -- the equations `τ g x = x` have only the zero solution: take a left inverse
    let Φ : (Fin n → F) →ₗ[F] (G → Fin n → F) := LinearMap.pi fun g => τ g - 1
    have hΦ : LinearMap.ker Φ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      by_contra hx0
      refine hno ⟨x, hx0, fun g => sub_eq_zero.mp ?_⟩
      exact congrFun (LinearMap.mem_ker.mp hx) g
    obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
    let Ψg : G → (Fin n → F) →ₗ[F] (Fin n → F) := fun g =>
      Ψ ∘ₗ LinearMap.single F (fun _ : G => Fin n → F) g
    have hsum : ∑ g, Ψg g ∘ₗ (τ g - 1) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h1 : Ψ (Φ x) = x := LinearMap.congr_fun hΨ x
      have h3 : ∑ g, LinearMap.single F (fun _ : G => Fin n → F) g ((τ g - 1) x) = Φ x :=
        Finset.univ_sum_single (Φ x)
      rw [LinearMap.sum_apply, LinearMap.id_apply]
      conv_rhs => rw [← h1, ← h3, map_sum]
      rfl
    have hmat : ∑ g, LinearMap.toMatrix' (Ψg g) * (A g - 1) = 1 := by
      have h := congrArg LinearMap.toMatrix' hsum
      rw [map_sum, LinearMap.toMatrix'_id] at h
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h
      rw [LinearMap.toMatrix'_comp, map_sub]
      exact congrArg (fun M => LinearMap.toMatrix' (Ψg g) * (A g - M))
        (LinearMap.toMatrix'_id (R := F) (n := Fin n)).symm
    have hk : ∑ g, (LinearMap.toMatrix' (Ψg g)).map f * ((A g).map f - 1) = 1 := by
      have h := congrArg f.mapMatrix hmat
      rw [map_sum, map_one] at h
      refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h
      rw [map_mul, map_sub, map_one]
      rfl
    refine hv0 ?_
    have h := congrArg (fun M => M *ᵥ v) hk
    simp only [Matrix.sum_mulVec, Matrix.one_mulVec] at h
    rw [← h]
    refine Finset.sum_eq_zero fun g _ => ?_
    have h1 : (A g).map f *ᵥ v = v := hv g
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, h1, Matrix.one_mulVec, sub_self,
      Matrix.mulVec_zero]

/-! ## Coordinates -/

/-- A group of isometries of an `n`-dimensional space, written in coordinates. -/
theorem exists_coordinates {F D M : Type} [Field F] [Group D] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (n : ℕ) (hn : Module.finrank F M = n) (σ : Representation F D M)
    (QM : QuadraticForm F M) (hpres : Preserves σ QM)
    (hnd : (polarBilin QM : LinearMap.BilinForm F M).Nondegenerate) :
    ∃ (Q' : QuadraticForm F (Fin n → F)) (ψ : D →* semisimilarityGroup Q'),
      (polarBilin Q' : LinearMap.BilinForm F (Fin n → F)).Nondegenerate ∧
      (∀ d, ψ d = 1 ↔ σ d = 1) ∧
      ∀ T : Submodule F (Fin n → F), (∀ t ∈ T, Q' t = 0) →
        ∃ T0 : Submodule F M, (∀ t ∈ T0, QM t = 0) ∧
          Module.finrank F T0 = Module.finrank F T := by
  let e : M ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofFinrankEq M (Fin n → F) (by rw [hn, Module.finrank_fin_fun])
  let Q' : QuadraticForm F (Fin n → F) := QM.comp e.symm.toLinearMap
  have hback : ∀ (a b : D), a * b = 1 → ∀ x, e (σ a (e.symm (e (σ b (e.symm x))))) = x := by
    intro a b h x
    rw [e.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, h, map_one, Module.End.one_apply,
      e.apply_symm_apply]
  let π : D →* Equiv.Perm (Fin n → F) :=
    { toFun := fun d =>
        { toFun := fun x => e (σ d (e.symm x))
          invFun := fun x => e (σ d⁻¹ (e.symm x))
          left_inv := fun x => hback d⁻¹ d (inv_mul_cancel d) x
          right_inv := fun x => hback d d⁻¹ (mul_inv_cancel d) x }
      map_one' := Equiv.ext fun x => by
        change e (σ 1 (e.symm x)) = x
        rw [map_one, Module.End.one_apply, e.apply_symm_apply]
      map_mul' := fun a b => Equiv.ext fun x => by
        change e (σ (a * b) (e.symm x)) = e (σ a (e.symm (e (σ b (e.symm x)))))
        rw [e.symm_apply_apply, map_mul, Module.End.mul_apply] }
  have hπ : ∀ d, π d ∈ semisimilarityGroup Q' := by
    intro d
    refine ⟨fun x y => ?_, RingEquiv.refl F, 1, fun a v => ?_, fun v => ?_⟩
    · change e (σ d (e.symm (x + y))) = e (σ d (e.symm x)) + e (σ d (e.symm y))
      rw [map_add, map_add, map_add]
    · change e (σ d (e.symm (a • v))) = a • e (σ d (e.symm v))
      rw [map_smul, map_smul, map_smul]
    · change QM (e.symm (e (σ d (e.symm v)))) = ((1 : Fˣ) : F) * QM (e.symm v)
      rw [e.symm_apply_apply, hpres, Units.val_one, one_mul]
  refine ⟨Q', π.codRestrict (semisimilarityGroup Q') hπ, ?_, fun d => ⟨fun h => ?_, fun h => ?_⟩,
    fun T hT => ⟨T.map e.symm.toLinearMap, ?_, e.symm.finrank_map_eq T⟩⟩
  · refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (polar_isRefl Q')).mpr
      fun x hx => e.symm.map_eq_zero_iff.mp (hnd.1 _ fun y => ?_)
    have h : polarBilin Q' x (e y) = polarBilin QM (e.symm x) (e.symm (e y)) := by
      rw [polarBilin_apply_apply, polarBilin_apply_apply, polar, polar]
      change QM (e.symm (x + e y)) - QM (e.symm x) - QM (e.symm (e y)) = _
      rw [map_add]
    rw [e.symm_apply_apply] at h
    exact h.symm.trans (hx (e y))
  · refine LinearMap.ext fun m => e.injective ?_
    have h1 : π d (e m) = e m :=
      congrArg (fun a : semisimilarityGroup Q' => (a : Equiv.Perm (Fin n → F)) (e m)) h
    change e (σ d (e.symm (e m))) = e m at h1
    rwa [e.symm_apply_apply] at h1
  · refine Subtype.ext (Equiv.ext fun x => ?_)
    change e (σ d (e.symm x)) = x
    rw [h, Module.End.one_apply, e.apply_symm_apply]
  · rintro _ ⟨t, ht, rfl⟩
    exact hT t ht

/-! ## A singular fixed vector -/

/-- A group acting on a `16`-dimensional space of minus type in odd characteristic, in which
only elements of order divisible by `p` act trivially, satisfies factor-commutativity modulo
`O_p`. -/
theorem sixteen_minus (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {F U D : Type} [Field F] [Finite F]
    [CharP F p] [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Group D] [Finite D]
    (σ : Representation F D U) (QU : QuadraticForm F U) (hpres : Preserves σ QU)
    (hnd : (QuadraticMap.polarBilin QU : LinearMap.BilinForm F U).Nondegenerate)
    (h16 : Module.finrank F U = 16)
    (hminus : ∀ T : Submodule F U, (∀ t ∈ T, QU t = 0) → Module.finrank F T < 8)
    (hker : ∀ g : D, (orderOf g).Coprime p → σ g = 1 → g = 1) :
    FactorCommutativity D (pCore p D) := by
  obtain ⟨Q16, ψ, hnd16, hkerψ, hlift⟩ := exists_coordinates 16 h16 σ QU hpres hnd
  have hm : ∀ T : Submodule F (Fin 16 → F), (∀ t ∈ T, Q16 t = 0) →
      Module.finrank F T < 8 := by
    intro T hT
    obtain ⟨T0, hT0, hfr⟩ := hlift T hT
    rw [← hfr]
    exact hminus T0 hT0
  have : Finite (semisimilarityGroup Q16) := Subtype.finite
  have hfcH : FactorCommutativity ψ.range (pCore p ψ.range) :=
    ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
      (thm_5_2_3_orthogonal_of OrthoAux.coreAll
        (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2_proved p d hd L hirr hL hO hJ)
        p hp2 F Q16 hnd16 hm ψ.range ⊥).1
  have hk : IsPGroup p ψ.rangeRestrict.ker :=
    isPGroup_of_coprime p _ fun g hg hcop => hker g hcop
      ((hkerψ g).mp (MonoidHom.mem_ker.mp (ψ.ker_rangeRestrict ▸ hg)))
  exact PGroupAux.factorCommutativity_of_pKernel p ψ.rangeRestrict
    ψ.rangeRestrict_surjective hk hfcH

/-- A perfect group of isometries of minus type in dimension `18` with a singular fixed vector
satisfies factor-commutativity modulo `O_p`: it acts on the orthogonal complement of the line
modulo the line, which is again of minus type. -/
theorem singular_fixed (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {F V D : Type} [Field F]
    [Finite F] [CharP F p] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Group D]
    [Finite D] (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (τ : Representation F D V)
    (hτ : ∀ d, τ d = 1 → d = 1) (Q : QuadraticForm F V)
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F V).Nondegenerate)
    (hpres : Preserves τ Q) (hdim : Module.finrank F V = 18)
    (hminus : ∀ W : Submodule F V, (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (v : V) (hv0 : v ≠ 0) (hv : ∀ g, τ g v = v) (hQv : Q v = 0) :
    FactorCommutativity D (pCore p D) := by
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule F V, S = Submodule.span F {v} := ⟨_, rfl⟩
  have hvS : v ∈ S := hSdef ▸ Submodule.mem_span_singleton_self v
  have hfixS : ∀ g, ∀ s ∈ S, τ g s = s := by
    intro g s hs
    rw [hSdef] at hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [map_smul, hv]
  have hS : Inv τ S := fun g s hs => (hfixS g s hs).symm ▸ hs
  have hS1 : Module.finrank F S = 1 := hSdef ▸ finrank_span_singleton hv0
  have hsing : ∀ s ∈ S, Q s = 0 := by
    intro s hs
    rw [hSdef] at hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [QuadraticMap.map_smul, hQv, smul_zero]
  obtain ⟨M, hMdef⟩ : ∃ M : Submodule F V, M = perp Q S := ⟨_, rfl⟩
  have hM : Inv τ M := hMdef ▸ inv_perp hpres hS
  have hM17 : Module.finrank F M = 17 := by
    have h1 : Module.finrank F (perp Q S) = Module.finrank F V - Module.finrank F S :=
      LinearMap.BilinForm.finrank_orthogonal hQ S
    rw [hMdef]
    omega
  have hle : S ≤ M := hMdef ▸ le_perp_of_singular S hsing
  obtain ⟨Y, hYdef⟩ : ∃ Y : Submodule F M, Y = S.comap M.subtype := ⟨_, rfl⟩
  have hYS : ∀ y : M, y ∈ Y ↔ (y : V) ∈ S := fun y => by
    rw [hYdef]
    rfl
  have hrad : Y ≤ (Q.comp M.subtype).radical := by
    intro y hy
    have hyS := (hYS y).mp hy
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨show Q (y : V) = 0 from hsing _ hyS, fun m => ?_⟩
    have h0 : polar Q (y : V) (m : V) = 0 := by
      have hm : (m : V) ∈ perp Q S := hMdef ▸ m.2
      exact hm (y : V) hyS
    change Q ((y : V) + (m : V)) = Q (m : V)
    have hQy : Q (y : V) = 0 := hsing _ hyS
    rw [polar, hQy, sub_zero, sub_eq_zero] at h0
    exact h0
  have hY : Inv (subRep τ M hM) Y := fun g y hy => (hYS _).mpr (hS g _ ((hYS y).mp hy))
  obtain ⟨QU, hQU⟩ : ∃ QU : QuadraticForm F (M ⧸ Y),
      ∀ m : M, QU (Submodule.Quotient.mk m) = Q (m : V) :=
    ⟨(Q.comp M.subtype).lift Y hrad, fun _ => rfl⟩
  have hpolar : ∀ a b : M, polarBilin QU (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      polarBilin Q (a : V) (b : V) := by
    intro a b
    rw [polarBilin_apply_apply, polarBilin_apply_apply, polar, polar,
      ← Submodule.Quotient.mk_add, hQU, hQU, hQU]
    rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation F D (M ⧸ Y), σ = quotRep (subRep τ M hM) Y hY :=
    ⟨_, rfl⟩
  have hσmk : ∀ (g : D) (m : M),
      σ g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (subRep τ M hM g m) := by
    intro g m
    rw [hσ]
    rfl
  have hσpres : Preserves σ QU := by
    intro g x
    induction x using Submodule.Quotient.induction_on with
    | _ m =>
      rw [hσmk, hQU, hQU]
      exact hpres g m
  have hσnd : (polarBilin QU : LinearMap.BilinForm F (M ⧸ Y)).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (polar_isRefl QU)).mpr
      fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ m =>
      refine (Submodule.Quotient.mk_eq_zero Y).mpr ((hYS m).mpr ?_)
      have hm : (m : V) ∈ perp Q (perp Q S) := by
        intro y hy
        have h0 := hx (Submodule.Quotient.mk ⟨y, hMdef.symm ▸ hy⟩)
        rw [hpolar] at h0
        exact polar_isRefl Q _ _ h0
      have e : perp Q (perp Q S) = S :=
        LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) S
      rw [e] at hm
      exact hm
  have hY1 : Module.finrank F Y = 1 := by
    rw [← hS1, hYdef]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h16 : Module.finrank F (M ⧸ Y) = 16 := by
    have := Submodule.finrank_quotient_add_finrank Y
    omega
  -- the form on the quotient is again of minus type
  have hminus16 : ∀ T : Submodule F (M ⧸ Y), (∀ t ∈ T, QU t = 0) →
      Module.finrank F T < 8 := by
    intro T hT
    obtain ⟨T1, hT1⟩ : ∃ T1 : Submodule F M, T1 = T.comap Y.mkQ := ⟨_, rfl⟩
    have hmem : ∀ m : M, m ∈ T1 ↔ Y.mkQ m ∈ T := fun m => by
      rw [hT1]
      rfl
    have hsing1 : ∀ w ∈ T1.map M.subtype, Q w = 0 := by
      rintro _ ⟨m, hm, rfl⟩
      change Q (m : V) = 0
      rw [← hQU]
      exact hT _ ((hmem m).mp hm)
    have h9 := hminus _ hsing1
    rw [Submodule.finrank_map_subtype_eq] at h9
    let g : T1 →ₗ[F] T := (Y.mkQ.comp T1.subtype).codRestrict T fun x => (hmem _).mp x.2
    have hg : LinearMap.range g = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun ⟨y, hy⟩ => ?_
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective Y y
      exact ⟨⟨m, (hmem m).mpr hy⟩, rfl⟩
    have hk : LinearMap.ker g ≠ ⊥ := by
      obtain ⟨m, hm⟩ : ∃ m : M, (m : V) = v := ⟨⟨v, hle hvS⟩, rfl⟩
      have hmY : Y.mkQ m = 0 :=
        (Submodule.Quotient.mk_eq_zero Y).mpr ((hYS m).mpr (hm.symm ▸ hvS))
      have hm1 : m ∈ T1 := (hmem m).mpr (hmY.symm ▸ T.zero_mem)
      intro h
      have h1 : (⟨m, hm1⟩ : T1) ∈ LinearMap.ker g := LinearMap.mem_ker.mpr (Subtype.ext hmY)
      rw [h, Submodule.mem_bot] at h1
      have h2 : m = 0 := congrArg Subtype.val h1
      exact hv0 (by rw [← hm, h2]; rfl)
    have hkpos : 0 < Module.finrank F (LinearMap.ker g) :=
      Nat.pos_of_ne_zero fun h => hk (Submodule.finrank_eq_zero.mp h)
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hg, finrank_top] at hrn
    omega
  refine sixteen_minus p hp2 σ QU hσpres hσnd h16 hminus16 fun g hcop h1 => hτ g ?_
  have hYfix : subRep (subRep τ M hM) Y hY g = 1 :=
    LinearMap.ext fun y => Subtype.ext (Subtype.ext (hfixS g _ ((hYS _).mp y.2)))
  have hM1 : subRep τ M hM g = 1 :=
    act_eq_one p (subRep τ M hM) Y hY g hcop hYfix (hσ ▸ h1)
  have hq1 : Module.finrank F (V ⧸ M) = 1 := by
    have := Submodule.finrank_quotient_add_finrank M
    omega
  exact act_eq_one p τ M hM g hcop hM1 (line_trivial hD (quotRep τ M hM) hq1 g)

/-! ## Perfect groups of semisimilarities in dimension eighteen -/

section Eighteen

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p]
  (Q : QuadraticForm F (Fin 18 → F))
  (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F (Fin 18 → F)).Nondegenerate)
  (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)

include hQ hminus

/-- In odd characteristic a perfect group of semisimilarities of minus type in dimension `18`
satisfies factor-commutativity modulo `O_p`, or acts faithfully in dimension `16`. -/
theorem data_eighteen (hp2 : p ≠ 2) {D : Type} [Group D] [Finite D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (φ : D →* semisimilarityGroup Q)
    (hφ : Function.Injective φ) :
    FactorCommutativity D (pCore p D) ∨
      ∃ W : Submodule (AlgebraicClosure F) (Fin 17 → AlgebraicClosure F),
        Module.finrank (AlgebraicClosure F) W = 16 ∧
          ∃ σ : Representation (AlgebraicClosure F) D W, Function.Injective σ := by
  have hp : p.Prime := Fact.out
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq F p])
  have hiso := fun d => mem_isometry_of_perfect 18 Q hQ hD φ d
  let τ : Representation F D (Fin 18 → F) :=
    { toFun := fun d =>
        { toFun := (φ d).1
          map_add' := (hiso d).1
          map_smul' := (hiso d).2.1 }
      map_one' := LinearMap.ext fun x => by
        change (φ 1).1 x = x
        rw [map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun x => by
        change (φ (a * b)).1 x = (φ a).1 ((φ b).1 x)
        rw [map_mul]
        rfl }
  have hτ : ∀ d, τ d = 1 → d = 1 := by
    intro d hd
    have h1 : (φ d : Equiv.Perm (Fin 18 → F)) = 1 := Equiv.ext fun x => LinearMap.congr_fun hd x
    have h2 : φ d = 1 := Subtype.ext h1
    exact hφ (h2.trans (map_one φ).symm)
  have hpres : Preserves τ Q := fun d x => (hiso d).2.2 x
  have hdim : Module.finrank F (Fin 18 → F) = 18 := Module.finrank_fin_fun _
  obtain ⟨ρ, Q', hpres', hnd', hker, hrat⟩ := exists_base_change_odd h2F 18 Q hQ τ hpres
  have hρ : Function.Injective ρ := by
    intro a b e
    have h1 : ρ (a⁻¹ * b) = 1 := by
      rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
    exact inv_mul_eq_one.mp (hτ _ (hker _ h1))
  rcases fixed_or_pairs p hD ρ hρ (Module.finrank_fin_fun _) Q' hnd' hpres' with h | h
  · exact Or.inl (fc_of_normalized p D h)
  obtain ⟨v, hv0, hv⟩ := hrat h
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule F (Fin 18 → F), S = Submodule.span F {v} := ⟨_, rfl⟩
  have hvS : v ∈ S := hSdef ▸ Submodule.mem_span_singleton_self v
  have hfixS : ∀ g, ∀ s ∈ S, τ g s = s := by
    intro g s hs
    rw [hSdef] at hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [map_smul, hv]
  have hS : Inv τ S := fun g s hs => (hfixS g s hs).symm ▸ hs
  have hS1 : Module.finrank F S = 1 := hSdef ▸ finrank_span_singleton hv0
  obtain ⟨M, hMdef⟩ : ∃ M : Submodule F (Fin 18 → F), M = perp Q S := ⟨_, rfl⟩
  have hM : Inv τ M := hMdef ▸ inv_perp hpres hS
  have hM17 : Module.finrank F M = 17 := by
    have h1 : Module.finrank F (perp Q S) =
        Module.finrank F (Fin 18 → F) - Module.finrank F S :=
      LinearMap.BilinForm.finrank_orthogonal hQ S
    rw [hMdef]
    omega
  by_cases hQv : Q v = 0
  · -- a singular fixed vector
    exact Or.inl (singular_fixed p hp2 hD τ hτ Q hQ hpres hdim hminus v hv0 hv hQv)
  · -- a non-singular fixed vector
    have hdis : Disjoint M (perp Q M) := by
      have e : perp Q M = S := by
        rw [hMdef]
        exact LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) S
      rw [e, Submodule.disjoint_def]
      intro x hxM hxS
      have h0 : polarBilin Q v x = 0 := by
        have hx : x ∈ perp Q S := hMdef ▸ hxM
        exact hx v hvS
      rw [hSdef] at hxS
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
      rw [map_smul, polarBilin_apply_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, zero_smul]
      · exact absurd h (mul_ne_zero h2F hQv)
    have htop : S ⊔ M = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S M
      have h3 : S ⊓ M = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
        have e : perp Q M = S := by
          rw [hMdef]
          exact LinearMap.BilinForm.orthogonal_orthogonal hQ (polar_isRefl Q) S
        exact Submodule.disjoint_def.mp hdis x hx.2 (e.symm ▸ hx.1)
      rw [h3, finrank_bot] at h1
      omega
    obtain ⟨Q17, ψ, hnd17, hkerψ, -⟩ := exists_coordinates 17 hM17 (subRep τ M hM)
      (Q.comp M.subtype) (preserves_sub hpres M hM) (nondeg_restrict M hdis)
    have hψ : Function.Injective ψ := by
      refine (injective_iff_map_eq_one ψ).mpr fun d hd => hτ d ?_
      have h1 : subRep τ M hM d = 1 := (hkerψ d).mp hd
      refine LinearMap.ext fun x => ?_
      obtain ⟨s, hs, m, hm, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
      have h3 : τ d m = m := congrArg Subtype.val (DFunLike.congr_fun h1 (⟨m, hm⟩ : M))
      rw [map_add, hfixS d s hs, h3]
      rfl
    rcases data_seventeen p Q17 hnd17 hD ψ hψ with h | h
    · exact Or.inl (fc_of_normalized p D h)
    · exact Or.inr h

variable {A : Type} [Group A] [Finite A] (φ : A →* semisimilarityGroup Q)
  (hφ : Function.Injective φ)

include hφ

theorem cores_eighteen (M : Subgroup A) :
    FactorCommutativity M (pCore p M) ∨ FactorCommutativity M (pCore 2 M) := by
  by_cases hp2 : p = 2
  · have : Finite (semisimilarityGroup Q) := Subtype.finite
    let χ : M →* Equiv.Perm (Fin 18 → F) := (semisimilarityGroup Q).subtype.comp
      (φ.comp M.subtype)
    refine Or.inl (ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
      (OneSlotAux.fc_semilinear p 18 (Or.inr ⟨hp2, by omega⟩) χ
        ((semisimilarityGroup Q).subtype_injective.comp (hφ.comp M.subtype_injective))
        (fun m => semisimilarity_le_semilinear Q (φ m.1).2) ⊥))
  have hPt : ⁅(⊤ : Subgroup (derivedLimit M)), (⊤ : Subgroup (derivedLimit M))⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect M)
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  rcases data_eighteen p Q hQ hminus hp2 hPt
    (φ.comp (M.subtype.comp (derivedLimit M).subtype))
    (hφ.comp (M.subtype_injective.comp (derivedLimit M).subtype_injective))
    with h | ⟨W, hW, σ, hσ⟩
  · exact Or.inl (SolvableOverAux.fc_of_derivedLimit p M h)
  · exact cores_of_sixteen p σ hσ hW

theorem five_eighteen (M : Subgroup A) (L : Subgroup M)
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (h5 : 5 ≤ Nat.card (Factors L)) :
    FactorCommutativity L (pCore p L) := by
  by_cases hp2 : p = 2
  · have : Finite (semisimilarityGroup Q) := Subtype.finite
    let χ : L →* Equiv.Perm (Fin 18 → F) := (semisimilarityGroup Q).subtype.comp
      (φ.comp (M.subtype.comp L.subtype))
    exact ImmunityAux.factorCommutativity_of_equiv p QuotientGroup.quotientBot
      (OneSlotAux.fc_semilinear p 18 (Or.inr ⟨hp2, by omega⟩) χ
        ((semisimilarityGroup Q).subtype_injective.comp
          (hφ.comp (M.subtype_injective.comp L.subtype_injective)))
        (fun m => semisimilarity_le_semilinear Q (φ m.1.1).2) ⊥)
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  rcases data_eighteen p Q hQ hminus hp2 hL (φ.comp (M.subtype.comp L.subtype))
    (hφ.comp (M.subtype_injective.comp L.subtype_injective)) with h | ⟨W, hW, σ, hσ⟩
  · exact h
  · exact fc_of_five p σ hσ hW hL h5

end Eighteen

/-- Let `Γ` have a normal subgroup `N` with solvable quotient, where `N` is a quotient of a group
`A` of semisimilarities of minus type in dimension `18`. Then the induction over sections applies
to `Γ`. -/
theorem layered_extension_orthogonal18 (hOut : SchreierConjecture) (F : Type) [Field F]
    [Finite F] (Q : QuadraticForm F (Fin 18 → F))
    (hQ : (QuadraticMap.polarBilin Q : LinearMap.BilinForm F (Fin 18 → F)).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (Γ : Type) [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal]
    (hq : Group.IsSolvable (Γ ⧸ N)) (A : Subgroup (semisimilarityGroup Q)) (f : A →* N)
    (hf : Function.Surjective f) : Layered Γ := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  exact layered_over hOut (ringChar F) 18 (by norm_num) Γ N hq A
    ((semisimilarityGroup Q).subtype.comp A.subtype)
    ((semisimilarityGroup Q).subtype_injective.comp A.subtype_injective)
    (fun a => semisimilarity_le_semilinear Q a.1.2)
    (cores_eighteen (ringChar F) Q hQ hminus A.subtype A.subtype_injective)
    (five_eighteen (ringChar F) Q hQ hminus A.subtype A.subtype_injective) f hf

end EighteenAux

/-- Theorem 8.2(3), `ΓO⁻(18, q)` and its subgroups, given Schreier's conjecture: a group of
semisimilarities of a quadratic form in `18` variables over a finite field, with non-degenerate
polar form and no totally singular subspace of dimension `9`, is solved at every arity. -/
theorem thm_8_2_3_orthogonal18_proved (hOut : SchreierConjecture) (F : Type) [Field F]
    [Finite F] (Q : QuadraticForm F (Fin 18 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (A : Subgroup (semisimilarityGroup Q)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* A)) r k := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  have : Subsingleton (A ⧸ (⊤ : Subgroup A)) := QuotientGroup.subsingleton_quotient_top
  let e : A ≃* (⊤ : Subgroup A) := Subgroup.topEquiv.symm
  exact LargeAux.solves_of_layered hOut A
    (EighteenAux.layered_extension_orthogonal18 hOut F Q hQ hminus A ⊤ inferInstance A
      e.toMonoidHom e.surjective) r hr

/-- Theorem 8.2(3), `Aut(PΩ⁻(18, q))`, given Schreier's conjecture: `Aut(S)` is solved at every
arity for a finite simple quotient `S` of a group of semisimilarities of minus type in dimension
`18`. -/
theorem thm_8_2_3_orthogonal18_aut_proved (hOut : SchreierConjecture) (F : Type) [Field F]
    [Finite F] (Q : QuadraticForm F (Fin 18 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semisimilarityGroup Q))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (MulAut S) := Finite.of_injective (fun e : MulAut S => (e : S → S))
    DFunLike.coe_injective
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have : I.Normal := by
    refine ⟨fun x hx a => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨a s, MulEquiv.ext fun t => ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  let g : A →* I := (MulAut.conj : S →* MulAut S).rangeRestrict.comp f
  have hg : Function.Surjective g :=
    (MulAut.conj : S →* MulAut S).rangeRestrict_surjective.comp hf
  exact LargeAux.solves_of_layered hOut (MulAut S)
    (EighteenAux.layered_extension_orthogonal18 hOut F Q hQ hminus (MulAut S) I (hOut S) A g
      hg) r hr

end CosetCSP
