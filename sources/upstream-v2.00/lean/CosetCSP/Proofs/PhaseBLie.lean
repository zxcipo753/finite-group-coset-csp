/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PhaseBExamples
import CosetCSP.Proofs.PhaseASections

/-!
# Two further examples of Phase-B groups

* `phaseB_symplectic`: `Sp(10, F)` for a finite field `F` with more than three elements, through
  the embedding of `SL(2, F) ≀ A_5`.
* `phaseB_of_surjective_perm`: every finite group which maps onto `S_74`.
-/

open scoped commutatorElement MatrixGroups
open Matrix

namespace CosetCSP

namespace PhaseBLieAux

variable (F : Type) [Field F]

/-- The matrix of a permutation of the five symplectic planes, on one of the two halves. -/
def perm (s : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of fun i j => if s.symm i = j then 1 else 0

theorem diagonal_mul_perm (a : Fin 5 → F) (s : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    (diagonal a * perm F s) i j = if s.symm i = j then a i else 0 := by
  rw [diagonal_mul]
  simp [perm]

theorem perm_mul_diagonal (a : Fin 5 → F) (s : Equiv.Perm (Fin 5)) :
    perm F s * diagonal a = diagonal (fun i => a (s.symm i)) * perm F s := by
  ext i j
  rw [mul_diagonal, diagonal_mul_perm]
  by_cases h : s.symm i = j
  · simp [perm, h]
  · simp [perm, h]

theorem perm_mul (s t : Equiv.Perm (Fin 5)) : perm F s * perm F t = perm F (s * t) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (s.symm i)]
  · change (if s.symm i = s.symm i then (1 : F) else 0) *
        (if t.symm (s.symm i) = j then 1 else 0) = if (s * t).symm i = j then 1 else 0
    rw [ite_eq_left rfl, one_mul]
    rfl
  · intro l _ hl
    change (if s.symm i = l then (1 : F) else 0) * _ = 0
    rw [ite_eq_right (Ne.symm hl), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem perm_one : perm F 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact if_congr Iff.rfl rfl rfl

theorem perm_transpose (s : Equiv.Perm (Fin 5)) : perm F s * (perm F s)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (s.symm i)]
  · change (if s.symm i = s.symm i then (1 : F) else 0) *
        (if s.symm j = s.symm i then 1 else 0) = (1 : Matrix (Fin 5) (Fin 5) F) i j
    rw [ite_eq_left rfl, one_mul, Matrix.one_apply]
    exact if_congr ⟨fun h => (s.symm.injective h).symm, fun h => by rw [h]⟩ rfl rfl
  · intro l _ hl
    change (if s.symm i = l then (1 : F) else 0) * _ = 0
    rw [ite_eq_right (Ne.symm hl), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The block matrix of five elements of `SL(2, F)`, one on each symplectic plane. -/
def blocks (g : Fin 5 → SL(2, F)) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) F :=
  fromBlocks (diagonal fun i => (g i).1 0 0) (diagonal fun i => (g i).1 0 1)
    (diagonal fun i => (g i).1 1 0) (diagonal fun i => (g i).1 1 1)

/-- The permutation matrix on both halves. -/
def both (s : Equiv.Perm (Fin 5)) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) F :=
  fromBlocks (perm F s) 0 0 (perm F s)

theorem blocks_mul (g h : Fin 5 → SL(2, F)) : blocks F g * blocks F h = blocks F (g * h) := by
  have e : ∀ (i : Fin 5) (a b : Fin 2),
      ((g * h) i).1 a b = (g i).1 a 0 * (h i).1 0 b + (g i).1 a 1 * (h i).1 1 b := by
    intro i a b
    change ((g i).1 * (h i).1) a b = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [blocks, fromBlocks_multiply, diagonal_mul_diagonal, diagonal_add, e]

theorem both_mul (s t : Equiv.Perm (Fin 5)) : both F s * both F t = both F (s * t) := by
  simp [both, fromBlocks_multiply, perm_mul]

theorem both_blocks (s : Equiv.Perm (Fin 5)) (g : Fin 5 → SL(2, F)) :
    both F s * blocks F g = blocks F (fun i => g (s.symm i)) * both F s := by
  simp only [both, blocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, perm_mul_diagonal]

theorem blocks_symplectic (g : Fin 5 → SL(2, F)) :
    blocks F g ∈ symplecticGroup (Fin 5) F := by
  rw [SymplecticGroup.mem_iff]
  have hdet : ∀ i, (g i).1 0 0 * (g i).1 1 1 - (g i).1 0 1 * (g i).1 1 0 = 1 := fun i => by
    rw [← Matrix.det_fin_two]
    exact (g i).2
  simp only [blocks, Matrix.J, fromBlocks_transpose, diagonal_transpose, fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    diagonal_mul_diagonal]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, diagonal_apply, Matrix.zero_apply,
      Matrix.one_apply]
    split_ifs
    all_goals first
      | ring1
      | linear_combination hdet i
      | linear_combination -hdet i

theorem both_symplectic (s : Equiv.Perm (Fin 5)) : both F s ∈ symplecticGroup (Fin 5) F := by
  rw [SymplecticGroup.mem_iff]
  simp only [both, Matrix.J, fromBlocks_transpose, transpose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero, perm_transpose]

/-- The wreath product `SL(2, F) ≀ A_5` inside `Sp(10, F)`. -/
def embed : Wreath SL(2, F) (alternatingGroup (Fin 5)) →* symplecticGroup (Fin 5) F where
  toFun w := ⟨blocks F w.left * both F w.right.1,
    mul_mem (blocks_symplectic F w.left) (both_symplectic F w.right.1)⟩
  map_one' := by
    refine Subtype.ext ?_
    change blocks F 1 * both F 1 = 1
    have h1 : blocks F 1 = 1 := by
      rw [blocks, ← fromBlocks_one]
      congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [h]
    have h2 : both F 1 = 1 := by rw [both, perm_one, fromBlocks_one]
    rw [h1, h2, mul_one]
  map_mul' a b := by
    refine Subtype.ext ?_
    change blocks F (a.left * fun i => b.left (a.right.1.symm i)) *
        both F (a.right.1 * b.right.1) =
      blocks F a.left * both F a.right.1 * (blocks F b.left * both F b.right.1)
    rw [← blocks_mul, ← both_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (both F a.right.1), both_blocks, Matrix.mul_assoc]

theorem embed_entry (w : Wreath SL(2, F) (alternatingGroup (Fin 5))) :
    (embed F w).1 = fromBlocks
      (diagonal (fun i => (w.left i).1 0 0) * perm F w.right.1)
      (diagonal (fun i => (w.left i).1 0 1) * perm F w.right.1)
      (diagonal (fun i => (w.left i).1 1 0) * perm F w.right.1)
      (diagonal (fun i => (w.left i).1 1 1) * perm F w.right.1) := by
  change blocks F w.left * both F w.right.1 = _
  simp only [blocks, both, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add]

theorem embed_injective : Function.Injective (embed F) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro w hw
  have h1 : (embed F w).1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hw)
  rw [embed_entry, ← fromBlocks_one, fromBlocks_inj] at h1
  obtain ⟨h00, h01, h10, h11⟩ := h1
  have hs : ∀ i, w.right.1.symm i = i := by
    intro i
    by_contra hi
    have a0 := congrFun (congrFun h00 i) (w.right.1.symm i)
    have b0 := congrFun (congrFun h01 i) (w.right.1.symm i)
    rw [diagonal_mul_perm, ite_eq_left rfl, Matrix.one_apply_ne (Ne.symm hi)] at a0
    rw [diagonal_mul_perm, ite_eq_left rfl, Matrix.zero_apply] at b0
    have hdet := (w.left i).2
    rw [Matrix.det_fin_two, a0, b0, zero_mul, zero_mul, sub_zero] at hdet
    exact zero_ne_one hdet
  have hr : w.right = 1 := Subtype.ext (Equiv.ext fun i => by
    change w.right.1 i = i
    have h := congrArg w.right.1 (hs i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm)
  refine SemidirectProduct.ext (funext fun i => ?_) hr
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  change (w.left i).1 a b = (1 : Matrix (Fin 2) (Fin 2) F) a b
  have c00 := congrFun (congrFun h00 i) i
  have c01 := congrFun (congrFun h01 i) i
  have c10 := congrFun (congrFun h10 i) i
  have c11 := congrFun (congrFun h11 i) i
  rw [diagonal_mul_perm, ite_eq_left (hs i)] at c00 c01 c10 c11
  rw [Matrix.one_apply_eq] at c00 c11
  rw [Matrix.zero_apply] at c01 c10
  fin_cases a <;> fin_cases b
  · simpa using c00
  · simpa using c01
  · simpa using c10
  · simpa using c11

/-- `SL(2, F)` is perfect if the finite field `F` has more than three elements. -/
theorem perfect_sl2 [Finite F] (hF : 3 < Nat.card F) : commutator SL(2, F) = ⊤ := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨a, ha, hasq⟩ : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1, -1} := fun a _ => by
      by_cases h0 : a = 0
      · simp [h0]
      rcases sq_eq_one_iff.mp (h a h0) with h1 | h1 <;> simp [h1]
    have h1 := (Finset.card_le_card hsub).trans Finset.card_le_three
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
    omega
  exact Matrix.SL2.commutator_eq_top ha hasq

/-- `SL(2, F) ≀ A_5` is not Phase A if the finite field `F` has more than three elements. -/
theorem not_phaseA_wreath_sl2 [Finite F] (hF : 3 < Nat.card F) :
    ¬ IsPhaseA (Wreath SL(2, F) (alternatingGroup (Fin 5))) := by
  classical
  intro h1
  have hperf := perfect_sl2 F hF
  have hnt : Nontrivial SL(2, F) := by
    refine ⟨⟨SpecialLinearGroup.transvection zero_ne_one 1, 1, fun h => ?_⟩⟩
    have h1 := congrArg (fun g : SL(2, F) => g.1 0 1) h
    simp [SpecialLinearGroup.transvection_coe] at h1
  -- a simple quotient of `SL(2, F)`
  have hne : {N : Subgroup SL(2, F) | N.Normal ∧ N ≠ ⊤}.Nonempty :=
    ⟨⊥, inferInstance, bot_ne_top⟩
  obtain ⟨N, ⟨hN, hNtop⟩, hmax⟩ := wellFounded_gt.has_min _ hne
  have hsimple : IsSimpleGroup (SL(2, F) ⧸ N) := by
    have : Nontrivial (SL(2, F) ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
    refine ⟨fun K hK => ?_⟩
    by_cases h : K.comap (QuotientGroup.mk' N) = ⊤
    · refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact (show y ∈ K.comap (QuotientGroup.mk' N) from h ▸ Subgroup.mem_top y)
    · refine Or.inl ?_
      have hle : N ≤ K.comap (QuotientGroup.mk' N) := fun x hx => by
        rw [Subgroup.mem_comap, show QuotientGroup.mk' N x = 1 from
          (QuotientGroup.eq_one_iff x).mpr hx]
        exact one_mem _
      have heq : N = K.comap (QuotientGroup.mk' N) := by
        by_contra hne'
        exact hmax _ ⟨hK.comap _, h⟩ (lt_of_le_of_ne hle hne')
      refine (Subgroup.eq_bot_iff_forall K).mpr fun x hx => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact (QuotientGroup.eq_one_iff y).mpr (heq.ge hx)
  have hnsol : ¬ Group.IsSolvable (SL(2, F) ⧸ N) := by
    intro hs
    have h1 : ⁅(⊤ : Subgroup (SL(2, F) ⧸ N)), (⊤ : Subgroup (SL(2, F) ⧸ N))⁆ = ⊤ := by
      have h2 := congrArg (Subgroup.map (QuotientGroup.mk' N))
        (show ⁅(⊤ : Subgroup SL(2, F)), (⊤ : Subgroup SL(2, F))⁆ = ⊤ by
          rw [← commutator_def]
          exact hperf)
      rwa [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at h2
    have : Nontrivial (SL(2, F) ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
    obtain ⟨x, hx⟩ := exists_ne (1 : SL(2, F) ⧸ N)
    exact hx (PermBoundAux.trivial_of_perfect_solvable h1 x)
  -- the wreath product over the simple quotient is a quotient of the one inside `Sp(10, F)`
  let q : Wreath SL(2, F) (alternatingGroup (Fin 5)) →*
      Wreath (SL(2, F) ⧸ N) (alternatingGroup (Fin 5)) :=
    SemidirectProduct.map
      (MonoidHom.pi fun i => (QuotientGroup.mk' N).comp (Pi.evalMonoidHom _ i))
      (MonoidHom.id _) (fun _ => rfl)
  have hq : Function.Surjective q := by
    intro w
    choose g hg using fun i => QuotientGroup.mk'_surjective N (w.left i)
    exact ⟨⟨g, w.right⟩, SemidirectProduct.ext (funext hg) rfl⟩
  have : Finite (Wreath SL(2, F) (alternatingGroup (Fin 5))) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have := hsimple
  exact PhaseBAux.not_phaseA_wreath hnsol (phaseA_of_surjective q hq h1)

/-- A group which contains `SL(2, F) ≀ A_5`, `F` with more than three elements, is not
Phase A. -/
theorem phaseB_of_injective_wreath [Finite F] (hF : 3 < Nat.card F) {G : Type} [Group G]
    (f : Wreath SL(2, F) (alternatingGroup (Fin 5)) →* G) (hf : Function.Injective f) :
    IsPhaseB G := by
  intro hA
  have h2 := ResidualAux.phaseA_subgroup hA f.range
  let e := MonoidHom.ofInjective hf
  exact not_phaseA_wreath_sl2 F hF
    (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective h2)

/-- `Sp(10, F)` is a Phase-B group if the finite field `F` has more than three elements. -/
theorem phaseB_symplectic [Finite F] (hF : 3 < Nat.card F) :
    IsPhaseB (symplecticGroup (Fin 5) F) :=
  phaseB_of_injective_wreath F hF (embed F) (embed_injective F)

/-- Every finite group which maps onto `S_74` is a Phase-B group. -/
theorem phaseB_of_surjective_perm (G : Type) [Group G] [Finite G]
    (f : G →* Equiv.Perm (Fin 74)) (hf : Function.Surjective f) : IsPhaseB G := by
  intro hA
  have h1 := phaseA_of_surjective f hf hA
  let g : Equiv.Perm (Fin 25) →* Equiv.Perm (Fin 74) :=
    Equiv.Perm.extendDomainHom (Fin.castLEquiv (show 25 ≤ 74 by norm_num))
  let c : alternatingGroup (Fin 25) →* Equiv.Perm (Fin 74) :=
    g.comp (alternatingGroup (Fin 25)).subtype
  have hc : Function.Injective c :=
    (Equiv.Perm.extendDomainHom_injective _).comp (Subgroup.subtype_injective _)
  have h2 := ResidualAux.phaseA_subgroup h1 c.range
  let e := MonoidHom.ofInjective hc
  exact text_phaseB_alt_proved (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective h2)

end PhaseBLieAux

end CosetCSP
