/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Orthogonal
import CosetCSP.Proofs.PermBounds
import CosetCSP.Proofs.PhaseBExamples

/-!
# Theorem 5.1(3): sharpness at dimension `15`

Over a finite field `F` of odd characteristic with at least five elements, `PSL(2, F)` acts by
conjugation on the trace-zero `2 × 2` matrices and preserves the determinant. So it lies in the
commutator subgroup `Ω` of the isometry group of a non-degenerate ternary form. The orthogonal sum
of five copies of that form carries `Ω ≀ A_5`, which lies in the commutator subgroup of its
isometry group and is a Phase-B group.
-/

namespace CosetCSP

namespace OrthoSharpAux

open QuadraticMap Matrix
open scoped commutatorElement MatrixGroups

variable (F : Type) [Field F]

/-- The ternary form `v₀² + v₁ v₂`, minus the determinant of the trace-zero matrix
`!![v₀, v₁; v₂, -v₀]`. -/
def Q₃ : QuadraticForm F (Fin 3 → F) :=
  linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    linMulLin (LinearMap.proj 1) (LinearMap.proj 2)

/-- The coordinate `j` of the block `i` among the fifteen coordinates. -/
abbrev idx : Fin 5 × Fin 3 ≃ Fin 15 := finProdFinEquiv

/-- The orthogonal sum of five copies of `Q₃`, on `F^15` seen as five blocks of three
coordinates. -/
def Q₁₅ : QuadraticForm F (Fin 15 → F) :=
  ∑ i : Fin 5, (Q₃ F).comp (LinearMap.funLeft F F fun j => idx (i, j))

theorem Q₃_apply (v : Fin 3 → F) : Q₃ F v = v 0 * v 0 + v 1 * v 2 := rfl

theorem Q₁₅_apply (v : Fin 15 → F) :
    Q₁₅ F v = ∑ i : Fin 5, Q₃ F fun j => v (idx (i, j)) := by
  simp only [Q₁₅, _root_.sum_apply]
  rfl

theorem polar_Q₃ (u v : Fin 3 → F) :
    polar (Q₃ F) u v = 2 * u 0 * v 0 + u 1 * v 2 + u 2 * v 1 := by
  simp only [polar, Q₃_apply, Pi.add_apply]
  ring

theorem nondeg_Q₃ (h2 : (2 : F) ≠ 0) :
    (polarBilin (Q₃ F) : LinearMap.BilinForm F (Fin 3 → F)).Nondegenerate := by
  have symm : ∀ u v, polarBilin (Q₃ F) u v = polarBilin (Q₃ F) v u := fun u v =>
    polar_comm (Q₃ F) u v
  have key : ∀ u, (∀ v, polarBilin (Q₃ F) u v = 0) → u = 0 := by
    intro u hu
    have h0 := hu (Pi.single 0 1)
    have h1 := hu (Pi.single 2 1)
    have h3 := hu (Pi.single 1 1)
    simp only [polarBilin_apply_apply, polar_Q₃] at h0 h1 h3
    simp [h2] at h0 h1 h3
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h3
  exact ⟨key, fun v hv => key v fun u => (symm v u).trans (hv u)⟩

theorem polar_Q₁₅ (u v : Fin 15 → F) :
    polar (Q₁₅ F) u v = ∑ i : Fin 5, polar (Q₃ F) (fun j => u (idx (i, j)))
      (fun j => v (idx (i, j))) := by
  simp only [polar, Q₁₅_apply, ← Finset.sum_sub_distrib]
  rfl

theorem nondeg_Q₁₅ (h2 : (2 : F) ≠ 0) :
    (polarBilin (Q₁₅ F) : LinearMap.BilinForm F (Fin 15 → F)).Nondegenerate := by
  have symm : ∀ u v, polarBilin (Q₁₅ F) u v = polarBilin (Q₁₅ F) v u := fun u v =>
    polar_comm (Q₁₅ F) u v
  have key : ∀ u, (∀ v, polarBilin (Q₁₅ F) u v = 0) → u = 0 := by
    intro u hu
    have hblock : ∀ i : Fin 5, (fun j => u (idx (i, j))) = 0 := by
      intro i
      refine (nondeg_Q₃ F h2).1 _ fun w => ?_
      let v : Fin 15 → F := fun m =>
        if (idx.symm m : Fin 5 × Fin 3).1 = i then
          w (idx.symm m : Fin 5 × Fin 3).2 else 0
      have hv : ∀ i' j, v (idx (i', j)) = if i' = i then w j else 0 := by
        intro i' j
        simp only [v, Equiv.symm_apply_apply]
      have h := hu v
      rw [polarBilin_apply_apply, polar_Q₁₅, Finset.sum_eq_single i] at h
      · simpa [hv] using h
      · intro i' _ hi'
        have : (fun j => v (idx (i', j))) = 0 := funext fun j => by
          simp [hv, hi']
        rw [this, polar_zero_right]
      · exact fun h => absurd (Finset.mem_univ i) h
    funext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idx.surjective m
    exact congrFun (hblock i) j
  exact ⟨key, fun v hv => key v fun u => (symm v u).trans (hv u)⟩

/-- The trace-zero matrix with coordinates `v`. -/
def mat (v : Fin 3 → F) : Matrix (Fin 2) (Fin 2) F := !![v 0, v 1; v 2, -v 0]

/-- The coordinates of a matrix. -/
def coords (M : Matrix (Fin 2) (Fin 2) F) : Fin 3 → F := ![M 0 0, M 0 1, M 1 0]

theorem coords_mat (v : Fin 3 → F) : coords F (mat F v) = v := by
  funext i
  fin_cases i <;> rfl

theorem mat_coords (M : Matrix (Fin 2) (Fin 2) F) (h : M.trace = 0) :
    mat F (coords F M) = M := by
  rw [Matrix.trace_fin_two, add_comm, add_eq_zero_iff_eq_neg] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, coords, h]

theorem trace_mat (v : Fin 3 → F) : (mat F v).trace = 0 := by
  simp [mat, Matrix.trace_fin_two]

theorem det_mat (v : Fin 3 → F) : (mat F v).det = -Q₃ F v := by
  rw [Matrix.det_fin_two, Q₃_apply]
  simp [mat]
  ring

/-- Conjugation by an element of `SL(2, F)` on the coordinates of trace-zero matrices. -/
def conjFun (g : SL(2, F)) (v : Fin 3 → F) : Fin 3 → F :=
  coords F ((g : Matrix (Fin 2) (Fin 2) F) * mat F v * (g⁻¹ : SL(2, F)))

theorem inv_mul_coe (g : SL(2, F)) :
    ((g⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem mat_conj (g : SL(2, F)) (v : Fin 3 → F) :
    mat F (conjFun F g v) =
      (g : Matrix (Fin 2) (Fin 2) F) * mat F v * (g⁻¹ : SL(2, F)) := by
  refine mat_coords F _ ?_
  rw [Matrix.trace_mul_cycle, inv_mul_coe, one_mul, trace_mat]

theorem conjFun_mul (g h : SL(2, F)) (v : Fin 3 → F) :
    conjFun F (g * h) v = conjFun F g (conjFun F h v) := by
  change coords F _ = coords F _
  rw [mat_conj, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_assoc]

theorem conjFun_one (v : Fin 3 → F) : conjFun F 1 v = v := by
  rw [conjFun, inv_one, Matrix.SpecialLinearGroup.coe_one, one_mul, mul_one, coords_mat]

/-- The permutation of `F^3` given by conjugation. -/
def conjPerm : SL(2, F) →* Equiv.Perm (Fin 3 → F) where
  toFun g :=
    { toFun := conjFun F g
      invFun := conjFun F g⁻¹
      left_inv := fun v => by rw [← conjFun_mul, inv_mul_cancel, conjFun_one]
      right_inv := fun v => by rw [← conjFun_mul, mul_inv_cancel, conjFun_one] }
  map_one' := Equiv.ext (conjFun_one F)
  map_mul' g h := Equiv.ext (conjFun_mul F g h)

theorem conjPerm_mem (g : SL(2, F)) : conjPerm F g ∈ isometryGroup (Q₃ F) := by
  refine ⟨fun x y => ?_, fun a x => ?_, fun v => ?_⟩
  · change conjFun F g (x + y) = conjFun F g x + conjFun F g y
    have : mat F (x + y) = mat F x + mat F y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat, add_comm]
    rw [conjFun, this, Matrix.mul_add, Matrix.add_mul]
    funext i
    fin_cases i <;> rfl
  · change conjFun F g (a • x) = a • conjFun F g x
    have : mat F (a • x) = a • mat F x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat]
    rw [conjFun, this, Matrix.mul_smul, Matrix.smul_mul]
    funext i
    fin_cases i <;> rfl
  · change Q₃ F (conjFun F g v) = Q₃ F v
    have h := det_mat F (conjFun F g v)
    rw [mat_conj, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, det_mat] at h
    exact (neg_injective h).symm

/-- Conjugation as a homomorphism to the isometry group. -/
def conjIso : SL(2, F) →* isometryGroup (Q₃ F) := (conjPerm F).codRestrict _ (conjPerm_mem F)

theorem ker_conjIso : (conjIso F).ker = Subgroup.center SL(2, F) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  have hfix : conjIso F g = 1 ↔ ∀ v, (g : Matrix (Fin 2) (Fin 2) F) * mat F v =
      mat F v * (g : Matrix (Fin 2) (Fin 2) F) := by
    constructor
    · intro h v
      have h1 : conjFun F g v = v :=
        Equiv.ext_iff.mp (congrArg Subtype.val h) v
      have h2 := mat_conj F g v
      rw [h1] at h2
      conv_rhs => rw [h2]
      rw [Matrix.mul_assoc, inv_mul_coe, Matrix.mul_one]
    · intro h
      refine Subtype.ext (Equiv.ext fun v => ?_)
      change conjFun F g v = v
      rw [conjFun, h, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, coords_mat]
  rw [hfix]
  constructor
  · intro h x
    have h1 := h ![0, 1, 0]
    have h2 := h ![0, 0, 1]
    have e1 := congrFun (congrFun h1 0) 0
    have e2 := congrFun (congrFun h1 0) 1
    have e3 := congrFun (congrFun h2 0) 0
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
    refine Subtype.ext ?_
    change (x : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F) * (x : Matrix (Fin 2) (Fin 2) F)
    have hscalar : (g : Matrix (Fin 2) (Fin 2) F) =
        Matrix.scalar (Fin 2) ((g : Matrix (Fin 2) (Fin 2) F) 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, e3]
    rw [hscalar]
    exact ((Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq).symm
  · intro h v
    have hmem : g ∈ Subgroup.center SL(2, F) := Subgroup.mem_center_iff.mpr h
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hmem
    rw [← hr]
    exact (Matrix.scalar_commute r (fun _ => Commute.all _ _) _).eq

/-- `PSL(2, F)` embeds into the isometry group of `Q₃`. -/
def pslIso : PSL(2, F) →* isometryGroup (Q₃ F) :=
  QuotientGroup.lift (Subgroup.center SL(2, F)) (conjIso F) (ker_conjIso F).ge

theorem pslIso_injective : Function.Injective (pslIso F) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) x
  refine (QuotientGroup.eq_one_iff g).mpr ?_
  rw [← ker_conjIso]
  exact hx

theorem exists_sq_ne_one [Finite F] (h5 : 5 ≤ Nat.card F) : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  have := Fintype.ofFinite F
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset F) ⊆ {0, 1, -1} := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    rcases sq_eq_one_iff.mp (hc a ha) with h | h <;> simp [h]
  have h := (Finset.card_le_card this).trans Finset.card_le_three
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  omega

end OrthoSharpAux

open OrthoSharpAux QuadraticMap in
/-- Theorem 5.1(3), sharpness at dimension `15`. -/
theorem thm_5_1_3_sharp_proved (F : Type) [Field F] [Finite F] (hF : ringChar F ≠ 2)
    (h5 : 5 ≤ Nat.card F) :
    ∃ (Q₃ : QuadraticForm F (Fin 3 → F)) (Q₁₅ : QuadraticForm F (Fin 15 → F)),
      (QuadraticMap.polarBilin Q₃).Nondegenerate ∧
      (QuadraticMap.polarBilin Q₁₅).Nondegenerate ∧
      IsPhaseB (Wreath (commutator (isometryGroup Q₃)) (alternatingGroup (Fin 5))) ∧
      ∃ f : Wreath (commutator (isometryGroup Q₃)) (alternatingGroup (Fin 5)) →*
          isometryGroup Q₁₅,
        Function.Injective f ∧ f.range ≤ commutator (isometryGroup Q₁₅) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by omega)
  set S := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F with hSdef
  have hSperf : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := by
    have := SL2Simple.PSL_commutator_eq_top (exists_sq_ne_one F h5)
    rwa [commutator_def] at this
  have hSsolv : ¬ Group.IsSolvable S := by
    intro hs
    obtain ⟨x, hx⟩ := exists_ne (1 : S)
    exact hx (PermBoundAux.trivial_of_perfect_solvable hSperf x)
  have : Finite S := Quotient.finite _
  set Ω := commutator (isometryGroup (OrthoSharpAux.Q₃ F)) with hΩ
  have hrange : ∀ x : S, pslIso F x ∈ Ω := by
    intro x
    have h1 : (⊤ : Subgroup S).map (pslIso F) ≤ Ω := by
      rw [← hSperf, Subgroup.map_commutator, hΩ, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact h1 ⟨x, Subgroup.mem_top x, rfl⟩
  let jj : S →* Ω := (pslIso F).codRestrict Ω hrange
  have hjj : Function.Injective jj := fun x y e =>
    pslIso_injective F (congrArg Subtype.val e)
  let act : ∀ w : Wreath Ω (alternatingGroup (Fin 5)), (Fin 15 → F) → (Fin 15 → F) :=
    fun w v m =>
      let ij : Fin 5 × Fin 3 := idx.symm m
      ((w.left ij.1).1.1 : Equiv.Perm (Fin 3 → F))
        (fun j => v (idx ((w.right : Equiv.Perm (Fin 5))⁻¹ ij.1, j))) ij.2
  have hact : ∀ (w : Wreath Ω (alternatingGroup (Fin 5))) (v : Fin 15 → F) (i : Fin 5),
      (fun j => act w v (idx (i, j))) =
        ((w.left i).1.1 : Equiv.Perm (Fin 3 → F))
          (fun j => v (idx ((w.right : Equiv.Perm (Fin 5))⁻¹ i, j))) := by
    intro w v i
    funext j
    simp only [act, Equiv.symm_apply_apply]
  have hext : ∀ x y : Fin 15 → F, (∀ i : Fin 5, (fun j => x (idx (i, j))) =
      fun j => y (idx (i, j))) → x = y := by
    intro x y h
    funext m
    obtain ⟨⟨i, j⟩, rfl⟩ := idx.surjective m
    exact congrFun (h i) j
  have hone : ∀ v, act 1 v = v := by
    intro v
    refine hext _ _ fun i => ?_
    rw [hact]
    simp
  have hmul : ∀ a b v, act (a * b) v = act a (act b v) := by
    intro a b v
    refine hext _ _ fun i => ?_
    rw [hact, hact, hact]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
      Subgroup.coe_mul, Equiv.Perm.mul_apply, _root_.mul_inv_rev]
    rfl
  let perm : Wreath Ω (alternatingGroup (Fin 5)) →* Equiv.Perm (Fin 15 → F) :=
    { toFun := fun w =>
        { toFun := act w
          invFun := act w⁻¹
          left_inv := fun v => by rw [← hmul, inv_mul_cancel, hone]
          right_inv := fun v => by rw [← hmul, mul_inv_cancel, hone] }
      map_one' := Equiv.ext hone
      map_mul' := fun a b => Equiv.ext (hmul a b) }
  have hmem : ∀ w, perm w ∈ isometryGroup (OrthoSharpAux.Q₁₅ F) := by
    intro w
    refine ⟨fun x y => ?_, fun a x => ?_, fun v => ?_⟩
    · change act w (x + y) = act w x + act w y
      refine hext _ _ fun i => ?_
      have e : (fun j => (act w x + act w y) (idx (i, j))) =
          (fun j => act w x (idx (i, j))) +
            fun j => act w y (idx (i, j)) := rfl
      rw [e, hact, hact, hact]
      exact (w.left i).1.2.1 _ _
    · change act w (a • x) = a • act w x
      refine hext _ _ fun i => ?_
      have e : (fun j => (a • act w x) (idx (i, j))) =
          a • fun j => act w x (idx (i, j)) := rfl
      rw [e, hact, hact]
      exact (w.left i).1.2.2.1 _ _
    · change OrthoSharpAux.Q₁₅ F (act w v) = OrthoSharpAux.Q₁₅ F v
      rw [Q₁₅_apply, Q₁₅_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (Equiv.sum_comp ((w.right : Equiv.Perm (Fin 5))⁻¹)
          fun i => OrthoSharpAux.Q₃ F fun j => v (idx (i, j)))
      rw [hact]
      exact (w.left i).1.2.2.2 _
  let f : Wreath Ω (alternatingGroup (Fin 5)) →* isometryGroup (OrthoSharpAux.Q₁₅ F) :=
    perm.codRestrict _ hmem
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro w hw
    have hw' : ∀ v, act w v = v := fun v =>
      Equiv.ext_iff.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hw)) v
    have hblock : ∀ (i : Fin 5) (u : Fin 3 → F) (v : Fin 15 → F),
        (∀ i' j, v (idx (i', j)) = if i' = i then u j else 0) →
        ((w.left ((w.right : Equiv.Perm (Fin 5)) i)).1.1 : Equiv.Perm (Fin 3 → F)) u =
          fun j => v (idx ((w.right : Equiv.Perm (Fin 5)) i, j)) := by
      intro i u v hv
      have h := hact w v ((w.right : Equiv.Perm (Fin 5)) i)
      rw [hw'] at h
      have e : (fun j => v (idx ((w.right : Equiv.Perm (Fin 5))⁻¹
          ((w.right : Equiv.Perm (Fin 5)) i), j))) = u := funext fun j => by
        rw [hv]
        simp
      rw [e] at h
      exact h.symm
    let block : Fin 5 → (Fin 3 → F) → (Fin 15 → F) := fun i u m =>
      if (idx.symm m : Fin 5 × Fin 3).1 = i then
        u (idx.symm m : Fin 5 × Fin 3).2 else 0
    have hb : ∀ i u i' j, block i u (idx (i', j)) = if i' = i then u j else 0 := by
      intro i u i' j
      simp only [block, Equiv.symm_apply_apply]
    have hright : (w.right : Equiv.Perm (Fin 5)) = 1 := by
      refine Equiv.ext fun i => ?_
      by_contra hne
      change (w.right : Equiv.Perm (Fin 5)) i ≠ i at hne
      set u : Fin 3 → F := Pi.single 0 1 with hu
      have h := hblock i u (block i u) (hb i u)
      have h0 : (fun j => block i u (idx ((w.right : Equiv.Perm (Fin 5)) i, j)))
          = 0 := funext fun j => by simp [hb, hne]
      rw [h0] at h
      set g := (w.left ((w.right : Equiv.Perm (Fin 5)) i)).1.1 with hg
      have hg0 : g 0 = 0 := by
        have := (w.left ((w.right : Equiv.Perm (Fin 5)) i)).1.2.1 0 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      have h1 : u = 0 := g.injective (h.trans hg0.symm)
      have := congrFun h1 0
      simp [hu] at this
    have hleft : w.left = 1 := by
      funext i
      refine Subtype.ext (Subtype.ext (Equiv.ext fun u => ?_))
      have h := hblock i u (block i u) (hb i u)
      rw [hright] at h
      simpa [hb] using h
    exact SemidirectProduct.ext hleft (Subtype.ext hright)
  refine ⟨OrthoSharpAux.Q₃ F, OrthoSharpAux.Q₁₅ F, nondeg_Q₃ F h2, nondeg_Q₁₅ F h2, ?_, f, hf, ?_⟩
  · intro hA
    let ι : Wreath S (alternatingGroup (Fin 5)) →* Wreath Ω (alternatingGroup (Fin 5)) :=
      SemidirectProduct.map (MonoidHom.pi fun i => jj.comp (Pi.evalMonoidHom (fun _ => S) i))
        (MonoidHom.id _) fun a => by
        refine MonoidHom.ext fun g => ?_
        rfl
    have hι : Function.Injective ι := by
      intro x y e
      refine SemidirectProduct.ext (funext fun i => hjj ?_) ?_
      · exact congrFun (congrArg SemidirectProduct.left e) i
      · exact congrArg (fun z : Wreath Ω (alternatingGroup (Fin 5)) => z.right) e
    have hsub := text_phaseA_subgroup_proved _ hA ι.range
    let e := MonoidHom.ofInjective hι
    exact PhaseBAux.not_phaseA_wreath hSsolv
      (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hsub)
  · rintro _ ⟨w, rfl⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right w, map_mul]
    refine mul_mem ?_ ?_
    · have hcoord : ∀ (i : Fin 5) (ω : Ω),
          f (SemidirectProduct.inl (Pi.mulSingle i ω)) ∈
            commutator (isometryGroup (OrthoSharpAux.Q₁₅ F)) := by
        intro i
        let one : isometryGroup (OrthoSharpAux.Q₃ F) →*
            Wreath (isometryGroup (OrthoSharpAux.Q₃ F)) (alternatingGroup (Fin 5)) :=
          SemidirectProduct.inl.comp (MonoidHom.mulSingle (fun _ => _) i)
        have : ∃ φ : isometryGroup (OrthoSharpAux.Q₃ F) →*
            isometryGroup (OrthoSharpAux.Q₁₅ F),
            ∀ ω : Ω, φ ω.1 = f (SemidirectProduct.inl (Pi.mulSingle i ω)) := by
          let step : isometryGroup (OrthoSharpAux.Q₃ F) → (Fin 15 → F) → (Fin 15 → F) :=
            fun g v m =>
              let ij : Fin 5 × Fin 3 := idx.symm m
              if ij.1 = i then g.1 (fun j => v (idx (i, j))) ij.2 else v m
          have hstep : ∀ g v i', (fun j => step g v (idx (i', j))) =
              if i' = i then g.1 (fun j => v (idx (i, j)))
              else fun j => v (idx (i', j)) := by
            intro g v i'
            funext j
            simp only [step, Equiv.symm_apply_apply]
            split <;> rfl
          have sone : ∀ v, step 1 v = v := by
            intro v
            refine hext _ _ fun i' => ?_
            rw [hstep]
            split
            · next h => subst h; rfl
            · rfl
          have smul : ∀ g g' v, step (g * g') v = step g (step g' v) := by
            intro g g' v
            refine hext _ _ fun i' => ?_
            rw [hstep, hstep]
            split
            · next h =>
              rw [hstep, ite_eq_left rfl]
              rfl
            · next h => rw [hstep, ite_eq_right h]
          let sperm : isometryGroup (OrthoSharpAux.Q₃ F) →* Equiv.Perm (Fin 15 → F) :=
            { toFun := fun g =>
                { toFun := step g
                  invFun := step g⁻¹
                  left_inv := fun v => by rw [← smul, inv_mul_cancel, sone]
                  right_inv := fun v => by rw [← smul, mul_inv_cancel, sone] }
              map_one' := Equiv.ext sone
              map_mul' := fun a b => Equiv.ext (smul a b) }
          have heq : ∀ ω : Ω, sperm ω.1 = perm (SemidirectProduct.inl (Pi.mulSingle i ω)) := by
            intro ω
            refine Equiv.ext fun v => hext _ _ fun i' => ?_
            change (fun j => step ω.1 v (idx (i', j))) =
              fun j => act (SemidirectProduct.inl (Pi.mulSingle i ω)) v (idx (i', j))
            rw [hstep, hact]
            simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one,
              OneMemClass.coe_one, Equiv.Perm.one_apply]
            split
            · next h => subst h; rw [Pi.mulSingle_eq_same]
            · next h => rw [Pi.mulSingle_eq_of_ne h]; rfl
          have smem : ∀ g, sperm g ∈ isometryGroup (OrthoSharpAux.Q₁₅ F) := by
            intro g
            refine ⟨fun x y => ?_, fun a x => ?_, fun v => ?_⟩
            · change step g (x + y) = step g x + step g y
              refine hext _ _ fun i' => ?_
              have e : (fun j => (step g x + step g y) (idx (i', j))) =
                  (fun j => step g x (idx (i', j))) +
                    fun j => step g y (idx (i', j)) := rfl
              rw [e, hstep, hstep, hstep]
              split
              · exact g.2.1 _ _
              · rfl
            · change step g (a • x) = a • step g x
              refine hext _ _ fun i' => ?_
              have e : (fun j => (a • step g x) (idx (i', j))) =
                  a • fun j => step g x (idx (i', j)) := rfl
              rw [e, hstep, hstep]
              split
              · exact g.2.2.1 _ _
              · rfl
            · change OrthoSharpAux.Q₁₅ F (step g v) = OrthoSharpAux.Q₁₅ F v
              rw [Q₁₅_apply, Q₁₅_apply]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [hstep]
              split
              · next h => rw [h]; exact g.2.2.2 _
              · rfl
          exact ⟨sperm.codRestrict _ smem, fun ω => Subtype.ext (heq ω)⟩
        obtain ⟨φ, hφ⟩ := this
        intro ω
        rw [← hφ]
        have hle : (commutator (isometryGroup (OrthoSharpAux.Q₃ F))).map φ ≤
            commutator (isometryGroup (OrthoSharpAux.Q₁₅ F)) := by
          rw [commutator_def, commutator_def, Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        exact hle ⟨ω.1, ω.2, rfl⟩
      have hprod : ∀ g : Fin 5 → Ω, f (SemidirectProduct.inl g) ∈
          commutator (isometryGroup (OrthoSharpAux.Q₁₅ F)) := by
        intro g
        have : g ∈ (commutator (isometryGroup (OrthoSharpAux.Q₁₅ F))).comap
            (f.comp SemidirectProduct.inl) :=
          Subgroup.pi_mem_of_mulSingle_mem g fun i => hcoord i (g i)
        exact this
      exact hprod w.left
    · have hA5 : ⁅(⊤ : Subgroup (alternatingGroup (Fin 5))),
          (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆ = ⊤ := by
        have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
          alternatingGroup.isSimpleGroup (by simp)
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
          (⁅(⊤ : Subgroup (alternatingGroup (Fin 5))),
            (⊤ : Subgroup (alternatingGroup (Fin 5)))⁆) with h | h
        · refine absurd ?_ PhaseBAux.not_solvable_A5
          refine ⟨1, ?_⟩
          rw [derivedSeries_succ, derivedSeries_zero]
          exact h
        · exact h
      have hle : (⊤ : Subgroup (alternatingGroup (Fin 5))).map (f.comp SemidirectProduct.inr) ≤
          commutator (isometryGroup (OrthoSharpAux.Q₁₅ F)) := by
        rw [← hA5, Subgroup.map_commutator, commutator_def]
        exact Subgroup.commutator_mono le_top le_top
      exact hle ⟨w.right, Subgroup.mem_top _, rfl⟩

end CosetCSP
