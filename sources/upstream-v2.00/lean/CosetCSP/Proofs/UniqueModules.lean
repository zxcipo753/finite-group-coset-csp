/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PermBounds

/-!
# Two commuting perfect groups on a space of dimension `8` over the field with two elements

If two commuting perfect groups act faithfully and without fixed points on such a space, then both
are isomorphic to the alternating group of degree `5`, the space is irreducible, and the first
group is transitive on the non-zero vectors of a subspace of order `16`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace UniqueAux

open PermBoundAux

/-- A perfect group has no non-trivial representation by matrices of size at most `1`, or of size
`2` over a field with two elements. -/
theorem perfect_matrix_trivial {Q D : Type} [Group Q] [Finite Q] [Field D] [Finite D]
    (hQ : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊤) {n : ℕ}
    (h : n ≤ 1 ∨ (n = 2 ∧ Nat.card D = 2)) (f : Q →* Matrix (Fin n) (Fin n) D) (x : Q) :
    f x = 1 := by
  suffices hu : f.toHomUnits x = 1 by
    have := congrArg Units.val hu
    simpa using this
  rcases h with h | ⟨rfl, h2⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr h
    refine hom_trivial_of_commute hQ _ (fun a b => Units.ext (Matrix.ext fun i j => ?_)) x
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Subsingleton.elim l i, Subsingleton.elim j i, mul_comm]
  · have hc : Nat.card (Matrix (Fin 2) (Fin 2) D)ˣ ≤ 32 := by
      refine (Nat.card_le_card_of_injective Units.val Units.val_injective).trans ?_
      change Nat.card (Fin 2 → Fin 2 → D) ≤ 32
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, h2]
      norm_num
    have h3 := trivial_of_card_le (perfect_range hQ f.toHomUnits)
      ((Subgroup.card_le_card_group _).trans hc) ⟨_, x, rfl⟩
    exact congrArg Subtype.val h3

/-- A non-trivial perfect group acting faithfully on a plane over a field with four elements. -/
theorem sl_two_four {D T Q : Type} [Field D] [Finite D] (hD : Nat.card D = 4) [AddCommGroup T]
    [Module D T] (h2 : Module.finrank D T = 2) [Group Q] [Finite Q]
    (hQ : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊤) (hQ1 : ∃ x : Q, x ≠ 1)
    (σ : Representation D Q T) (hσ : Function.Injective σ) :
    Nonempty (Q ≃* alternatingGroup (Fin 5)) ∧
      (∀ v w : T, v ≠ 0 → w ≠ 0 → ∃ g, σ g v = w) ∧ Nat.card (Sylow 2 Q) ≤ 5 ∧
      (∀ g : Q, g ^ 2 ≠ 1 → ∀ v, σ g v = v → v = 0) := by
  have : Module.Finite D T := Module.finite_of_finrank_eq_succ h2
  have : Finite T := Module.finite_of_finite D
  have hT : Nat.card T = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := D), hD, h2]
    norm_num
  have h20 : (2 : D) = 0 := by
    have := Fintype.ofFinite D
    have h4 : (4 : D) = 0 := by
      have h := Nat.cast_card_eq_zero D
      rw [← Nat.card_eq_fintype_card, hD] at h
      exact_mod_cast h
    have : (2 : D) * 2 = 0 := by
      rw [← h4]
      norm_num
    exact mul_self_eq_zero.mp this
  have basis : ∀ v : T, v ≠ 0 → ∃ B : Module.Basis (Fin 2) D T, B 0 = v := by
    intro v hv
    obtain ⟨u, hu⟩ : ∃ u : T, u ∉ Submodule.span D {v} := by
      by_contra h
      push Not at h
      have h1 : Submodule.span D {v} = ⊤ := eq_top_iff.mpr fun u _ => h u
      have h3 := finrank_span_singleton (K := D) hv
      rw [h1, finrank_top, h2] at h3
      omega
    have hli : LinearIndependent D ![u, v] := linearIndependent_fin2.mpr
      ⟨hv, fun a e => hu (Submodule.mem_span_singleton.mpr ⟨a, e⟩)⟩
    have hli' : LinearIndependent D ![v, u] := LinearIndependent.pair_symm_iff.mp hli
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli' (by rw [h2]; rfl), ?_⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have back : ∀ (g : Q) (x : T), σ g⁻¹ (σ g x) = x := fun g x => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have inj : ∀ g : Q, Function.Injective (σ g) := fun g =>
    Function.LeftInverse.injective (back g)
  have hdet : ∀ g : Q, LinearMap.det (σ g) = 1 := fun g => by
    have h := congrArg Units.val (hom_comm_trivial hQ (LinearMap.det.comp σ).toHomUnits g)
    simpa using h
  -- an element fixing a non-zero vector is a transvection
  have fix : ∀ (g : Q) (B : Module.Basis (Fin 2) D T), σ g (B 0) = B 0 →
      ∃ a : D, σ g (B 1) = a • B 0 + B 1 := by
    intro g B h0
    let M := LinearMap.toMatrix B B (σ g)
    have hM0 : M 0 0 = 1 := by simp [M, LinearMap.toMatrix_apply, h0]
    have hM1 : M 1 0 = 0 := by simp [M, LinearMap.toMatrix_apply, h0]
    have h11 : M 1 1 = 1 := by
      have h := hdet g
      rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two] at h
      change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at h
      rwa [hM0, hM1, one_mul, mul_zero, sub_zero] at h
    refine ⟨M 0 1, ?_⟩
    have h := B.sum_repr (σ g (B 1))
    rw [Fin.sum_univ_two] at h
    have e0 : B.repr (σ g (B 1)) 0 = M 0 1 := (LinearMap.toMatrix_apply B B (σ g) 0 1).symm
    have e1 : B.repr (σ g (B 1)) 1 = 1 :=
      (LinearMap.toMatrix_apply B B (σ g) 1 1).symm.trans h11
    rw [e0, e1, one_smul] at h
    exact h.symm
  have order_two : ∀ (g : Q) (v : T), v ≠ 0 → σ g v = v → g ^ 2 = 1 := by
    intro g v hv hg
    obtain ⟨B, hB⟩ := basis v hv
    have h0 : σ g (B 0) = B 0 := by rw [hB, hg]
    obtain ⟨a, ha⟩ := fix g B h0
    refine hσ ?_
    rw [map_one, pow_two, map_mul]
    refine B.ext fun i => ?_
    rw [Module.End.mul_apply, Module.End.one_apply]
    fin_cases i
    · change σ g (σ g (B 0)) = B 0
      rw [h0, h0]
    · change σ g (σ g (B 1)) = B 1
      have haa : a • B 0 + a • B 0 = 0 := by
        rw [← two_smul D, h20, zero_smul]
      rw [ha, map_add, map_smul, h0, ha, ← add_assoc, haa, zero_add]
  -- at most four elements send a given non-zero vector to a given vector
  have fibre : ∀ v : T, v ≠ 0 → ∀ x : T, Nat.card {g : Q // σ g v = x} ≤ 4 := by
    intro v hv x
    rcases isEmpty_or_nonempty {g : Q // σ g v = x} with h | ⟨⟨g0, hg0⟩⟩
    · simp
    obtain ⟨B, hB⟩ := basis v hv
    have hfix : ∀ g : {g : Q // σ g v = x}, σ (g0⁻¹ * g.1) (B 0) = B 0 := fun g => by
      rw [hB, map_mul, Module.End.mul_apply, g.2, ← hg0, back]
    choose a ha using fun g => fix (g0⁻¹ * g.1) B (hfix g)
    rw [← hD]
    refine Nat.card_le_card_of_injective a fun g g' e => ?_
    have h1 : σ (g0⁻¹ * g.1) = σ (g0⁻¹ * g'.1) := by
      refine B.ext fun i => ?_
      fin_cases i
      · change σ (g0⁻¹ * g.1) (B 0) = σ (g0⁻¹ * g'.1) (B 0)
        rw [hfix g, hfix g']
      · change σ (g0⁻¹ * g.1) (B 1) = σ (g0⁻¹ * g'.1) (B 1)
        rw [ha g, ha g', e]
    exact Subtype.ext (mul_left_cancel (hσ h1))
  -- the action on the five lines
  have lines : Nat.card (Projectivization D T) = 5 := by
    rw [Projectivization.card_of_finrank_two D T h2, hD]
  let pm : Q → Projectivization D T → Projectivization D T := fun g =>
    Projectivization.map (σ g) (inj g)
  have ne : ∀ (g : Q) (v : T), v ≠ 0 → σ g v ≠ 0 := fun g v hv h =>
    hv (inj g (h.trans (map_zero _).symm))
  have pm_mk : ∀ (g : Q) (v : T) (hv : v ≠ 0),
      pm g (Projectivization.mk D v hv) = Projectivization.mk D (σ g v) (ne g v hv) :=
    fun _ _ _ => rfl
  have pm_one : ∀ y, pm 1 y = y := fun y => by
    induction y using Projectivization.ind with
    | _ v hv =>
      rw [pm_mk]
      refine (Projectivization.mk_eq_mk_iff' D _ _ _ _).mpr ⟨1, ?_⟩
      rw [one_smul, map_one, Module.End.one_apply]
  have pm_mul : ∀ a b y, pm (a * b) y = pm a (pm b y) := fun a b y => by
    induction y using Projectivization.ind with
    | _ v hv =>
      rw [pm_mk, pm_mk, pm_mk]
      refine (Projectivization.mk_eq_mk_iff' D _ _ _ _).mpr ⟨1, ?_⟩
      rw [one_smul, map_mul, Module.End.mul_apply]
  let f : Q →* Equiv.Perm (Projectivization D T) :=
    { toFun := fun g =>
        { toFun := pm g
          invFun := pm g⁻¹
          left_inv := fun y => by rw [← pm_mul, inv_mul_cancel, pm_one]
          right_inv := fun y => by rw [← pm_mul, mul_inv_cancel, pm_one] }
      map_one' := Equiv.ext pm_one
      map_mul' := fun a b => Equiv.ext (pm_mul a b) }
  have f_inj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).mpr fun g hg => ?_
    have line : ∀ v : T, v ≠ 0 → ∃ c : D, c • v = σ g v := fun v hv => by
      have h : pm g (Projectivization.mk D v hv) = Projectivization.mk D v hv :=
        DFunLike.congr_fun hg (Projectivization.mk D v hv)
      rw [pm_mk] at h
      exact (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h
    have : Nontrivial T := Module.nontrivial_of_finrank_pos (R := D) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : T)
    obtain ⟨B, -⟩ := basis v hv
    have h01 : B 0 + B 1 ≠ 0 := fun e => by
      have h := congrArg (fun y => B.repr y 0) e
      simp at h
    obtain ⟨c0, hc0⟩ := line _ (B.ne_zero 0)
    obtain ⟨c1, hc1⟩ := line _ (B.ne_zero 1)
    obtain ⟨c, hc⟩ := line _ h01
    rw [map_add, ← hc0, ← hc1, smul_add] at hc
    have e0 : c = c0 := by
      have h := congrArg (fun y => B.repr y 0) hc
      simpa using h
    have e1 : c = c1 := by
      have h := congrArg (fun y => B.repr y 1) hc
      simpa using h
    have hg' : σ g = c • (1 : Module.End D T) := by
      refine B.ext fun i => ?_
      fin_cases i
      · change σ g (B 0) = c • B 0
        rw [e0, hc0]
      · change σ g (B 1) = c • B 1
        rw [e1, hc1]
    have hc2 : c * c = 1 := by
      have h := hdet g
      rwa [hg', LinearMap.det_smul, map_one, mul_one, h2, pow_two] at h
    have hcc : c = 1 := by
      have h : (c - 1) * (c - 1) = 0 := by linear_combination hc2 + (1 - c) * h20
      exact sub_eq_zero.mp (mul_self_eq_zero.mp h)
    refine hσ ?_
    rw [hg', hcc, one_smul, map_one]
  let e : Projectivization D T ≃ Fin 5 := by
    have : Finite (Projectivization D T) := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.equivFinOfCardEq lines
  let f5 : Q →* Equiv.Perm (Fin 5) := e.permCongrHom.toMonoidHom.comp f
  have f5_inj : Function.Injective f5 := e.permCongrHom.injective.comp f_inj
  have hsign : ∀ g, f5 g ∈ alternatingGroup (Fin 5) := fun g =>
    Equiv.Perm.mem_alternatingGroup.mpr (hom_comm_trivial hQ (Equiv.Perm.sign.comp f5) g)
  let F : Q →* alternatingGroup (Fin 5) := f5.codRestrict _ hsign
  have F_inj : Function.Injective F := fun a b h => f5_inj (congrArg Subtype.val h)
  have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  have h32 : 32 < Nat.card Q := by
    by_contra h
    obtain ⟨x, hx⟩ := hQ1
    exact hx (trivial_of_card_le hQ (by omega) x)
  have h60 : Nat.card Q = 60 := by
    obtain ⟨m, hm⟩ : Nat.card Q ∣ 60 := hA ▸ Subgroup.card_dvd_of_injective F F_inj
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m <;> omega
    · have := Nat.mul_le_mul_left (Nat.card Q) h
      omega
  refine ⟨⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr
    ⟨F_inj, by rw [h60, hA]⟩)⟩, ?_, ?_, ?_⟩
  · intro v w hv hw
    classical
    have := Fintype.ofFinite Q
    have := Fintype.ofFinite T
    let O : Finset T := Finset.univ.image fun g => σ g v
    have h1 : (Finset.univ : Finset Q).card ≤ 4 * O.card := by
      refine Finset.card_le_mul_card_image _ 4 fun x _ => ?_
      have h := fibre v hv x
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have h3 : O = Finset.univ.erase 0 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_erase.mpr ⟨ne g v hv, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hT]
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h60] at h1
        omega
    have : w ∈ O := h3 ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp this
    exact ⟨g, hg⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let St : T → Subgroup Q := fun v =>
      { carrier := {g | σ g v = v}
        one_mem' := by
          change σ 1 v = v
          rw [map_one, Module.End.one_apply]
        mul_mem' := fun {a b} ha hb => by
          change σ (a * b) v = v
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          change σ a⁻¹ v = v
          conv_lhs => rw [← show σ a v = v from ha]
          exact back a v }
    have hfix : ∀ P : Sylow 2 Q, ∃ v : T, v ≠ 0 ∧ (P : Subgroup Q) ≤ St v := by
      intro P
      let act : MulAction (P : Subgroup Q) {v : T // v ≠ 0} :=
        { smul := fun g v => ⟨σ g.1 v.1, ne g.1 v.1 v.2⟩
          one_smul := fun v => Subtype.ext (by
            change σ 1 v.1 = v.1
            rw [map_one, Module.End.one_apply])
          mul_smul := fun a b v => Subtype.ext (by
            change σ (a.1 * b.1) v.1 = σ a.1 (σ b.1 v.1)
            rw [map_mul, Module.End.mul_apply]) }
      have hodd : ¬ 2 ∣ Nat.card {v : T // v ≠ 0} := by
        classical
        have := Fintype.ofFinite T
        have h : Nat.card {v : T // v ≠ 0} = 15 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
            ← Nat.card_eq_fintype_card, hT]
        omega
      obtain ⟨v, hv⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card
        {v : T // v ≠ 0} hodd
      exact ⟨v.1, v.2, fun g hg => congrArg Subtype.val (hv ⟨g, hg⟩)⟩
    choose v hv0 hv using hfix
    have eqSt : ∀ P : Sylow 2 Q, St (v P) = P := fun P =>
      P.is_maximal' (fun g => ⟨1, Subtype.ext (by
        change g.1 ^ 2 ^ 1 = 1
        rw [pow_one]
        exact order_two g.1 (v P) (hv0 P) g.2)⟩) (hv P)
    rw [← lines]
    have : Finite (Projectivization D T) := Nat.finite_of_card_ne_zero (by omega)
    refine Nat.card_le_card_of_injective (fun P => Projectivization.mk D (v P) (hv0 P))
      fun P P' h => Sylow.ext ?_
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h
    have hc0 : c ≠ 0 := fun e0 => hv0 P (by rw [← hc, e0, zero_smul])
    have hSt : St (v P) = St (v P') := by
      ext g
      change σ g (v P) = v P ↔ σ g (v P') = v P'
      rw [← hc, map_smul]
      exact (smul_right_injective T hc0).eq_iff
    rw [← eqSt P, ← eqSt P', hSt]
  · intro g hg v hv
    by_contra h
    exact hg (order_two g v h hv)

/-- If two non-trivial perfect groups act, one on a space `T` over a finite field of
characteristic `2` and the other by matrices of size `m`, and `|T| ^ m ≤ 256`, then the field has
four elements and both sizes are `2`. -/
theorem field_dims {X Y D T : Type} [Group X] [Finite X] [Group Y] [Finite Y] [Field D] [Finite D]
    [AddCommGroup T] [Module D T] [Finite T]
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤)
    (hY : ⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆ = ⊤) (σ : Representation D X T)
    (hXne : ¬ ∀ x, σ x = 1) {m : ℕ} (B : Y →* Matrix (Fin m) (Fin m) D) (hYne : ¬ ∀ y, B y = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hDr : Nat.card D = 2 ^ r) (hcard : Nat.card T ^ m ≤ 256) :
    Nat.card D = 4 ∧ Module.finrank D T = 2 ∧ m = 2 := by
  have : Module.Finite D T := Module.Finite.of_finite
  have hTt : Nat.card T = Nat.card D ^ Module.finrank D T :=
    Module.natCard_eq_pow_finrank (K := D) (V := T)
  obtain ⟨t, ht⟩ : ∃ t, t = Module.finrank D T := ⟨_, rfl⟩
  rw [← ht] at hTt ⊢
  have bigX : 2 ≤ t ∧ (t = 2 → Nat.card D ≠ 2) := by
    by_contra h
    have h' : t ≤ 1 ∨ (t = 2 ∧ Nat.card D = 2) := by
      by_cases ht2 : 2 ≤ t
      · by_cases h2 : t = 2 ∧ Nat.card D = 2
        · exact Or.inr h2
        · exact absurd ⟨ht2, fun e1 e2 => h2 ⟨e1, e2⟩⟩ h
      · exact Or.inl (by omega)
    let bs : Module.Basis (Fin t) D T := Module.finBasisOfFinrankEq D T ht.symm
    let mat : X →* Matrix (Fin t) (Fin t) D :=
      (LinearMap.toMatrixAlgEquiv bs).toAlgHom.toRingHom.toMonoidHom.comp σ
    refine hXne fun x => ?_
    have h1 : LinearMap.toMatrixAlgEquiv bs (σ x) = 1 := perfect_matrix_trivial hX h' mat x
    exact (LinearMap.toMatrixAlgEquiv bs).injective (h1.trans (map_one _).symm)
  have bigY : 2 ≤ m ∧ (m = 2 → Nat.card D ≠ 2) := by
    by_contra h
    have h' : m ≤ 1 ∨ (m = 2 ∧ Nat.card D = 2) := by
      by_cases hm2 : 2 ≤ m
      · by_cases h2 : m = 2 ∧ Nat.card D = 2
        · exact Or.inr h2
        · exact absurd ⟨hm2, fun e1 e2 => h2 ⟨e1, e2⟩⟩ h
      · exact Or.inl (by omega)
    exact hYne fun y => perfect_matrix_trivial hY h' B y
  have hle : r * t * m ≤ 8 := by
    rw [hTt, hDr, ← pow_mul, ← pow_mul, ← mul_assoc] at hcard
    exact (Nat.pow_le_pow_iff_right (a := 2) (by omega)).mp (hcard.trans (by norm_num))
  have hr2 : 2 ≤ r := by
    by_contra h
    have hD2 : Nat.card D = 2 := by rw [hDr, show r = 1 by omega, pow_one]
    have ht3 : 3 ≤ t := by
      have : t ≠ 2 := fun e1 => bigX.2 e1 hD2
      have := bigX.1
      omega
    have hm3 : 3 ≤ m := by
      have : m ≠ 2 := fun e1 => bigY.2 e1 hD2
      have := bigY.1
      omega
    have : 1 * 3 * 3 ≤ r * t * m := Nat.mul_le_mul (Nat.mul_le_mul hr1 ht3) hm3
    omega
  have hr' : r = 2 := by
    by_contra h
    have : 3 * 2 * 2 ≤ r * t * m :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) bigX.1) bigY.1
    omega
  have ht' : t = 2 := by
    by_contra h
    have := bigX.1
    have : 2 * 3 * 2 ≤ r * t * m := Nat.mul_le_mul (Nat.mul_le_mul hr2 (by omega)) bigY.1
    omega
  have hm' : m = 2 := by
    by_contra h
    have := bigY.1
    have : 2 * 2 * 3 ≤ r * t * m := Nat.mul_le_mul (Nat.mul_le_mul hr2 bigX.1) (by omega)
    omega
  exact ⟨by rw [hDr, hr']; norm_num, ht', hm'⟩

/-- Both groups of `field_dims` are `A₅` when they act faithfully. -/
theorem field_groups {X Y D T : Type} [Group X] [Finite X] [Group Y] [Finite Y] [Field D]
    [Finite D] [AddCommGroup T] [Module D T]
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤)
    (hY : ⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆ = ⊤) (hD : Nat.card D = 4)
    (ht : Module.finrank D T = 2) (σ : Representation D X T) (hσ : Function.Injective σ)
    (hX1 : ∃ x : X, x ≠ 1) {m : ℕ} (hm : m = 2) (B : Y →* Matrix (Fin m) (Fin m) D)
    (hB : Function.Injective B) (hY1 : ∃ y : Y, y ≠ 1) :
    (Nonempty (X ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 X) ≤ 5) ∧
      (∀ v w : T, v ≠ 0 → w ≠ 0 → ∃ x, σ x v = w) ∧
      (Nonempty (Y ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 Y) ≤ 5) ∧
      ∀ y : Y, y ^ 2 ≠ 1 → ∀ u : Fin m → T, (∀ i, ∑ j, B y i j • u j = u i) → u = 0 := by
  obtain ⟨hXA, hXtr, hXs, -⟩ := sl_two_four hD ht hX hX1 σ hσ
  let τ : Representation D Y (Fin m → D) :=
    (Matrix.toLinAlgEquiv' (R := D) (n := Fin m)).toAlgHom.toRingHom.toMonoidHom.comp B
  have τ_apply : ∀ y v, τ y v = (B y).mulVec v := fun _ _ => rfl
  have τ_inj : Function.Injective τ := fun a b h =>
    hB ((Matrix.toLinAlgEquiv' (R := D) (n := Fin m)).injective h)
  have hmD : Module.finrank D (Fin m → D) = 2 := by rw [Module.finrank_fin_fun, hm]
  obtain ⟨hYA, -, hYs, hYfix⟩ := sl_two_four hD hmD hY hY1 τ τ_inj
  refine ⟨⟨hXA, hXs⟩, hXtr, ⟨hYA, hYs⟩, fun y hy u hu => funext fun i => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff D (u i)).mp fun φ => ?_
  have h1 : τ y (fun j => φ (u j)) = fun j => φ (u j) := by
    funext l
    rw [τ_apply]
    change ∑ j, B y l j * φ (u j) = φ (u l)
    conv_rhs => rw [← hu l, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  exact congrFun (hYfix y hy _ h1) i

/-- The analysis of a minimal subspace invariant under both groups: it is everything, and both
groups are `A₅`. -/
theorem module_pair {X Y W : Type} [Group X] [Finite X] [Group Y] [Finite Y] [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] (h256 : Nat.card W = 256)
    (σ : Representation (ZMod 2) X W) (τ : Representation (ZMod 2) Y W)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hX : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤)
    (hY : ⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆ = ⊤)
    (hc : ∀ x y w, σ x (τ y w) = τ y (σ x w))
    (hfx : ∀ w, (∀ x, σ x w = w) → w = 0) (hfy : ∀ w, (∀ y, τ y w = w) → w = 0)
    (S : Submodule (ZMod 2) W) (hS0 : S ≠ ⊥) (hSX : ∀ x, ∀ w ∈ S, σ x w ∈ S)
    (hSY : ∀ y, ∀ w ∈ S, τ y w ∈ S)
    (hSmin : ∀ S' ≤ S, S' ≠ ⊥ → (∀ x, ∀ w ∈ S', σ x w ∈ S') →
      (∀ y, ∀ w ∈ S', τ y w ∈ S') → S' = S) :
    S = ⊤ ∧ (Nonempty (X ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 X) ≤ 5) ∧
      (Nonempty (Y ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 Y) ≤ 5) ∧
      (∃ U : Submodule (ZMod 2) W, Nat.card U = 16 ∧ (∀ x, ∀ u ∈ U, σ x u ∈ U) ∧
        ∀ v ∈ U, ∀ w ∈ U, v ≠ 0 → w ≠ 0 → ∃ x, σ x v = w) ∧
      ∀ y : Y, y ^ 2 ≠ 1 → ∀ w, τ y w = w → w = 0 := by
  obtain ⟨T, ⟨hT0, hTS, hTX⟩, hTmin⟩ := (wellFounded_lt (α := Submodule (ZMod 2) W)).has_min
    {T | T ≠ ⊥ ∧ T ≤ S ∧ ∀ x, ∀ w ∈ T, σ x w ∈ T} ⟨S, hS0, le_rfl, hSX⟩
  have : Nontrivial T := Submodule.nontrivial_iff_ne_bot.mpr hT0
  let σT : Representation (ZMod 2) X T :=
    { toFun := fun x => (σ x).restrict (hTX x)
      map_one' := LinearMap.ext fun t => Subtype.ext (by
        change σ 1 (t : W) = t
        rw [map_one, Module.End.one_apply])
      map_mul' := fun a b => LinearMap.ext fun t => Subtype.ext (by
        change σ (a * b) (t : W) = σ a (σ b t)
        rw [map_mul, Module.End.mul_apply]) }
  -- the endomorphisms of `T` commuting with `X` form a finite field
  let D : Subalgebra (ZMod 2) (Module.End (ZMod 2) T) :=
    Subalgebra.centralizer (ZMod 2) (Set.range σT)
  have hDc : ∀ (f : D) (x : X) (t : T), (f : Module.End (ZMod 2) T) (σT x t) =
      σT x ((f : Module.End (ZMod 2) T) t) := fun f x t =>
    (LinearMap.congr_fun (Subalgebra.mem_centralizer_iff (ZMod 2) |>.mp f.2 (σT x) ⟨x, rfl⟩)
      t).symm
  have Dinj : ∀ f : D, f ≠ 0 → Function.Injective (f : Module.End (ZMod 2) T) := by
    intro f hf
    rw [← LinearMap.ker_eq_bot]
    by_contra hk
    let N : Submodule (ZMod 2) W := (LinearMap.ker (f : Module.End (ZMod 2) T)).map T.subtype
    have hN : N = T := by
      refine eq_of_le_of_not_lt (Submodule.map_subtype_le _ _) fun hlt => ?_
      refine hTmin N ⟨fun e => hk ?_, (Submodule.map_subtype_le _ _).trans hTS, ?_⟩ hlt
      · exact Submodule.map_injective_of_injective T.injective_subtype
          (e.trans (Submodule.map_bot _).symm)
      · rintro x _ ⟨t, ht, rfl⟩
        refine ⟨σT x t, ?_, rfl⟩
        change (f : Module.End (ZMod 2) T) (σT x t) = 0
        rw [hDc, show (f : Module.End (ZMod 2) T) t = 0 from ht, map_zero]
    refine hf (Subtype.ext (LinearMap.ext fun t => ?_))
    have : (t : W) ∈ N := hN.symm ▸ t.2
    obtain ⟨s, hs, e⟩ := this
    have e' : s = t := Subtype.ext e
    rw [e'] at hs
    exact hs
  have : NoZeroDivisors D := ⟨fun {a b} h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr (Subtype.ext (LinearMap.ext fun t => Dinj a ha ?_))
    have h1 := LinearMap.congr_fun (congrArg Subtype.val h) t
    change (a : Module.End (ZMod 2) T) ((b : Module.End (ZMod 2) T) t) =
      (a : Module.End (ZMod 2) T) 0
    rw [map_zero]
    exact h1⟩
  have : Nontrivial D := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : IsDomain D := NoZeroDivisors.to_isDomain D
  have : Finite (Module.End (ZMod 2) T) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite D := Subtype.finite
  classical
  let : Field D := (Finite.isDomain_to_isField D).toField
  let : Module D T := Module.compHom T (D.val.toRingHom : D →+* Module.End (ZMod 2) T)
  have : Module.Finite D T := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) D := Module.Finite.of_finite
  let σD : Representation D X T :=
    { toFun := fun x =>
        { toFun := σT x
          map_add' := map_add _
          map_smul' := fun f t => (hDc f x t).symm }
      map_one' := LinearMap.ext fun t => by
        change σT 1 t = t
        rw [map_one, Module.End.one_apply]
      map_mul' := fun a b => LinearMap.ext fun t => by
        change σT (a * b) t = σT a (σT b t)
        rw [map_mul, Module.End.mul_apply] }
  have hXne : ¬ ∀ x, σT x = 1 := fun h => by
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    refine ht (Subtype.ext (hfx t fun x => ?_))
    exact congrArg Subtype.val (LinearMap.congr_fun (h x) t)
  -- `S` is a direct sum of copies of `T`
  let P : ℕ → Prop := fun m => ∃ f : (Fin m → T) →ₗ[ZMod 2] W, Function.Injective f ∧
    (∀ v, f v ∈ S) ∧ ∀ x v, f (fun i => σT x (v i)) = σ x (f v)
  have hP0 : P 0 := ⟨0, fun a b _ => Subsingleton.elim a b, fun _ => S.zero_mem,
    fun x _ => (map_zero (σ x)).symm⟩
  have hPb : ∀ m, P m → m ≤ 8 := by
    rintro m ⟨f, hf, -⟩
    have h1 := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fun, Nat.card_fin, h256] at h1
    have h2 : 2 ≤ Nat.card T := Finite.one_lt_card
    by_contra h
    have : 2 ^ 9 ≤ Nat.card T ^ m :=
      le_trans (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_left h2 m)
    omega
  let m := Nat.findGreatest P 8
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le 8) hP0
  have hm1 : ¬ P (m + 1) := fun h => by
    have := Nat.le_findGreatest (hPb _ h) h
    omega
  obtain ⟨f, hf, hfS, hfx'⟩ := hm
  have htrans : ∀ y (t : T), τ y t ∈ LinearMap.range f := by
    by_contra h
    push Not at h
    obtain ⟨y, t0, ht0⟩ := h
    let g : (Fin (m + 1) → T) →ₗ[ZMod 2] W :=
      f.comp (LinearMap.funLeft (ZMod 2) T Fin.castSucc) +
        ((τ y).comp T.subtype).comp (LinearMap.proj (Fin.last m))
    have g_apply : ∀ v, g v = f (fun i => v i.castSucc) + τ y (v (Fin.last m)) := fun _ => rfl
    refine hm1 ⟨g, ?_, fun v => ?_, fun x v => ?_⟩
    · refine (injective_iff_map_eq_zero g).mpr fun v hv => ?_
      rw [g_apply] at hv
      let U : Submodule (ZMod 2) T := (LinearMap.range f).comap ((τ y).comp T.subtype)
      have hU : U.map T.subtype = ⊥ := by
        by_contra hne
        have hle : U.map T.subtype ≤ T := Submodule.map_subtype_le _ _
        have heq : U.map T.subtype = T := by
          refine eq_of_le_of_not_lt hle fun hlt => hTmin _ ⟨hne, hle.trans hTS, ?_⟩ hlt
          rintro x _ ⟨u, ⟨a, ha⟩, rfl⟩
          refine ⟨σT x u, ⟨fun i => σT x (a i), ?_⟩, rfl⟩
          change f (fun i => σT x (a i)) = τ y (σ x (u : W))
          rw [hfx', ha]
          exact hc x y u
        have : (t0 : W) ∈ U.map T.subtype := heq.symm ▸ t0.2
        obtain ⟨u, hu, e⟩ := this
        have e' : u = t0 := Subtype.ext e
        rw [e'] at hu
        exact ht0 hu
      have hlast : v (Fin.last m) = 0 := by
        have h1 : v (Fin.last m) ∈ U := by
          refine ⟨-(fun i => v i.castSucc), ?_⟩
          rw [map_neg]
          exact neg_eq_of_add_eq_zero_right hv
        have h2 : (v (Fin.last m) : W) ∈ U.map T.subtype := ⟨_, h1, rfl⟩
        rw [hU, Submodule.mem_bot] at h2
        exact Subtype.ext h2
      rw [hlast, ZeroMemClass.coe_zero, map_zero, add_zero] at hv
      have hinit : (fun i : Fin m => v i.castSucc) = 0 := hf (hv.trans (map_zero f).symm)
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun hinit i
    · rw [g_apply]
      exact S.add_mem (hfS _) (hSY y _ (hTS (v (Fin.last m)).2))
    · rw [g_apply, g_apply, hfx', map_add]
      congr 1
      exact (hc x y (v (Fin.last m) : W)).symm
  have hsurj : ∀ w ∈ S, w ∈ LinearMap.range f := by
    intro w hw
    let N : Submodule (ZMod 2) W := ⨆ y, T.map (τ y)
    have mem : ∀ y (t : W), t ∈ T → τ y t ∈ N := fun y t ht =>
      le_iSup (fun y => T.map (τ y)) y ⟨t, ht, rfl⟩
    have hNS : N = S := by
      refine hSmin N (iSup_le fun y => ?_) (fun h => hT0 (le_bot_iff.mp ?_)) (fun x => ?_)
        fun y => ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact hSY y t (hTS ht)
      · intro t ht
        have := mem 1 t ht
        rwa [map_one, Module.End.one_apply, h] at this
      · have : N ≤ N.comap (σ x) := iSup_le fun y => by
          rintro _ ⟨t, ht, rfl⟩
          change σ x (τ y t) ∈ N
          rw [hc]
          exact mem y _ (hTX x t ht)
        exact fun w hw => this hw
      · have : N ≤ N.comap (τ y) := iSup_le fun y' => by
          rintro _ ⟨t, ht, rfl⟩
          change τ y (τ y' t) ∈ N
          rw [← Module.End.mul_apply, ← map_mul]
          exact mem _ t ht
        exact fun w hw => this hw
    have : N ≤ LinearMap.range f := iSup_le fun y => by
      rintro _ ⟨t, ht, rfl⟩
      exact htrans y ⟨t, ht⟩
    exact this (hNS.symm ▸ hw)
  let e : (Fin m → T) ≃ₗ[ZMod 2] S := LinearEquiv.ofBijective (f.codRestrict S hfS)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun s => by
      obtain ⟨a, ha⟩ := hsurj s s.2
      exact ⟨a, Subtype.ext ha⟩⟩
  have e_val : ∀ v, (e v : W) = f v := fun _ => rfl
  -- the action of `Y` by matrices over `D`
  let τS : Y →* Module.End (ZMod 2) S :=
    { toFun := fun y => (τ y).restrict (hSY y)
      map_one' := LinearMap.ext fun s => Subtype.ext (by
        change τ 1 (s : W) = s
        rw [map_one, Module.End.one_apply])
      map_mul' := fun a b => LinearMap.ext fun s => Subtype.ext (by
        change τ (a * b) (s : W) = τ a (τ b s)
        rw [map_mul, Module.End.mul_apply]) }
  let cj : Y →* Module.End (ZMod 2) (Fin m → T) :=
    { toFun := fun y => e.symm.toLinearMap ∘ₗ τS y ∘ₗ e.toLinearMap
      map_one' := LinearMap.ext fun v => by
        change e.symm (τS 1 (e v)) = v
        rw [map_one, Module.End.one_apply, e.symm_apply_apply]
      map_mul' := fun a b => LinearMap.ext fun v => by
        change e.symm (τS (a * b) (e v)) = e.symm (τS a (e (e.symm (τS b (e v)))))
        rw [e.apply_symm_apply, map_mul, Module.End.mul_apply] }
  have cj_apply : ∀ y v, e (cj y v) = τS y (e v) := fun y v => e.apply_symm_apply _
  have cj_comm : ∀ y x v, cj y (fun i => σT x (v i)) = fun i => σT x (cj y v i) := by
    intro y x v
    refine e.injective (Subtype.ext ?_)
    rw [cj_apply, e_val (fun i => σT x (cj y v i)), hfx', ← e_val (cj y v), cj_apply]
    change τ y (f (fun i => σT x (v i))) = σ x (τ y (f v))
    rw [hfx', hc]
  let E := endVecRingEquivMatrixEnd (Fin m) (ZMod 2) T
  have entry : ∀ y i j, E (cj y) i j ∈ D := by
    intro y i j
    refine (Subalgebra.mem_centralizer_iff (ZMod 2)).mpr ?_
    rintro _ ⟨x, rfl⟩
    refine LinearMap.ext fun t => ?_
    change σT x (cj y (Pi.single j t) i) = cj y (Pi.single j (σT x t)) i
    have : (Pi.single j (σT x t) : Fin m → T) = fun l => σT x ((Pi.single j t : Fin m → T) l) := by
      funext l
      exact (Pi.apply_single (fun _ => σT x) (fun _ => map_zero _) j t l).symm
    rw [this, cj_comm]
  let ι : Matrix (Fin m) (Fin m) D →+* Matrix (Fin m) (Fin m) (Module.End (ZMod 2) T) :=
    (D.val.toRingHom : D →+* Module.End (ZMod 2) T).mapMatrix
  have ι_inj : Function.Injective ι := fun a b h => Matrix.ext fun i j =>
    Subtype.ext (congrFun (congrFun h i) j)
  let B0 : Y → Matrix (Fin m) (Fin m) D := fun y i j => ⟨E (cj y) i j, entry y i j⟩
  have ιB : ∀ y, ι (B0 y) = E (cj y) := fun y => Matrix.ext fun _ _ => rfl
  let Bh : Y →* Matrix (Fin m) (Fin m) D :=
    { toFun := B0
      map_one' := ι_inj (by rw [ιB, map_one, map_one, map_one])
      map_mul' := fun a b => ι_inj (by rw [map_mul ι, ιB, ιB, ιB, map_mul, map_mul]) }
  have τS_of : ∀ y y', Bh y = Bh y' → τS y = τS y' := by
    intro y y' h
    have h1 : E (cj y) = E (cj y') := by
      rw [← ιB, ← ιB]
      exact congrArg ι h
    have h2 := E.injective h1
    refine LinearMap.ext fun s => ?_
    obtain ⟨v, rfl⟩ := e.surjective s
    rw [← cj_apply, ← cj_apply, h2]
  have hYne : ¬ ∀ y, Bh y = 1 := fun h => by
    obtain ⟨s, hs⟩ := (Submodule.ne_bot_iff S).mp hS0
    refine hs.2 (hfy s fun y => ?_)
    have := τS_of y 1 (by rw [h y, map_one])
    have h1 := congrArg Subtype.val (LinearMap.congr_fun this ⟨s, hs.1⟩)
    rw [map_one] at h1
    exact h1
  -- the dimensions
  obtain ⟨r, hDr⟩ : ∃ r, Nat.card D = 2 ^ r :=
    ⟨Module.finrank (ZMod 2) D, by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := D), Nat.card_zmod]⟩
  have hr1 : 1 ≤ r := by
    have h2 : 1 < Nat.card D := Finite.one_lt_card
    rw [hDr] at h2
    by_contra h
    rw [show r = 0 by omega] at h2
    omega
  have hXne' : ¬ ∀ x, σD x = 1 := fun h => hXne fun x =>
    LinearMap.ext fun s => LinearMap.congr_fun (h x) s
  have hSm : Nat.card S = Nat.card T ^ m := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
  have hcard : Nat.card T ^ m ≤ 256 :=
    hSm ▸ h256 ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨hD4, ht', hm'⟩ := field_dims (D := D) (T := T) hX hY σD hXne' Bh hYne hr1 hDr hcard
  have hT16 : Nat.card T = 16 := by
    have : Module.Finite D T := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := D) (V := T), hD4, ht']
    norm_num
  have hStop : S = ⊤ := by
    have h1 : Nat.card S.toAddSubgroup = Nat.card W := by
      change Nat.card S = Nat.card W
      rw [hSm, hT16, hm', h256]
      norm_num
    exact Submodule.toAddSubgroup_injective
      ((AddSubgroup.eq_top_of_card_eq _ h1).trans (Submodule.top_toAddSubgroup).symm)
  have onS : ∀ w : W, w ∈ S := fun w => hStop.symm ▸ Submodule.mem_top
  have σD_inj : Function.Injective σD := by
    intro a b h
    refine hσ (LinearMap.ext fun w => ?_)
    obtain ⟨v, hv⟩ := hsurj w (onS w)
    have h1 : (fun i => σT a (v i)) = fun i => σT b (v i) :=
      funext fun i => LinearMap.congr_fun h (v i)
    rw [← hv, ← hfx', ← hfx', h1]
  have hX1 : ∃ x : X, x ≠ 1 := by
    by_contra h
    push Not at h
    exact hXne fun x => by rw [h x, map_one]
  have Bh_inj : Function.Injective Bh := by
    intro a b h
    have h2 := τS_of a b h
    refine hτ (LinearMap.ext fun w => ?_)
    exact congrArg Subtype.val (LinearMap.congr_fun h2 ⟨w, onS w⟩)
  have hY1 : ∃ y : Y, y ≠ 1 := by
    by_contra h
    push Not at h
    exact hYne fun y => by rw [h y, map_one]
  obtain ⟨hXA, hXtr, hYA, hYfix⟩ :=
    field_groups (D := D) (T := T) hX hY hD4 ht' σD σD_inj hX1 hm' Bh Bh_inj hY1
  refine ⟨hStop, hXA, hYA, ⟨T, hT16, hTX, fun v hv w hw hv0 hw0 => ?_⟩, fun y hy w hw => ?_⟩
  · obtain ⟨x, hx⟩ := hXtr ⟨v, hv⟩ ⟨w, hw⟩ (fun h => hv0 (congrArg Subtype.val h))
      (fun h => hw0 (congrArg Subtype.val h))
    exact ⟨x, congrArg Subtype.val hx⟩
  · let u := e.symm ⟨w, onS w⟩
    have hu : cj y u = u := by
      refine e.injective ?_
      rw [cj_apply, e.apply_symm_apply]
      exact Subtype.ext hw
    have hsum : ∀ i, ∑ j, Bh y i j • u j = u i := by
      intro i
      have h1 : cj y u i = ∑ j, cj y (Pi.single j (u j)) i := by
        conv_lhs => rw [← Finset.univ_sum_single u]
        rw [map_sum, Finset.sum_apply]
      exact h1.symm.trans (congrFun hu i)
    have u0 : u = 0 := hYfix y hy u hsum
    have h2 : e u = ⟨w, onS w⟩ := e.apply_symm_apply _
    rw [u0, map_zero] at h2
    exact (congrArg Subtype.val h2).symm

/-- The same statement for two commuting subgroups of the automorphism group of a commutative
group of order `256` and exponent `2`. -/
theorem pair_on_group {W : Type} [CommGroup W] [Finite W] (h256 : Nat.card W = 256)
    (hW : ∀ w : W, w ^ 2 = 1) (X Y : Subgroup (MulAut W)) (hX : ⁅X, X⁆ = X) (hY : ⁅Y, Y⁆ = Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) (hfx : ∀ w, (∀ x ∈ X, x w = w) → w = 1)
    (hfy : ∀ w, (∀ y ∈ Y, y w = w) → w = 1) :
    (Nonempty (X ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 X) ≤ 5) ∧
      (Nonempty (Y ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 Y) ≤ 5) ∧
      (∀ S : Subgroup W, (∀ x ∈ X, ∀ w ∈ S, x w ∈ S) → (∀ y ∈ Y, ∀ w ∈ S, y w ∈ S) →
        S = ⊥ ∨ S = ⊤) ∧
      (∃ U : Subgroup W, Nat.card U = 16 ∧
        ∀ v ∈ U, ∀ w ∈ U, v ≠ 1 → w ≠ 1 → ∃ x ∈ X, x v = w) ∧
      ∀ y ∈ Y, y ^ 2 ≠ 1 → ∀ w, y w = w → w = 1 := by
  let : Module (ZMod 2) (Additive W) := AddCommGroup.zmodModule fun w => hW w.toMul
  have : Finite (Additive W) := Finite.of_equiv W Additive.ofMul
  let rep : MulAut W →* Module.End (ZMod 2) (Additive W) :=
    { toFun := fun a => (MonoidHom.toAdditive a.toMonoidHom).toZModLinearMap 2
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have rep_inj : Function.Injective rep := fun a b h => MulEquiv.ext fun w =>
    congrArg Additive.toMul (LinearMap.congr_fun h (Additive.ofMul w))
  let σ : Representation (ZMod 2) X (Additive W) := rep.comp X.subtype
  let τ : Representation (ZMod 2) Y (Additive W) := rep.comp Y.subtype
  have key : ∀ S : Submodule (ZMod 2) (Additive W), S ≠ ⊥ → (∀ x, ∀ w ∈ S, σ x w ∈ S) →
      (∀ y, ∀ w ∈ S, τ y w ∈ S) → ∃ S0 ≤ S, S0 = ⊤ ∧
        (Nonempty (X ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 X) ≤ 5) ∧
        (Nonempty (Y ≃* alternatingGroup (Fin 5)) ∧ Nat.card (Sylow 2 Y) ≤ 5) ∧
        (∃ U : Submodule (ZMod 2) (Additive W), Nat.card U = 16 ∧ (∀ x, ∀ u ∈ U, σ x u ∈ U) ∧
          ∀ v ∈ U, ∀ w ∈ U, v ≠ 0 → w ≠ 0 → ∃ x, σ x v = w) ∧
        ∀ y : Y, y ^ 2 ≠ 1 → ∀ w, τ y w = w → w = 0 := by
    intro S hS0 hSX hSY
    obtain ⟨S0, ⟨h0, hle, h1, h2⟩, hmin⟩ :=
      (wellFounded_lt (α := Submodule (ZMod 2) (Additive W))).has_min
        {S0 | S0 ≠ ⊥ ∧ S0 ≤ S ∧ (∀ x, ∀ w ∈ S0, σ x w ∈ S0) ∧ ∀ y, ∀ w ∈ S0, τ y w ∈ S0}
        ⟨S, hS0, le_rfl, hSX, hSY⟩
    refine ⟨S0, hle, module_pair (W := Additive W) (X := X) (Y := Y) h256 σ τ
      (rep_inj.comp X.subtype_injective) (rep_inj.comp Y.subtype_injective)
      (perfect_type hX) (perfect_type hY) (fun x y w => ?_) (fun w hw => ?_) (fun w hw => ?_)
      S0 h0 h1 h2 fun S' hle' h0' h1' h2' => ?_⟩
    · exact congrArg Additive.ofMul
        (DFunLike.congr_fun (hc x.1 x.2 y.1 y.2) w.toMul)
    · exact congrArg Additive.ofMul (hfx w.toMul fun x hx =>
        congrArg Additive.toMul (hw ⟨x, hx⟩))
    · exact congrArg Additive.ofMul (hfy w.toMul fun y hy =>
        congrArg Additive.toMul (hw ⟨y, hy⟩))
    · exact eq_of_le_of_not_lt hle' fun hlt =>
        hmin S' ⟨h0', hle'.trans hle, h1', h2'⟩ hlt
  have : Nontrivial (Additive W) := by
    have : 1 < Nat.card (Additive W) := by
      change 1 < Nat.card W
      omega
    exact Finite.one_lt_card_iff_nontrivial.mp this
  obtain ⟨-, -, -, hXA, hYA, ⟨U, hU16, -, hUtr⟩, hfix⟩ :=
    key ⊤ top_ne_bot (fun _ _ _ => Submodule.mem_top) fun _ _ _ => Submodule.mem_top
  refine ⟨hXA, hYA, fun S hSX hSY => ?_, ?_, fun y hy h2 w hw => ?_⟩
  · by_cases hS : S = ⊥
    · exact Or.inl hS
    refine Or.inr ?_
    let S' : Submodule (ZMod 2) (Additive W) :=
      AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup S)
    have hS' : S' ≠ ⊥ := fun h => hS (eq_bot_iff.mpr fun w hw => by
      have : Additive.ofMul w ∈ S' := hw
      rw [h, Submodule.mem_bot] at this
      exact Subgroup.mem_bot.mpr (congrArg Additive.toMul this))
    obtain ⟨S0, hle, h0, -⟩ := key S' hS' (fun x w hw => hSX x.1 x.2 w.toMul hw)
      fun y w hw => hSY y.1 y.2 w.toMul hw
    refine eq_top_iff.mpr fun w _ => ?_
    exact hle (h0.symm ▸ Submodule.mem_top : Additive.ofMul w ∈ S0)
  · let U' : Subgroup W := Subgroup.toAddSubgroup.symm U.toAddSubgroup
    refine ⟨U', hU16, fun v hv w hw hv1 hw1 => ?_⟩
    obtain ⟨x, hx⟩ := hUtr (Additive.ofMul v) hv (Additive.ofMul w) hw
      (fun h => hv1 (congrArg Additive.toMul h)) fun h => hw1 (congrArg Additive.toMul h)
    exact ⟨x.1, x.2, congrArg Additive.toMul hx⟩
  · have := hfix ⟨y, hy⟩ (fun h => h2 (congrArg Subtype.val h)) (Additive.ofMul w)
      (congrArg Additive.ofMul hw)
    exact congrArg Additive.toMul this

end UniqueAux

end CosetCSP
