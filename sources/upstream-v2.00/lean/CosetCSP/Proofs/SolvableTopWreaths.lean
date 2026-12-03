/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.MixedFamilies
import CosetCSP.Proofs.WreathTower

/-!
# Wreath products with the automorphism group of a small simple group below a solvable group

For a non-abelian simple quotient `S` of a group of semilinear maps of small dimension:

* `solves_wreath_of_phaseA`: `Aut(S) ≀_Ω Q` is solved for every solvable group `Q` of
  permutations of a finite set, when `S` is Phase A and the dimension is at most `15`, or at most
  `24` in characteristic `2`;
* `thm_8_1_3_small_proved`: dimension at most `9`, where `S` is Phase A by itself;
* `thm_8_1_3_alt_proved`: the alternating groups of degree `5` to `24`;
* `thm_8_1_3_blocks_proved`: `Aut(S) ≀ Q` for a solvable group `Q` of permutations of `m` points,
  when `m` times the dimension is at most `16`, or at most `24` in characteristic `2`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace TopWreathAux

open ClassInductionAux SectionsAAux

section Simple

variable {S : Type} [Group S] [Finite S]

theorem finite_mulAut (S : Type) [Group S] [Finite S] : Finite (MulAut S) :=
  Finite.of_injective (fun f => (f : S → S)) DFunLike.coe_injective

theorem inner_normal (S : Type) [Group S] : (MulAut.conj : S →* MulAut S).range.Normal :=
  inferInstance

end Simple

section Semilinear

variable (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ) {F : Type} [Field F]
  [Finite F] [CharP F p] {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
  (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)

include hOut hf in
/-- A subgroup of `Aut(S)` is a solvable extension of a quotient of a group of semilinear maps. -/
theorem covered_subgroup (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (H : Subgroup (MulAut S)) :
    CoveredMember H := by
  have := finite_mulAut S
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have hIn : I.Normal := inner_normal S
  let c : A →* MulAut S := (MulAut.conj : S →* MulAut S).comp f
  let B : Subgroup A := H.comap c
  let e : B ≃* B.map A.subtype := B.equivMapOfInjective A.subtype A.subtype_injective
  set N : Subgroup H := I.subgroupOf H with hN
  have hNn : N.Normal := inferInstanceAs (I.subgroupOf H).Normal
  have hq : Group.IsSolvable (H ⧸ N) := by
    have : Group.IsSolvable (MulAut S ⧸ I) := hOut S
    let g : H ⧸ N →* MulAut S ⧸ I := QuotientGroup.map N I H.subtype le_rfl
    refine Group.isSolvable_of_isSolvable_injective (f := g) ?_
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact (QuotientGroup.eq_one_iff u).mpr ((QuotientGroup.eq_one_iff (u : MulAut S)).mp hx)
  let g : B →* N :=
    ((c.comp B.subtype).codRestrict H fun b => b.2).codRestrict N fun b => ⟨f b.1, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨⟨a, haH⟩, haI⟩
    obtain ⟨s, hs⟩ : a ∈ I := haI
    obtain ⟨x, hx⟩ := hf s
    have hcx : c x = a := by
      change MulAut.conj (f x) = a
      rw [hx, hs]
    have hxB : x ∈ B := by
      change c x ∈ H
      rw [hcx]
      exact haH
    exact ⟨⟨x, hxB⟩, Subtype.ext (Subtype.ext hcx)⟩
  exact CoveredMember.solvableOverSemilinear p d hd F (B.map A.subtype) N hq
    (g.comp e.symm.toMonoidHom) (hg.comp e.symm.surjective)

include hOut hf in
/-- The subgroups of `Aut(S)` are solved together. -/
theorem solves_subgroups (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => ∃ H : Subgroup (MulAut S), Nonempty (K ≃* H)) r k := by
  have := finite_mulAut S
  obtain ⟨k, hk⟩ := MixedAux.solves_covered_family hOut
    (fun H : Subgroup (MulAut S) => H) (fun H => covered_subgroup hOut p d A f hf hd H) r hr
  exact ⟨k, cohSolves_mono (fun K _ h => h) hk⟩

include hOut hf in
/-- Factor-commutativity of the perfect subgroups of `Aut(S)`, which lie in `S`. -/
theorem fc_perfect (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (L : Subgroup (MulAut S))
    (hL : ⁅L, L⁆ = L) : FactorCommutativity L (pCore p L) := by
  have := finite_mulAut S
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have hIn : I.Normal := inner_normal S
  have hLI : L ≤ I := by
    have : Group.IsSolvable (MulAut S ⧸ I) := hOut S
    let π := QuotientGroup.mk' I
    have h1 : L.map π = ⊥ := by
      have h2 : ⁅L.map π, L.map π⁆ = L.map π := by rw [← Subgroup.map_commutator, hL]
      exact LiftAux.eq_bot_of_perfect_solvable h2
    intro x hx
    have h3 : π x ∈ L.map π := ⟨x, hx, rfl⟩
    rw [h1, Subgroup.mem_bot] at h3
    exact (QuotientGroup.eq_one_iff x).mp h3
  let c : A →* MulAut S := (MulAut.conj : S →* MulAut S).comp f
  let B : Subgroup A := L.comap c
  let θ : B →* L := (c.comp B.subtype).codRestrict L fun b => b.2
  have hθ : Function.Surjective θ := by
    rintro ⟨a, haL⟩
    obtain ⟨s, hs⟩ : a ∈ I := hLI haL
    obtain ⟨x, hx⟩ := hf s
    have hcx : c x = a := by
      change MulAut.conj (f x) = a
      rw [hx, hs]
    have hxB : x ∈ B := by
      change c x ∈ L
      rw [hcx]
      exact haL
    exact ⟨⟨x, hxB⟩, Subtype.ext hcx⟩
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  let φ : B →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp (A.subtype.comp B.subtype)
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp
      (A.subtype_injective.comp B.subtype_injective)
  have h1 := OneSlotAux.fc_semilinear p d hd φ hφ (fun b => b.1.1.2) θ.ker
  exact ImmunityAux.factorCommutativity_of_equiv p
    (QuotientGroup.quotientKerEquivOfSurjective θ hθ) h1

include hOut hf in
/-- `Aut(S) ≀_Ω Q` with `Q` solvable, for a Phase-A simple `S` with a small representation. -/
theorem solves_wreath_of_phaseA (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24))
    (hna : ¬ ∀ a b : S, a * b = b * a) (hPA : IsPhaseA S) (Ω : Type) [Finite Ω] [Nonempty Ω]
    (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) Q)) r k := by
  have := finite_mulAut S
  have hd' : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24) := by omega
  obtain ⟨k, hk⟩ := cor_4_8_2_proved (MulAut S) (ChiefAux.phaseA_mulAut hOut S hna hPA)
    (fun r' hr' => solves_subgroups hOut p d A f hf hd' r' hr') p
    (fun L hL => fc_perfect hOut p d A f hf hd L hL) Ω Q hQ ⊥ bot_le r hr
  exact ⟨k, cohSolves_mono (fun K _ h => h.map fun e => e.trans QuotientGroup.quotientBot.symm) hk⟩

include p hOut hf in
omit [IsSimpleGroup S] in
/-- A simple quotient of a group of semilinear maps in dimension at most `9` is Phase A. -/
theorem phaseA_of_small (hd : d ≤ 9) : IsPhaseA S := by
  refine ResidualAux.phaseA_of_count hOut S fun H => ?_
  by_contra h
  have h5 : SpreadAux.Spread H 5 := SpreadAux.of_factors (by omega)
  let B : Subgroup A := H.comap f
  let π : B →* H := (f.comp B.subtype).codRestrict H fun b => b.2
  have hπ : Function.Surjective π := by
    rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := hf s
    have hxB : x ∈ B := by
      change f x ∈ H
      rw [hx]
      exact hs
    exact ⟨⟨x, hxB⟩, Subtype.ext hx⟩
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  have h6 : SpreadAux.Spread B 5 := SpreadAux.of_surjective π hπ h5
  let φ : B →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp (A.subtype.comp B.subtype)
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp
      (A.subtype_injective.comp B.subtype_injective)
  have h7 := SpreadAux.semilinear p d (Or.inl (by omega)) φ hφ (fun b => b.1.1.2) h6
  omega

end Semilinear

/-- The permutation matrices over the field with two elements. -/
def permLin (n : ℕ) : Equiv.Perm (Fin n) →* semilinearGroup (ZMod 2) (Fin n → ZMod 2) where
  toFun σ := ⟨Equiv.arrowCongr σ (Equiv.refl (ZMod 2)),
    fun _ _ => rfl, RingEquiv.refl _, fun _ _ => rfl⟩
  map_one' := Subtype.ext (Equiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

theorem permLin_injective (n : ℕ) : Function.Injective (permLin n) := by
  intro σ τ h
  refine Equiv.ext fun x => ?_
  have h1 := congrFun (Equiv.congr_fun (congrArg Subtype.val h) (Pi.single x 1)) (τ x)
  change (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) (σ.symm (τ x)) =
    (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) (τ.symm (τ x)) at h1
  rw [τ.symm_apply_apply, Pi.single_eq_same] at h1
  have h2 : σ.symm (τ x) = x := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h1
    exact zero_ne_one h1
  exact (σ.symm_apply_eq.mp h2).symm

section Blocks

variable {F : Type} [Field F] [Finite F]

/-- The automorphisms of a finite field commute. -/
theorem ringAut_comm (σ τ : F ≃+* F) (x : F) : σ (τ x) = τ (σ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have key : ∀ ρ : F ≃+* F, ∃ i : ℤ, ρ (g : F) = (g : F) ^ i := by
    intro ρ
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.map (ρ : F →* F) g))
    exact ⟨i, by rw [← Units.val_zpow_eq_zpow_val, hi]; rfl⟩
  obtain ⟨i, hi⟩ := key σ
  obtain ⟨j, hj⟩ := key τ
  have h1 : σ (τ (g : F)) = τ (σ (g : F)) := by
    rw [hj, hi, map_zpow₀, map_zpow₀, hi, hj, ← zpow_mul, ← zpow_mul, mul_comm]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
  have hxg : x = (g : F) ^ n := by
    rw [← Units.val_zpow_eq_zpow_val, hn]
    rfl
  rw [hxg, map_zpow₀, map_zpow₀, map_zpow₀, map_zpow₀, h1]

variable {d : ℕ}

/-- The linear members of a group of semilinear maps. -/
def linearPart (A : Subgroup (semilinearGroup F (Fin d → F))) : Subgroup A where
  carrier := {a | ∀ (c : F) (v : Fin d → F), a.1.1 (c • v) = c • a.1.1 v}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb c v := by
    change a.1.1 (b.1.1 (c • v)) = c • a.1.1 (b.1.1 v)
    rw [hb, ha]
  inv_mem' {a} ha c v := by
    refine a.1.1.injective ?_
    have cancel : ∀ w, a.1.1 ((a⁻¹).1.1 w) = w := fun w => a.1.1.apply_symm_apply w
    rw [ha, cancel, cancel]

/-- Commutators of semilinear maps over a finite field are linear. -/
theorem commutator_le_linearPart (A : Subgroup (semilinearGroup F (Fin d → F))) :
    commutator A ≤ linearPart A := by
  rw [commutator_def]
  refine Subgroup.commutator_le.mpr fun a _ b _ c v => ?_
  obtain ⟨σ, hσ⟩ := a.1.2.2
  obtain ⟨τ, hτ⟩ := b.1.2.2
  have inv : ∀ (g : A) (ρ : F ≃+* F), (∀ (e : F) w, g.1.1 (e • w) = ρ e • g.1.1 w) →
      ∀ (e : F) w, (g⁻¹).1.1 (e • w) = ρ.symm e • (g⁻¹).1.1 w := by
    intro g ρ hg e w
    refine g.1.1.injective ?_
    have cancel : ∀ u, g.1.1 ((g⁻¹).1.1 u) = u := fun u => g.1.1.apply_symm_apply u
    rw [hg, cancel, cancel, ρ.apply_symm_apply]
  have hscal : σ (τ (σ.symm (τ.symm c))) = c := by
    rw [ringAut_comm σ τ, σ.apply_symm_apply, τ.apply_symm_apply]
  change a.1.1 (b.1.1 ((a⁻¹).1.1 ((b⁻¹).1.1 (c • v)))) =
    c • a.1.1 (b.1.1 ((a⁻¹).1.1 ((b⁻¹).1.1 v)))
  rw [inv b τ hτ, inv a σ hσ, hτ, hσ, hscal]

/-- `m` linear maps of dimension `d`, put on the diagonal. -/
def blockPerm (m : ℕ) (A : Subgroup (semilinearGroup F (Fin d → F))) :
    (Fin m → linearPart A) →* Equiv.Perm (Fin (m * d) → F) :=
  let E : (Fin (m * d) → F) ≃ₗ[F] (Fin m → Fin d → F) :=
    (LinearEquiv.funCongrLeft F F finProdFinEquiv).trans (LinearEquiv.curry F F (Fin m) (Fin d))
  { toFun := fun a => E.toEquiv.symm.permCongr (Equiv.piCongrRight fun i => (a i).1.1.1)
    map_one' := by
      refine Equiv.ext fun v => ?_
      change E.symm (E v) = v
      exact E.symm_apply_apply v
    map_mul' := fun a b => by
      refine Equiv.ext fun v => ?_
      change E.symm (fun i => (a i).1.1.1 ((b i).1.1.1 (E v i))) =
        E.symm (fun i => (a i).1.1.1 (E (E.symm fun j => (b j).1.1.1 (E v j)) i))
      rw [E.apply_symm_apply] }

omit [Finite F] in
theorem blockPerm_mem (m : ℕ)(A : Subgroup (semilinearGroup F (Fin d → F)))
    (a : Fin m → linearPart A) : blockPerm m A a ∈ semilinearGroup F (Fin (m * d) → F) := by
  let E : (Fin (m * d) → F) ≃ₗ[F] (Fin m → Fin d → F) :=
    (LinearEquiv.funCongrLeft F F finProdFinEquiv).trans (LinearEquiv.curry F F (Fin m) (Fin d))
  have happ : ∀ v, blockPerm m A a v = E.symm (fun i => (a i).1.1.1 (E v i)) := fun _ => rfl
  refine ⟨fun x y => ?_, RingEquiv.refl F, fun c v => ?_⟩
  · rw [happ, happ, happ, ← map_add]
    refine congrArg E.symm (funext fun i => ?_)
    rw [map_add]
    exact (a i).1.1.2.1 _ _
  · rw [happ, happ, RingEquiv.refl_apply, ← map_smul]
    refine congrArg E.symm (funext fun i => ?_)
    rw [map_smul]
    exact (a i).2 c _

omit [Finite F] in
theorem blockPerm_injective (m : ℕ)(A : Subgroup (semilinearGroup F (Fin d → F))) :
    Function.Injective (blockPerm m A) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro a ha
  let E : (Fin (m * d) → F) ≃ₗ[F] (Fin m → Fin d → F) :=
    (LinearEquiv.funCongrLeft F F finProdFinEquiv).trans (LinearEquiv.curry F F (Fin m) (Fin d))
  have happ : ∀ v, blockPerm m A a v = E.symm (fun i => (a i).1.1.1 (E v i)) := fun _ => rfl
  funext i
  refine Subtype.ext (Subtype.ext (Subtype.ext (Equiv.ext fun w => ?_)))
  have h1 : blockPerm m A a (E.symm fun _ => w) = E.symm fun _ => w := by
    rw [MonoidHom.mem_ker.mp ha]
    rfl
  rw [happ, E.apply_symm_apply] at h1
  exact congrFun (E.symm.injective h1) i

end Blocks

end TopWreathAux

open TopWreathAux ClassInductionAux SectionsAAux

/-- Lemma 8.1(3), representations of dimension at most `9`. -/
theorem thm_8_1_3_small_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 9) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) Q)) r k :=
  solves_wreath_of_phaseA hOut p d A f hf (Or.inl (by omega)) hna
    (phaseA_of_small hOut p d A f hf hd) Ω Q hQ r hr

/-- Lemma 8.1(3), alternating groups of degree `5` to `24`. -/
theorem thm_8_1_3_alt_proved (hOut : SchreierConjecture) (n : ℕ) (h5 : 5 ≤ n) (hn : n ≤ 24)
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* Wreath (MulAut (alternatingGroup (Fin n))) Q)) r k := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using h5)
  have hna : ¬ ∀ a b : alternatingGroup (Fin n), a * b = b * a := by
    intro h
    have hc := alternatingGroup.center_eq_bot (α := Fin n) (by simp; omega)
    have ht : Subgroup.center (alternatingGroup (Fin n)) = ⊤ :=
      eq_top_iff.mpr fun x _ => Subgroup.mem_center_iff.mpr fun y => h y x
    exact top_ne_bot (ht.symm.trans hc)
  have hPA : IsPhaseA (alternatingGroup (Fin n)) :=
    ResidualAux.phaseA_subgroup (phaseA_perm hOut (Fin n) (by simpa using hn)) _
  let j : alternatingGroup (Fin n) →* semilinearGroup (ZMod 2) (Fin n → ZMod 2) :=
    (permLin n).comp (alternatingGroup (Fin n)).subtype
  have hj : Function.Injective j := (permLin_injective n).comp Subtype.val_injective
  let e := MonoidHom.ofInjective hj
  exact solves_wreath_of_phaseA hOut 2 n j.range e.symm.toMonoidHom e.symm.surjective
    (Or.inr ⟨rfl, hn⟩) hna hPA Ω Q hQ r hr

/-- Lemma 8.1(3), a solvable top group on few points: the blocks fit into one small space. -/
theorem thm_8_1_3_blocks_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d m : ℕ)
    (hd : m * d ≤ 16 ∨ (p = 2 ∧ m * d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (Q : Subgroup (Equiv.Perm (Fin m))) (hQ : Group.IsSolvable Q) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) Q)) r k := by
  have := finite_mulAut S
  have : Finite (Wreath (MulAut S) Q) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  set I : Subgroup (MulAut S) := (MulAut.conj : S →* MulAut S).range with hI
  have hIn : I.Normal := inner_normal S
  let base : (Fin m → S) →* Wreath (MulAut S) Q :=
    SemidirectProduct.inl.comp
      (MonoidHom.pi fun i => (MulAut.conj : S →* MulAut S).comp (Pi.evalMonoidHom _ i))
  set N : Subgroup (Wreath (MulAut S) Q) := base.range with hN
  have hNn : N.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨s, rfl⟩ g
    have hconj : ∀ (a : MulAut S) (x : S), a * MulAut.conj x * a⁻¹ = MulAut.conj (a x) := by
      intro a x
      refine MulEquiv.ext fun y => ?_
      simp [MulAut.mul_apply, MulAut.conj_apply]
    refine ⟨fun i => g.left i (s ((g.right.1)⁻¹ i)), ?_⟩
    have h1 : ∀ x : Fin m → MulAut S,
        g * SemidirectProduct.inl x * g⁻¹ =
          SemidirectProduct.inl (g.left * (permAut (Fin m) (MulAut S) g.right.1 x) * g.left⁻¹) := by
      intro x
      refine SemidirectProduct.ext ?_ ?_
      · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]
      · simp [SemidirectProduct.mul_right]
    refine Eq.trans ?_ (h1 _).symm
    refine congrArg SemidirectProduct.inl (funext fun i => ?_)
    exact (hconj (g.left i) (s ((g.right.1)⁻¹ i))).symm
  have hq : Group.IsSolvable (Wreath (MulAut S) Q ⧸ N) := by
    have : Group.IsSolvable (MulAut S ⧸ I) := hOut S
    have hker : N ≤ (SemidirectProduct.rightHom : Wreath (MulAut S) Q →* Q).ker := by
      rintro _ ⟨s, rfl⟩
      exact MonoidHom.mem_ker.mpr (SemidirectProduct.rightHom_inl _)
    let g : Wreath (MulAut S) Q ⧸ N →* Q := QuotientGroup.lift N SemidirectProduct.rightHom hker
    let M : Subgroup (Fin m → MulAut S) := N.comap SemidirectProduct.inl
    let u : (Fin m → MulAut S) ⧸ M →* Wreath (MulAut S) Q ⧸ N :=
      QuotientGroup.map M N SemidirectProduct.inl le_rfl
    let w : (Fin m → MulAut S) →* (Fin m → MulAut S ⧸ I) :=
      MonoidHom.pi fun i => (QuotientGroup.mk' I).comp (Pi.evalMonoidHom _ i)
    have hw : M ≤ w.ker := by
      rintro x ⟨s, hs⟩
      have hx := SemidirectProduct.inl_injective hs
      refine MonoidHom.mem_ker.mpr (funext fun i => ?_)
      exact (QuotientGroup.eq_one_iff _).mpr ⟨s i, congrFun hx i⟩
    have hwM : w.ker ≤ M := by
      intro x hx
      have h2 : ∀ i, x i ∈ I := fun i =>
        (QuotientGroup.eq_one_iff _).mp (congrFun (MonoidHom.mem_ker.mp hx) i)
      choose s hs using h2
      exact ⟨s, congrArg SemidirectProduct.inl (funext hs)⟩
    have : Group.IsSolvable (Fin m → MulAut S ⧸ I) :=
      isSolvable_pi_of_finite (fun _ : Fin m => MulAut S ⧸ I)
    have : Group.IsSolvable ((Fin m → MulAut S) ⧸ M) := by
      refine Group.isSolvable_of_isSolvable_injective (f := QuotientGroup.lift M w hw) ?_
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M x
      exact (QuotientGroup.eq_one_iff y).mpr (hwM hx)
    refine Group.isSolvable_of_ker_le_range u g fun x hx => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
    have hy : y.right = 1 := MonoidHom.mem_ker.mp hx
    refine ⟨QuotientGroup.mk' M y.left, ?_⟩
    have h3 : SemidirectProduct.inl y.left = y := SemidirectProduct.ext rfl hy.symm
    change QuotientGroup.mk' N (SemidirectProduct.inl y.left) = QuotientGroup.mk' N y
    rw [h3]
  -- the base group is a quotient of a group of linear maps in dimension `m d`
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  have : Finite (semilinearGroup F (Fin (m * d) → F)) := Subtype.finite
  have hperf : commutator S = ⊤ := by
    rcases (inferInstance : (commutator S).Normal).eq_bot_or_eq_top with h | h
    · refine absurd (fun a b : S => ?_) hna
      have h1 : ⁅a, b⁆ ∈ commutator S := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact h1
    · exact h
  have honto : ∀ s : S, ∃ a : linearPart A, f a.1 = s := by
    intro s
    have h1 : (commutator A).map f = ⊤ := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf,
        ← commutator_def, hperf]
    obtain ⟨a, ha, has⟩ : s ∈ (commutator A).map f := h1 ▸ Subgroup.mem_top s
    exact ⟨⟨a, commutator_le_linearPart A ha⟩, has⟩
  let Φ : (Fin m → linearPart A) →* semilinearGroup F (Fin (m * d) → F) :=
    (blockPerm m A).codRestrict _ (blockPerm_mem m A)
  have hΦ : Function.Injective Φ := fun a b e =>
    blockPerm_injective m A (congrArg Subtype.val e)
  let e := MonoidHom.ofInjective hΦ
  let down : (Fin m → linearPart A) →* (Fin m → S) :=
    MonoidHom.pi fun i => (f.comp (linearPart A).subtype).comp (Pi.evalMonoidHom _ i)
  have hdown : Function.Surjective down := by
    intro s
    choose a ha using fun i => honto (s i)
    exact ⟨a, funext ha⟩
  let g : Φ.range →* N := base.rangeRestrict.comp (down.comp e.symm.toMonoidHom)
  have hg : Function.Surjective g :=
    base.rangeRestrict_surjective.comp (hdown.comp e.symm.surjective)
  exact LargeAux.solves_of_layered hOut _
    (MixedAux.layered_extension hOut p (m * d) hd F Φ.range _ N hq g hg) r hr

end CosetCSP
