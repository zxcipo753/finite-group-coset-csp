/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Orthogonal
import CosetCSP.Proofs.OrthogonalCore
import CosetCSP.Proofs.Immunity

/-!
# Residual commutativity in linear and semilinear groups

Let `H` be a finite group of semilinear permutations of a space of small dimension and `L` a
perfect normal subgroup whose quotient by its solvable radical is a product of non-abelian simple
groups. Then `[L, R] ≤ O_p(H)` for every normal `R` meeting `L` inside the solvable radical, if
either the simple groups are Phase-B groups (this uses Schreier's conjecture), or there are at
least five factors and `H` permutes them transitively and not solvably.
-/

namespace CosetCSP

namespace ResidualAux

open Module OrthoAux FactorAux PhaseAAux SocleStructureAux LiftAux PermBoundAux
open scoped commutatorElement Matrix

/-! ## At most four factors -/

/-- A finite group acting faithfully on a space of dimension at most `9` has at most four
factors. -/
theorem count_linear (r : ℕ) [Fact r.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k r]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (hV : finrank k V ≤ 9)
    (H : Type) [Group H] [Finite H] (ρ : Representation k H V) (hρ : Function.Injective ρ) :
    Nat.card (Factors H) ≤ 4 := by
  obtain ⟨hperf, hnorm, hsolv⟩ := lift_data (K := H) ⊤ fun _ => le_top
  set J : Factors H → Subgroup (⊤ : Subgroup H) :=
    fun i => (FactorAux.lift i).subgroupOf ⊤ with hJ
  have hfam := family_iSup J hperf hnorm hsolv
  set L : Subgroup (⊤ : Subgroup H) := ⨆ j, J j with hL
  let ρL : Representation k L V := ρ.comp ((Subgroup.subtype ⊤).comp L.subtype)
  have hcount := two_mul_active_le r (coreAll r Fact.out k L) hfam (finrank k V) (by omega) V ρL
    rfl
  have hall : active ρL (fun i => (J i).subgroupOf L) = Set.univ := by
    refine Set.eq_univ_of_forall fun i hf => lift_ne_bot i ?_
    refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha => ?_
    have haJ : (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup H)) ∈ J i := ha
    have h1 : ρ a = 1 := LinearMap.ext fun v => hf ⟨_, le_iSup J i haJ⟩ haJ v
    exact hρ (h1.trans (map_one ρ).symm)
  rw [hall, Set.ncard_univ] at hcount
  omega

/-- A group acting faithfully, by linear maps over the field of `r` elements, on a space with at
most `r ^ 9` elements has at most four factors. -/
theorem count_zmod (r : ℕ) [Fact r.Prime] (V : Type) [AddCommGroup V] [Module (ZMod r) V]
    [Finite V] (hcard : Nat.card V ≤ r ^ 9) (H : Type) [Group H] [Finite H]
    (f : H → (V →ₗ[ZMod r] V)) (f1 : f 1 = LinearMap.id)
    (fm : ∀ a b, f (a * b) = (f a).comp (f b)) (finj : Function.Injective f) :
    Nat.card (Factors H) ≤ 4 := by
  have hr : r.Prime := Fact.out
  have : Module.Finite (ZMod r) V := Module.Finite.of_finite
  have hfin : finrank (ZMod r) V ≤ 9 := by
    have : Fintype V := Fintype.ofFinite _
    have h1 := Module.card_eq_pow_finrank (K := ZMod r) (V := V)
    rw [ZMod.card, ← Nat.card_eq_fintype_card] at h1
    refine (Nat.pow_le_pow_iff_right hr.one_lt).mp ?_
    rw [← h1]
    exact hcard
  obtain ⟨n, hn⟩ : ∃ n, n = finrank (ZMod r) V := ⟨_, rfl⟩
  let bas : Module.Basis (Fin n) (ZMod r) V :=
    (Module.finBasis (ZMod r) V).reindex (finCongr hn.symm)
  let ι : ZMod r →+* AlgebraicClosure (ZMod r) := algebraMap _ _
  let mat := fun g => LinearMap.toMatrix bas bas (f g)
  have m1 : mat 1 = 1 := by
    change LinearMap.toMatrix bas bas (f 1) = 1
    rw [f1, LinearMap.toMatrix_id]
  have mm : ∀ a b, mat (a * b) = mat a * mat b := fun a b => by
    change LinearMap.toMatrix bas bas (f (a * b)) = _
    rw [fm, LinearMap.toMatrix_comp bas bas bas]
  let ρm : H →* Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod r)) :=
    { toFun := fun g => (mat g).map ι
      map_one' := by rw [m1, Matrix.map_one ι ι.map_zero ι.map_one]
      map_mul' := fun a b => by rw [mm, Matrix.map_mul] }
  let ρ : Representation (AlgebraicClosure (ZMod r)) H (Fin n → AlgebraicClosure (ZMod r)) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod r))
      ≃ₐ[AlgebraicClosure (ZMod r)] Module.End (AlgebraicClosure (ZMod r))
        (Fin n → AlgebraicClosure (ZMod r))).toAlgHom.toRingHom.toMonoidHom.comp ρm
  have hρ : Function.Injective ρ := by
    intro g g' h
    have h1 : (mat g).map ι = (mat g').map ι := Matrix.toLinAlgEquiv'.injective h
    exact finj ((LinearMap.toMatrix bas bas).injective (Matrix.map_injective ι.injective h1))
  refine count_linear r (k := AlgebraicClosure (ZMod r))
    (V := Fin n → AlgebraicClosure (ZMod r)) ?_ H ρ hρ
  rw [Module.finrank_fin_fun]
  omega

/-- The same for automorphisms of an elementary abelian group of order at most `r ^ 9`. -/
theorem count_aut (r : ℕ) [Fact r.Prime] (A : Type) [CommGroup A] [Finite A]
    (hA : ∀ a : A, a ^ r = 1) (hcard : Nat.card A ≤ r ^ 9) (H : Subgroup (MulAut A)) :
    Nat.card (Factors H) ≤ 4 := by
  let : Module (ZMod r) (Additive A) := AddCommGroup.zmodModule fun x => hA x.toMul
  have : Finite (Additive A) := ‹Finite A›
  let act : H → Additive A →+ Additive A := fun g =>
    { toFun := fun v => Additive.ofMul ((g.1 : A ≃* A) v.toMul)
      map_zero' := congrArg Additive.ofMul (map_one (g.1 : A ≃* A))
      map_add' := fun x y => congrArg Additive.ofMul (map_mul (g.1 : A ≃* A) x.toMul y.toMul) }
  let f : H → (Additive A →ₗ[ZMod r] Additive A) := fun g =>
    { toFun := act g
      map_add' := (act g).map_add
      map_smul' := fun c x => ZMod.map_smul (act g) c x }
  refine count_zmod r (Additive A) hcard H f
    (LinearMap.ext fun v => show act 1 v = v from rfl)
    (fun a b => LinearMap.ext fun v => show act (a * b) v = act a (act b v) from rfl)
    fun a b h => ?_
  exact Subtype.ext (MulEquiv.ext fun x => LinearMap.congr_fun h (Additive.ofMul x))

/-- Commuting factors move disjoint sets of at least five points, so a group acting faithfully on
at most `24` points has at most four factors. -/
theorem count_perm (H : Type) [Group H] [Finite H] (α : Type) [Finite α] (hα : Nat.card α ≤ 24)
    (f : H →* Equiv.Perm α) (hf : Function.Injective f) : Nat.card (Factors H) ≤ 4 := by
  classical
  have hcomm : ∀ i j : Factors H, i ≠ j → ∀ a ∈ FactorAux.lift i, ∀ b ∈ FactorAux.lift j,
      ∀ x, f a (f b x) = f b (f a x) := by
    intro i j hij a ha b hb x
    have h1 := bound39 (Nat.card α) (by omega) H _ _ (CosetCSP.pair_lifts H i j hij) α rfl f
    rw [Subgroup.map_eq_bot_iff_of_injective _ hf] at h1
    have h2 : ⁅a, b⁆ ∈ (⊥ : Subgroup H) := h1 ▸ Subgroup.commutator_mem_commutator ha hb
    have h3 := commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h2)
    rw [← Equiv.Perm.mul_apply, ← map_mul, h3, map_mul, Equiv.Perm.mul_apply]
  let orb : Factors H → α → α → Prop := fun i x y => ∃ a ∈ FactorAux.lift i, f a x = y
  have self : ∀ i x, orb i x x := fun i x => ⟨1, one_mem _, by rw [map_one]; rfl⟩
  have step : ∀ i x y, orb i x y → ∀ a ∈ FactorAux.lift i, orb i x (f a y) := by
    rintro i x y ⟨b, hb, rfl⟩ a ha
    exact ⟨a * b, mul_mem ha hb, by rw [map_mul]; rfl⟩
  have back : ∀ i x y, orb i x y → orb i y x := by
    rintro i x y ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, PermBoundAux.apply_inv_apply f a x⟩
  have moved : ∀ i, ∃ x, ∃ a ∈ FactorAux.lift i, f a x ≠ x := by
    intro i
    by_contra h
    push Not at h
    refine lift_ne_bot i ((Subgroup.eq_bot_iff_forall _).mpr fun a ha => hf ?_)
    rw [map_one]
    exact Equiv.ext fun x => h x a ha
  have five : ∀ i x, (∃ a ∈ FactorAux.lift i, f a x ≠ x) → 5 ≤ Nat.card {y // orb i x y} := by
    rintro i x ⟨a, ha, hax⟩
    by_contra h
    have h1 : ∀ (g : FactorAux.lift i) (y : α), orb i x y → orb i x (f g.1 y) :=
      fun g y hy => step i x y hy g.1 g.2
    have h2 := perm_four (α := {y // orb i x y}) (by omega) (perfect_type (lift_perfect i))
      (subAct (f.comp (FactorAux.lift i).subtype) (orb i x) h1) ⟨a, ha⟩
    have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 ⟨x, self i x⟩)
    exact hax h3
  have disj : ∀ i j, i ≠ j → ∀ x, (∃ a ∈ FactorAux.lift i, f a x ≠ x) →
      (∃ b ∈ FactorAux.lift j, f b x ≠ x) → False := by
    intro i j hij x hi ⟨b0, hb0, hb0x⟩
    have h5 := five i x hi
    -- the translates of the orbit of `x` under the other factor
    let blk : FactorAux.lift j → Set α := fun b => {y | orb i (f b.1 x) y}
    have image : ∀ b : FactorAux.lift j, ∀ y, orb i x y → f b.1 y ∈ blk b := by
      rintro b y ⟨a, ha, rfl⟩
      exact ⟨a, ha, hcomm i j hij a ha b.1 b.2 x⟩
    have same : ∀ b b' : FactorAux.lift j, ∀ z, z ∈ blk b → z ∈ blk b' → blk b = blk b' := by
      intro b b' z hz hz'
      have key : ∀ w w' : α, orb i w z → orb i w' z → ∀ y, orb i w y → orb i w' y := by
        rintro w w' hw ⟨c, hc, hcz⟩ y ⟨d, hd, rfl⟩
        obtain ⟨e, he, hez⟩ := back i w z hw
        refine ⟨d * e * c, mul_mem (mul_mem hd he) hc, ?_⟩
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcz, hez]
      exact Set.ext fun y => ⟨key _ _ hz hz' y, key _ _ hz' hz y⟩
    by_cases hfix : ∀ b : FactorAux.lift j, blk b = blk 1
    · have hb1 : blk 1 = {y | orb i x y} := by
        change {y | orb i (f ((1 : FactorAux.lift j) : H) x) y} = _
        rw [OneMemClass.coe_one, map_one]
        rfl
      have h1 : ∀ (g : FactorAux.lift j) (y : α), orb i x y → orb i x (f g.1 y) := by
        intro g y hy
        have := image g y hy
        rwa [hfix g, hb1] at this
      let σ := subAct (f.comp (FactorAux.lift j).subtype) (orb i x) h1
      have hinj : Function.Injective fun τ : σ.range => τ.1 ⟨x, self i x⟩ := by
        rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ h
        refine Subtype.ext (Equiv.ext fun ⟨y, a, ha, e⟩ => Subtype.ext ?_)
        have h0 : f g.1 x = f g'.1 x := congrArg Subtype.val h
        change f g.1 y = f g'.1 y
        rw [← e, ← hcomm i j hij a ha g.1 g.2, ← hcomm i j hij a ha g'.1 g'.2, h0]
      have hle : Nat.card σ.range ≤ 32 := by
        have h1 := Nat.card_le_card_of_injective _ hinj
        have h2 : Nat.card {y // orb i x y} ≤ Nat.card α :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        omega
      have hperf : ⁅(⊤ : Subgroup σ.range), (⊤ : Subgroup σ.range)⁆ = ⊤ := by
        exact perfect_range (perfect_type (lift_perfect j)) σ
      have h2 := trivial_of_card_le hperf hle ⟨σ ⟨b0, hb0⟩, _, rfl⟩
      have h3 := congrArg Subtype.val
        (DFunLike.congr_fun (congrArg Subtype.val h2) ⟨x, self i x⟩)
      exact hb0x h3
    · let X := Set.range blk
      have act : ∀ g : FactorAux.lift j, ∀ S ∈ X, f g.1 '' S ∈ X := by
        rintro g _ ⟨b, rfl⟩
        refine ⟨g * b, (Set.ext fun z => ?_).symm⟩
        constructor
        · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [MulMemClass.coe_mul, map_mul, Equiv.Perm.mul_apply,
            hcomm i j hij a ha g.1 g.2]
        · rintro ⟨a, ha, rfl⟩
          refine ⟨f a (f b.1 x), ⟨a, ha, rfl⟩, ?_⟩
          rw [MulMemClass.coe_mul, map_mul, Equiv.Perm.mul_apply,
            hcomm i j hij a ha g.1 g.2]
      let τ : FactorAux.lift j →* Equiv.Perm X :=
        { toFun := fun g =>
            { toFun := fun S => ⟨f g.1 '' S.1, act g S.1 S.2⟩
              invFun := fun S => ⟨f g⁻¹.1 '' S.1, act g⁻¹ S.1 S.2⟩
              left_inv := fun S => Subtype.ext (by
                change f ((g⁻¹ : FactorAux.lift j) : H) '' (f g.1 '' S.1) = S.1
                rw [Set.image_image, InvMemClass.coe_inv]
                simp only [PermBoundAux.apply_inv_apply, Set.image_id'])
              right_inv := fun S => Subtype.ext (by
                change f g.1 '' (f ((g⁻¹ : FactorAux.lift j) : H) '' S.1) = S.1
                rw [Set.image_image, InvMemClass.coe_inv]
                simp only [PermBoundAux.apply_apply_inv, Set.image_id']) }
          map_one' := Equiv.ext fun S => Subtype.ext (by
            change f ((1 : FactorAux.lift j) : H) '' S.1 = S.1
            rw [OneMemClass.coe_one, map_one]
            exact Set.image_id _)
          map_mul' := fun a b => Equiv.ext fun S => Subtype.ext (by
            change f ((a * b : FactorAux.lift j) : H) '' S.1 = f a.1 '' (f b.1 '' S.1)
            rw [Set.image_image, MulMemClass.coe_mul, map_mul]
            rfl) }
      have hX : 5 ≤ Nat.card X := by
        by_contra h
        apply hfix
        intro b
        have h1 := perm_four (α := X) (by omega) (perfect_type (lift_perfect j)) τ b
        have h2 := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨blk 1, 1, rfl⟩)
        change f b.1 '' blk 1 = blk 1 at h2
        have h3 : f b.1 x ∈ f b.1 '' blk 1 := by
          refine ⟨x, ?_, rfl⟩
          change orb i (f ((1 : FactorAux.lift j) : H) x) x
          rw [OneMemClass.coe_one, map_one]
          exact self i x
        rw [h2] at h3
        exact same b 1 _ (self i _) h3
      choose rep hrep using fun S : X => S.2
      let m : {y // orb i x y} × X → α := fun q => f (rep q.2).1 q.1.1
      have hm : Function.Injective m := by
        rintro ⟨y, S⟩ ⟨y', S'⟩ h
        have h1 : m (y, S) ∈ blk (rep S) := image (rep S) y.1 y.2
        have h2 : m (y, S) ∈ blk (rep S') := h ▸ image (rep S') y'.1 y'.2
        have hSS : S = S' := Subtype.ext (by
          rw [← hrep S, ← hrep S']
          exact same _ _ _ h1 h2)
        subst hSS
        exact Prod.ext (Subtype.ext ((f (rep S).1).injective h)) rfl
      have h1 := Nat.card_le_card_of_injective m hm
      rw [Nat.card_prod] at h1
      have h2 := Nat.mul_le_mul h5 hX
      omega
  choose x hx using moved
  have emb : ∀ i, Nonempty (Fin 5 ↪ {y // orb i (x i) y}) := by
    intro i
    have := Fintype.ofFinite {y // orb i (x i) y}
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact five i (x i) (hx i)
  have mv : ∀ i y, orb i (x i) y → ∃ a ∈ FactorAux.lift i, f a y ≠ y := by
    intro i y hy
    by_contra h
    push Not at h
    obtain ⟨c, hc, e⟩ := back i (x i) y hy
    rw [h c hc] at e
    obtain ⟨a, ha, hax⟩ := hx i
    exact hax (e ▸ h a ha)
  let m : Factors H × Fin 5 → α := fun q => ((emb q.1).some q.2).1
  have hm : Function.Injective m := by
    rintro ⟨i, n⟩ ⟨j, n'⟩ h
    have hij : i = j := by
      by_contra hij
      have h1 := mv i _ ((emb i).some n).2
      have h2 := mv j _ ((emb j).some n').2
      change ∃ a ∈ FactorAux.lift i, f a (m (i, n)) ≠ m (i, n) at h1
      change ∃ a ∈ FactorAux.lift j, f a (m (j, n')) ≠ m (j, n') at h2
      rw [← h] at h2
      exact disj i j hij _ h1 h2
    subst hij
    exact Prod.ext rfl ((emb i).some.injective (Subtype.ext h))
  have h1 := Nat.card_le_card_of_injective m hm
  rw [Nat.card_prod, Nat.card_fin] at h1
  omega

/-! ## Perfect groups built on a Phase-B simple group -/

/-- Schreier's conjecture and at most four factors in every subgroup give Phase A. -/
theorem phaseA_of_count (hOut : SchreierConjecture) (G : Type) [Group G] [Finite G]
    (h : ∀ H : Subgroup G, Nat.card (Factors H) ≤ 4) : IsPhaseA G :=
  text_mmax_phaseA_proved hOut G fun H _ _ => le_trans
    (Nat.card_le_card_of_injective
      (fun E' => (⟨E'.1, E'.2.1⟩ : socleFactors (H ⧸ solvRadical H)))
      fun _ _ e => Subtype.ext (congrArg Subtype.val e :)) (h H)

theorem phaseA_subgroup {G : Type} [Group G] (h : IsPhaseA G) (U : Subgroup G) : IsPhaseA U :=
  fun K => PhaseAAux.outer_of_surjective'
    (K.equivMapOfInjective U.subtype U.subtype_injective).symm.toMonoidHom
    (MulEquiv.surjective _) (h (K.map U.subtype))

/-- A perfect group whose quotient by its radical is a power of a Phase-B simple group has only
the trivial homomorphism into a finite Phase-A group. -/
theorem hom_trivial_of_phaseB {L X : Type} [Group L] [Finite L] [Group X] [Finite X]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) {S : Type} [Group S] [IsSimpleGroup S]
    (hS : IsPhaseB S) {t : ℕ} (e : L ⧸ solvRadical L ≃* (Fin t → S)) (hX : IsPhaseA X)
    (f : L →* X) : f = 1 := by
  by_contra hf
  let g : L →* f.range := f.rangeRestrict
  have hg : Function.Surjective g := f.rangeRestrict_surjective
  let q := QuotientGroup.mk' (solvRadical f.range)
  have hker : solvRadical L ≤ (q.comp g).ker := fun x hx => by
    refine MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr ?_)
    exact solvRadical_map_le g hg (Subgroup.mem_map_of_mem g hx)
  let ψ := QuotientGroup.lift (solvRadical L) (q.comp g) hker
  let φ : (Fin t → S) →* f.range ⧸ solvRadical f.range := ψ.comp e.symm.toMonoidHom
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical f.range) y
    obtain ⟨l, rfl⟩ := hg z
    refine ⟨e (QuotientGroup.mk' _ l), ?_⟩
    change ψ (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    rfl
  have : ∃ j, φ.comp (MonoidHom.mulSingle (fun _ : Fin t => S) j) ≠ 1 := by
    by_contra h
    push Not at h
    have h1 : ∀ x, φ x = 1 := fun x => MonoidHom.mem_ker.mp
      (Subgroup.pi_mem_of_mulSingle_mem (H := φ.ker) x fun j =>
        MonoidHom.mem_ker.mpr (DFunLike.congr_fun (h j) (x j)))
    have h2 : ∀ y : f.range ⧸ solvRadical f.range, y = 1 := fun y => by
      obtain ⟨z, rfl⟩ := hφ y
      exact h1 z
    have h3 : solvRadical f.range = ⊤ := top_le_iff.mp fun z _ =>
      (QuotientGroup.eq_one_iff z).mp (h2 _)
    have h4 : Group.IsSolvable f.range := by
      have h5 := (text_solvRadical_proved f.range).1
      rw [h3] at h5
      exact Group.isSolvable_of_surjective
        (f := (Subgroup.topEquiv : (⊤ : Subgroup f.range) ≃* f.range).toMonoidHom)
        (MulEquiv.surjective _)
    have h6 : ∀ z : f.range, z = 1 := fun z =>
      trivial_of_perfect_solvable (perfect_range hL f) z
    exact hf (MonoidHom.ext fun l => congrArg Subtype.val (h6 (g l)))
  obtain ⟨j, hj⟩ := this
  set θ := φ.comp (MonoidHom.mulSingle (fun _ : Fin t => S) j) with hθ
  have hθinj : Function.Injective θ := by
    refine (MonoidHom.ker_eq_bot_iff θ).mp ?_
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal θ.ker).resolve_right fun h => hj ?_
    exact MonoidHom.ext fun s => MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top s)
  have h1 : IsPhaseA f.range := phaseA_subgroup hX _
  have h2 : IsPhaseA (f.range ⧸ solvRadical f.range) :=
    phaseA_of_surjective q (QuotientGroup.mk'_surjective _) h1
  have h3 : IsPhaseA θ.range := phaseA_subgroup h2 _
  exact hS (phaseA_of_surjective (MonoidHom.ofInjective hθinj).symm.toMonoidHom
    (MulEquiv.surjective _) h3)

/-! ## Unipotent steps -/

section Steps

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]

/-- An element of order prime to `p` which acts trivially on an invariant subspace and on the
quotient acts trivially. -/
theorem trivial_of_sub_quot (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : Representation k G V)
    (W : Submodule k V) (hW : Inv ρ W) (g : G) (h1 : subRep ρ W hW g = 1)
    (h2 : quotRep ρ W hW g = 1) (hco : (orderOf g).Coprime p) : ρ g = 1 := by
  have hfix : ∀ w ∈ W, ρ g w = w := fun w hw => by
    have := congrArg Subtype.val (LinearMap.congr_fun h1 ⟨w, hw⟩)
    rwa [subRep_coe] at this
  have hmod : ∀ x, ρ g x - x ∈ W := fun x => by
    have := LinearMap.congr_fun h2 (Submodule.Quotient.mk x)
    rwa [quotRep_mk, Module.End.one_apply, Submodule.Quotient.eq] at this
  have hpow : ∀ (m : ℕ) (x : V), ρ (g ^ m) x = x + (m : k) • (ρ g x - x) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, map_smul, hfix _ (hmod x),
        Nat.cast_succ, add_smul, one_smul]
      abel
  have hp1 : ρ g ^ p = 1 := by
    rw [← map_pow]
    refine LinearMap.ext fun x => ?_
    rw [hpow, CharP.cast_eq_zero, zero_smul, add_zero]
    rfl
  have hp2 : ρ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  refine orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hco ?_ ?_)
  · exact orderOf_dvd_of_pow_eq_one hp2
  · exact orderOf_dvd_of_pow_eq_one hp1

/-- A normal subgroup all of whose elements of order prime to `p` are trivial lies in `O_p`. -/
theorem le_pCore_of_coprime (p : ℕ) [Fact p.Prime] [Finite G] (N : Subgroup G) [N.Normal]
    (h : ∀ g ∈ N, (orderOf g).Coprime p → g = 1) : N ≤ pCore p G := by
  refine CosetCSP.le_core p N inferInstance ?_
  rintro ⟨n, hn⟩
  obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos n).ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨a, Subtype.ext (h _ (pow_mem hn _) ?_)⟩
  change (orderOf (n ^ p ^ a)).Coprime p
  have hpa : p ^ a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [orderOf_pow_of_dvd hpa (hnm ▸ dvd_mul_right _ _), hnm,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpa)]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm

end Steps

/-- To show that the elements of order prime to `p` of `N` act trivially on all representations
of bounded dimension, it suffices to treat the irreducible ones. -/
theorem coprime_trivial (p : ℕ) [Fact p.Prime] {k G : Type} [Field k] [CharP k p] [Group G]
    (N : Subgroup G) (D : ℕ)
    (hirr : ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
      (ρ : Representation k G V), finrank k V ≤ D → (∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤) →
      ∀ g ∈ N, (orderOf g).Coprime p → ρ g = 1) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), finrank k V = n → n ≤ D →
      ∀ g ∈ N, (orderOf g).Coprime p → ρ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ hn hnD g hg hco
    rcases subsingleton_or_nontrivial V with h | h
    · exact LinearMap.ext fun v => Subsingleton.elim _ _
    by_cases hW : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤
    · exact hirr V ρ (hn ▸ hnD) hW g hg hco
    push Not at hW
    obtain ⟨W, hW, h0, h1⟩ := hW
    have hlt : finrank k W < n := hn ▸ Submodule.finrank_lt h1
    have hpos : 0 < finrank k W :=
      Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.mp h)
    have hsum := Submodule.finrank_quotient_add_finrank W
    refine trivial_of_sub_quot p ρ W hW g ?_ ?_ hco
    · exact ih _ hlt W (subRep ρ W hW) rfl (by omega) g hg hco
    · exact ih _ (by omega) (V ⧸ W) (quotRep ρ W hW) rfl (by omega) g hg hco

/-! ## The radical of an irreducible group -/

section Irreducible

variable {k V L : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Group L] [Finite L]

/-- Abelian normal subgroups are central if `L` cannot permute `24` or fewer points. -/
theorem central_of_abelian (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial V]
    (ρ : Representation k L V) (hρ : Function.Injective ρ)
    (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤) (hdim : finrank k V ≤ 24)
    (hperm : ∀ (X : Type) [Finite X], Nat.card X ≤ 24 → ∀ f : L →* Equiv.Perm X, f = 1)
    (B : Subgroup L) [hBn : B.Normal] (hab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) :
    B ≤ Subgroup.center L := by
  have hp : p.Prime := Fact.out
  have hcard : (Nat.card B : k) ≠ 0 := by
    intro h
    have hdvd := (CharP.cast_eq_zero_iff k p _).mp h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    let P : Subgroup L :=
      { carrier := {b | b ∈ B ∧ b ^ p = 1}
        one_mem' := ⟨one_mem _, one_pow _⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
          rw [Commute.mul_pow (hab a ha.1 b hb.1), ha.2, hb.2, one_mul]⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hPn : P.Normal := ⟨fun b hb g => ⟨hBn.conj_mem b hb.1 g, by
      rw [conj_pow, hb.2, mul_one, mul_inv_cancel]⟩⟩
    have hPp : IsPGroup p P := fun b => ⟨1, Subtype.ext (by
      change (b : L) ^ p ^ 1 = 1
      rw [pow_one]
      exact b.2.2)⟩
    have hxP : (x : L) ∈ P := ⟨x.2, by
      have := congrArg Subtype.val (pow_orderOf_eq_one x)
      rwa [hx] at this⟩
    have h1 := LinearFCAux.normal_pgroup_trivial ρ hirr P hPp _ hxP
    have h2 : (x : L) = 1 := hρ (h1.trans (map_one ρ).symm)
    have : x = 1 := Subtype.ext h2
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  obtain ⟨X, hX, E, f, htop, hEne, hsc, hmove, -, hsum, -⟩ :=
    LinearFCAux.eig_system ρ B hab hcard
  have := Fintype.ofFinite X
  have hX24 : Nat.card X ≤ 24 := by
    have h1 : Nat.card X ≤ ∑ᶠ x, finrank k (E x) := by
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x _ => Submodule.one_le_finrank_iff.mpr (hEne x)
    omega
  have hf := hperm X hX24 f
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [iSup_of_empty] at htop
    exact bot_ne_top htop
  obtain ⟨x0⟩ := hXne
  have hinv : Inv ρ (E x0) := fun g v hv => by
    have := hmove g x0 v hv
    rwa [hf, MonoidHom.one_apply, Equiv.Perm.one_apply] at this
  have htop0 : E x0 = ⊤ := (hirr _ hinv).resolve_left (hEne x0)
  intro b hb
  obtain ⟨c, hc⟩ := hsc x0 b hb
  refine Subgroup.mem_center_iff.mpr fun g => hρ (LinearMap.ext fun v => ?_)
  rw [map_mul, map_mul]
  change ρ g (ρ b v) = ρ b (ρ g v)
  rw [hc v (htop0 ▸ Submodule.mem_top), hc (ρ g v) (htop0 ▸ Submodule.mem_top), map_smul]

/-- In dimension at most `24` the radical is central, if `L` cannot permute `24` points nor act on
elementary abelian groups of rank at most `9`. -/
theorem rad_central_of_small (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial V]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (ρ : Representation k L V)
    (hρ : Function.Injective ρ) (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤)
    (hdim : finrank k V ≤ 24)
    (hperm : ∀ (X : Type) [Finite X], Nat.card X ≤ 24 → ∀ f : L →* Equiv.Perm X, f = 1)
    (haut : ∀ (r : ℕ), r.Prime → ∀ (A : Type) [CommGroup A] [Finite A], (∀ a : A, a ^ r = 1) →
      Nat.card A ≤ r ^ 9 → ∀ f : L →* MulAut A, f = 1) :
    solvRadical L ≤ Subgroup.center L := by
  classical
  by_contra hR
  let q := QuotientGroup.mk' (Subgroup.center L)
  have hRn : ((solvRadical L).map q).Normal :=
    Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  have hRne : (solvRadical L).map q ≠ ⊥ := fun h => hR (by
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h)
  obtain ⟨D, hD, hDR⟩ := exists_minimalNormal_le _ hRn hRne
  have hDs : Group.IsSolvable D := by
    have := (text_solvRadical_proved L).1
    have h1 : Group.IsSolvable ((solvRadical L).map q) :=
      Group.isSolvable_of_surjective (f := q.subgroupMap (solvRadical L))
        (q.subgroupMap_surjective _)
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hDR)
  obtain ⟨hDab, r, hr, hDexp⟩ := minimal_solvable hD hDs
  have : Fact r.Prime := ⟨hr⟩
  have := hD.1
  set M : Subgroup L := D.comap q with hM
  have hMn : M.Normal := inferInstance
  have hcm : ∀ a ∈ M, ∀ b ∈ M, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center L := by
    intro a ha b hb
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change q (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hDab _ ha _ hb]
    group
  have hpm : ∀ m ∈ M, m ^ r ∈ Subgroup.center L := by
    intro m hm
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change q (m ^ r) = 1
    rw [map_pow]
    exact hDexp _ hm
  have toZ : ∀ m : M, (m : L) ∈ Subgroup.center L → m ∈ Subgroup.center M := fun m hm =>
    Subgroup.mem_center_iff.mpr fun a => Subtype.ext (Subgroup.mem_center_iff.mp hm a.1)
  have hAcomm : ∀ x y : M ⧸ Subgroup.center M, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) y
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq.mpr (toZ _ ?_)
    have h := hcm b.1⁻¹ (inv_mem b.2) a.1⁻¹ (inv_mem a.2)
    have e : (((a * b)⁻¹ * (b * a) : M) : L) = b.1⁻¹ * a.1⁻¹ * (b.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ := by
      push_cast
      group
    rw [e]
    exact h
  let comm : CommGroup (M ⧸ Subgroup.center M) :=
    { (inferInstance : Group (M ⧸ Subgroup.center M)) with mul_comm := hAcomm }
  have hAexp : ∀ x : M ⧸ Subgroup.center M, x ^ r = 1 := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (toZ _ (by
      rw [SubmonoidClass.coe_pow]
      exact hpm _ a.2))
  -- coset representatives act linearly independently
  have hAcard : Nat.card (M ⧸ Subgroup.center M) ≤ 24 * 24 := by
    have := Fintype.ofFinite (M ⧸ Subgroup.center M)
    let t : M ⧸ Subgroup.center M → M := Quotient.out
    have ht : ∀ a, QuotientGroup.mk' (Subgroup.center M) (t a) = a := fun a => Quotient.out_eq a
    have hsc : ∀ (a : M ⧸ Subgroup.center M) (x : M), ∃ c : k,
        ρ (x.1 * (t a).1 * x.1⁻¹ * (t a).1⁻¹) = c • (1 : Module.End k V) := fun a x =>
      LinearFCAux.central_scalar ρ hirr _ (hcm _ x.2 _ (t a).2)
    choose χ hχ using hsc
    have scal : ∀ c c' : k, c • (1 : Module.End k V) = c' • 1 → c = c' := by
      intro c c' h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact smul_left_injective k hv (LinearMap.congr_fun h v)
    have hmul : ∀ a x y, χ a (x * y) = χ a x * χ a y := by
      intro a x y
      refine scal _ _ ?_
      have hy := Subgroup.mem_center_iff.mp (hcm _ y.2 _ (t a).2)
      have e : (x * y).1 * (t a).1 * (x * y).1⁻¹ * (t a).1⁻¹ =
          (y.1 * (t a).1 * y.1⁻¹ * (t a).1⁻¹) * (x.1 * (t a).1 * x.1⁻¹ * (t a).1⁻¹) := by
        have h1 := hy x.1
        calc (x * y).1 * (t a).1 * (x * y).1⁻¹ * (t a).1⁻¹
            = (x.1 * (y.1 * (t a).1 * y.1⁻¹ * (t a).1⁻¹)) * (t a).1 * x.1⁻¹ * (t a).1⁻¹ := by
              rw [MulMemClass.coe_mul]
              group
          _ = _ := by
              rw [h1]
              group
      rw [← hχ, e, map_mul, hχ, hχ, smul_mul_smul_comm, one_mul, mul_comm]
    have hone : ∀ a, χ a 1 = 1 := by
      intro a
      refine scal _ _ ?_
      rw [← hχ, one_smul, OneMemClass.coe_one, one_mul, inv_one, mul_one, mul_inv_cancel,
        map_one]
    let χh : M ⧸ Subgroup.center M → (M →* k) := fun a =>
      { toFun := χ a
        map_one' := hone a
        map_mul' := hmul a }
    have hχinj : Function.Injective χh := by
      intro a b hab
      have key : ∀ x : M, x * ((t a)⁻¹ * t b) = ((t a)⁻¹ * t b) * x := by
        intro x
        have h1 : χ a x⁻¹ = χ b x⁻¹ := DFunLike.congr_fun hab x⁻¹
        have h2 := hρ ((hχ a x⁻¹).trans ((congrArg (· • (1 : Module.End k V)) h1).trans
          (hχ b x⁻¹).symm))
        have h3 : x⁻¹ * t a * x * (t a)⁻¹ = x⁻¹ * t b * x * (t b)⁻¹ := by
          refine Subtype.ext ?_
          push_cast
          rw [InvMemClass.coe_inv, inv_inv] at h2
          exact h2
        have h4 : t a * x * (t a)⁻¹ = t b * x * (t b)⁻¹ := by
          have := congrArg (fun z => x * z) h3
          simpa [mul_assoc] using this
        calc x * ((t a)⁻¹ * t b) = (t a)⁻¹ * (t a * x * (t a)⁻¹) * t b := by group
          _ = (t a)⁻¹ * (t b * x * (t b)⁻¹) * t b := by rw [h4]
          _ = ((t a)⁻¹ * t b) * x := by group
      have h : (t a)⁻¹ * t b ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr key
      rw [← ht a, ← ht b]
      exact QuotientGroup.eq.mpr h
    have hunit : ∀ a, ρ (t a).1 ≠ 0 := by
      intro a h
      have h1 : ρ (t a).1⁻¹ * ρ (t a).1 = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [h, mul_zero] at h1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (LinearMap.congr_fun h1 v).symm
    have hli : LinearIndependent k fun a => ρ (t a).1 := by
      refine Fintype.linearIndependent_iff.mpr fun c hc a => ?_
      have hchar : LinearIndependent k (fun a => (χh a : M → k)) :=
        (linearIndependent_monoidHom M k).comp χh hχinj
      have h1 : c a • ρ (t a).1 = 0 := by
        refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => ?_
        have h3 : ∑ a, (c a * φ (ρ (t a).1)) • (χh a : M → k) = 0 := by
          funext x
          have h4 := congrArg (fun z => φ (ρ x.1 * z * ρ x.1⁻¹)) hc
          have h5 : ∀ b, ρ x.1 * ρ (t b).1 * ρ x.1⁻¹ = χ b x • ρ (t b).1 := by
            intro b
            have e : x.1 * (t b).1 * x.1⁻¹ =
                (x.1 * (t b).1 * x.1⁻¹ * (t b).1⁻¹) * (t b).1 := by group
            rw [← map_mul, ← map_mul, e, map_mul, hχ, smul_mul_assoc, one_mul]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h5,
            map_sum, map_smul, mul_zero, zero_mul, map_zero, smul_eq_mul] at h4
          rw [Finset.sum_apply, Pi.zero_apply, ← h4]
          refine Finset.sum_congr rfl fun b _ => ?_
          change c b * φ (ρ (t b).1) * χ b x = c b * (χ b x * φ (ρ (t b).1))
          ring
        rw [map_smul, smul_eq_mul]
        exact Fintype.linearIndependent_iff.mp hchar _ h3 a
      exact (smul_eq_zero.mp h1).resolve_right (hunit a)
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_linearMap, ← Nat.card_eq_fintype_card] at h1
    exact h1.trans (Nat.mul_le_mul hdim hdim)
  have hAr : Nat.card (M ⧸ Subgroup.center M) ≤ r ^ 9 := by
    have hpg : IsPGroup r (M ⧸ Subgroup.center M) := fun x => ⟨1, by rw [pow_one]; exact hAexp x⟩
    obtain ⟨n, hn⟩ := hpg.exists_card_eq
    rw [hn] at hAcard ⊢
    refine Nat.pow_le_pow_right hr.pos ?_
    by_contra h
    have h1 : 2 ^ 10 ≤ r ^ n :=
      (Nat.pow_le_pow_left hr.two_le 10).trans (Nat.pow_le_pow_right hr.pos (by omega))
    omega
  -- `L` acts trivially on the quotient
  have hchar : ∀ e : M ≃* M, (Subgroup.center M).map e.toMonoidHom = Subgroup.center M :=
    fun e => Subgroup.characteristic_iff_map_eq.mp inferInstance e
  let ψ : L →* MulAut (M ⧸ Subgroup.center M) :=
    { toFun := fun g => QuotientGroup.congr _ _ (MulAut.conjNormal g) (hchar _)
      map_one' := MulEquiv.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) x
        change QuotientGroup.mk' _ (MulAut.conjNormal 1 a) = QuotientGroup.mk' _ a
        rw [map_one]
        rfl
      map_mul' := fun g g' => MulEquiv.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center M) x
        change QuotientGroup.mk' _ (MulAut.conjNormal (g * g') a) =
          QuotientGroup.mk' _ (MulAut.conjNormal g (MulAut.conjNormal g' a))
        rw [map_mul]
        rfl }
  have hψ : ψ = 1 := haut r hr (M ⧸ Subgroup.center M) hAexp hAr ψ
  have hZM : (Subgroup.center M).map M.subtype ≤ Subgroup.center L := by
    refine central_of_abelian p ρ hρ hirr hdim hperm _ ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, -, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha b).symm
  have hgm : ∀ (g : L), ∀ m ∈ M, g * m * g⁻¹ * m⁻¹ ∈ Subgroup.center L := by
    intro g m hm
    have h1 : ψ g (QuotientGroup.mk' _ ⟨m, hm⟩) = QuotientGroup.mk' _ ⟨m, hm⟩ := by
      rw [hψ]
      rfl
    change QuotientGroup.mk' _ (MulAut.conjNormal g ⟨m, hm⟩) = QuotientGroup.mk' _ ⟨m, hm⟩ at h1
    have h2 := QuotientGroup.eq.mp h1.symm
    refine hZM ⟨_, h2, ?_⟩
    change m⁻¹ * (MulAut.conjNormal g (⟨m, hm⟩ : M) : L) = g * m * g⁻¹ * m⁻¹
    rw [MulAut.conjNormal_apply]
    change m⁻¹ * (g * m * g⁻¹) = g * m * g⁻¹ * m⁻¹
    have h3 : m⁻¹ * (g * m * g⁻¹) ∈ Subgroup.center L := by
      refine hZM ⟨_, h2, ?_⟩
      change m⁻¹ * (MulAut.conjNormal g (⟨m, hm⟩ : M) : L) = m⁻¹ * (g * m * g⁻¹)
      rw [MulAut.conjNormal_apply]
    have h4 := Subgroup.mem_center_iff.mp h3 m
    calc m⁻¹ * (g * m * g⁻¹) = (m * (m⁻¹ * (g * m * g⁻¹))) * m⁻¹ := by
          rw [h4]
          group
      _ = g * m * g⁻¹ * m⁻¹ := by group
  have hMZ : M ≤ Subgroup.center L := by
    intro m hm
    let : CommGroup (Subgroup.center L) :=
      { (inferInstance : Group (Subgroup.center L)) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
    let μ : L →* Subgroup.center L := MonoidHom.mk' (fun g => ⟨_, hgm g m hm⟩) fun g g' => by
      refine Subtype.ext ?_
      change g * g' * m * (g * g')⁻¹ * m⁻¹ =
        (g * m * g⁻¹ * m⁻¹) * (g' * m * g'⁻¹ * m⁻¹)
      have h1 := Subgroup.mem_center_iff.mp (hgm g' m hm)
      calc g * g' * m * (g * g')⁻¹ * m⁻¹
          = (g * (g' * m * g'⁻¹ * m⁻¹)) * m * g⁻¹ * m⁻¹ := by group
        _ = (g' * m * g'⁻¹ * m⁻¹) * (g * m * g⁻¹ * m⁻¹) := by
            rw [h1]
            group
        _ = (g * m * g⁻¹ * m⁻¹) * (g' * m * g'⁻¹ * m⁻¹) := (h1 _).symm
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    have h1 := congrArg Subtype.val (hom_comm_trivial hL μ g)
    change g * m * g⁻¹ * m⁻¹ = 1 at h1
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  apply hD.2.1
  refine (Subgroup.eq_bot_iff_forall _).mpr fun d hd => ?_
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) d
  exact (QuotientGroup.eq_one_iff m).mpr (hMZ hd)

/-- In dimension at most `3`, or at most `4` in characteristic `2`, the radical of an irreducible
perfect group is central. -/
theorem rad_central_of_tiny (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial V]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (ρ : Representation k L V)
    (hρ : Function.Injective ρ) (hirr : ∀ W, Inv ρ W → W = ⊥ ∨ W = ⊤)
    (hdim : finrank k V ≤ 3 ∨ (p = 2 ∧ finrank k V ≤ 4)) :
    solvRadical L ≤ Subgroup.center L := by
  by_contra hR
  obtain ⟨R0, ⟨hn, hle, hnc⟩, hmin⟩ := (wellFounded_lt (α := Subgroup L)).has_min
    {B | B.Normal ∧ B ≤ solvRadical L ∧ ¬ B ≤ Subgroup.center L}
    ⟨solvRadical L, inferInstance, le_rfl, hR⟩
  have hs : Group.IsSolvable R0 := by
    have := (text_solvRadical_proved L).1
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  have hder : ⁅R0, R0⁆ ≤ Subgroup.center L := by
    by_contra h
    have hlt : ⁅R0, R0⁆ < R0 := by
      refine lt_of_le_of_ne (Subgroup.commutator_le_self R0) fun e => hnc ?_
      rw [eq_bot_of_perfect_solvable e]
      exact bot_le
    exact hmin _ ⟨inferInstance, (Subgroup.commutator_le_self R0).trans hle, h⟩ hlt
  have hnil : Group.IsNilpotent R0 := by
    have hc : ∀ x y : R0 ⧸ Subgroup.center R0, x * y = y * x := by
      intro x y
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center R0) x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center R0) y
      rw [← map_mul, ← map_mul]
      refine QuotientGroup.eq.mpr (Subgroup.mem_center_iff.mpr fun z => Subtype.ext ?_)
      have h : b.1⁻¹ * a.1⁻¹ * (b.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ ∈ Subgroup.center L :=
        hder (Subgroup.commutator_mem_commutator (inv_mem b.2) (inv_mem a.2))
      have e : (((a * b)⁻¹ * (b * a) : R0) : L) =
          b.1⁻¹ * a.1⁻¹ * (b.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ := by
        push_cast
        group
      change z.1 * (((a * b)⁻¹ * (b * a) : R0) : L) = (((a * b)⁻¹ * (b * a) : R0) : L) * z.1
      rw [e]
      exact Subgroup.mem_center_iff.mp h z.1
    let : CommGroup (R0 ⧸ Subgroup.center R0) :=
      { (inferInstance : Group (R0 ⧸ Subgroup.center R0)) with mul_comm := hc }
    exact Group.of_quotient_center_nilpotent inferInstance
  have syl : ∀ (r : ℕ) [Fact r.Prime] (P : Sylow r R0),
      (P : Subgroup R0).map R0.subtype ≤ Subgroup.center L := by
    intro r _ P
    have hall : ∀ (q : ℕ) (_ : Fact q.Prime) (Q : Sylow q R0), (Q : Subgroup R0).Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := R0)).out 1 4).mp hnil
    have hPn : (P : Subgroup R0).Normal := hall r inferInstance P
    have := Sylow.characteristic_of_normal P hPn
    set Q : Subgroup L := (P : Subgroup R0).map R0.subtype with hQ
    have hQn : Q.Normal := inferInstance
    have hQp : IsPGroup r Q := P.isPGroup'.map _
    intro a ha
    by_cases hrp : r = p
    · subst hrp
      have h1 := LinearFCAux.normal_pgroup_trivial ρ hirr Q hQp a ha
      rw [hρ (h1.trans (map_one ρ).symm)]
      exact one_mem _
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    have hr : r.Prime := Fact.out
    have h4 : finrank k V ≤ 4 := by omega
    have hcond : ∀ m, 1 ≤ m → r ^ m ≤ finrank k V → m = 1 ∧ r ≤ 3 := by
      intro m hm hrm
      have h2r := hr.two_le
      have hrle : r ≤ r ^ m := Nat.le_self_pow (by omega) r
      rcases hdim with h | ⟨hp2, h⟩
      · refine ⟨?_, by omega⟩
        by_contra hm1
        have : 2 ^ 2 ≤ r ^ m := le_trans (Nat.pow_le_pow_left h2r 2)
          (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      · have hr3 : 3 ≤ r := by omega
        refine ⟨?_, ?_⟩
        · by_contra hm1
          have : 3 ^ 2 ≤ r ^ m := le_trans (Nat.pow_le_pow_left hr3 2)
            (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        · have : r ≠ 4 := fun h => by
            rw [h] at hr
            exact absurd hr (by decide)
          omega
    have h1 := LinearFCAux.tiny' hL hrp h4 hcond ρ Q hQp g a ha
    exact commutatorElement_eq_one_iff_mul_comm.mp (hρ (h1.trans (map_one ρ).symm))
  apply hnc
  have hidx : ((Subgroup.center L).subgroupOf R0).index = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun r hr h => ?_
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨P⟩ : Nonempty (Sylow r R0) := inferInstance
    have hle' : (P : Subgroup R0) ≤ (Subgroup.center L).subgroupOf R0 := fun x hx =>
      syl r P (Subgroup.mem_map_of_mem R0.subtype hx)
    exact P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hle'))
  exact Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp hidx)

end Irreducible

/-! ## Permuted factors -/

/-- Blocks of size `2` or `3`, at most nine points in all copies, transitively permuted on at
least five points, give a solvable permutation group. -/
theorem solvable_of_blocks {H ι : Type} [Group H] [Finite ι] [DecidableEq ι]
    (π : H →* Equiv.Perm ι) (htr : ∀ i j, ∃ h, π h i = j) (h5 : 5 ≤ Nat.card ι)
    (Λ : Finset ι) (hk2 : 2 ≤ Λ.card) (hk3 : Λ.card ≤ 3) (O : Finset (Finset ι))
    (hO : ∀ M, M ∈ O ↔ ∃ h, Λ.image (π h) = M) (hOk : O.card * Λ.card ≤ 9) :
    Group.IsSolvable π.range := by
  classical
  have := Fintype.ofFinite ι
  have hmul : ∀ (h h' : H) (M : Finset ι), (M.image (π h')).image (π h) = M.image (π (h * h')) :=
    fun h h' M => by
      rw [Finset.image_image, map_mul]
      rfl
  have hstab : ∀ h, ∀ M ∈ O, M.image (π h) ∈ O := by
    intro h M hM
    obtain ⟨h', rfl⟩ := (hO M).mp hM
    exact (hO _).mpr ⟨h * h', (hmul h h' Λ).symm⟩
  have hcardM : ∀ M ∈ O, M.card = Λ.card := by
    intro M hM
    obtain ⟨h, rfl⟩ := (hO M).mp hM
    exact Finset.card_image_of_injective _ (π h).injective
  set δ : ι → ℕ := fun i => (O.filter fun M => i ∈ M).card with hδ
  have hle : ∀ i j, δ i ≤ δ j := by
    intro i j
    obtain ⟨h, rfl⟩ := htr i j
    refine Finset.card_le_card_of_injOn (fun M => M.image (π h)) (fun M hM => ?_)
      fun M _ M' _ e => Finset.image_injective (π h).injective e
    rw [Finset.coe_filter] at hM ⊢
    exact ⟨hstab h M hM.1, Finset.mem_image_of_mem _ hM.2⟩
  have hsum : ∑ i, δ i = O.card * Λ.card := by
    simp only [hδ, Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [← Finset.card_filter, Finset.filter_univ_mem, hcardM M hM]
  have hΛ : Λ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hΛ
  have h1 : 1 ≤ δ i0 := Finset.card_pos.mpr ⟨Λ, Finset.mem_filter.mpr
    ⟨(hO _).mpr ⟨1, by rw [map_one]; exact Finset.image_id⟩, hi0⟩⟩
  have hconst : ∀ i, δ i = δ i0 := fun i => le_antisymm (hle _ _) (hle _ _)
  have hprod : Nat.card ι * δ i0 = O.card * Λ.card := by
    rw [← hsum, Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card]
  have hδ1 : δ i0 = 1 := by
    by_contra h
    have h2 : 5 * 2 ≤ Nat.card ι * δ i0 := Nat.mul_le_mul h5 (by omega)
    omega
  have hex : ∀ i, ∃ M, O.filter (fun M => i ∈ M) = {M} := fun i =>
    Finset.card_eq_one.mp ((hconst i).trans hδ1)
  choose b hb using hex
  have hbmem : ∀ i, b i ∈ O ∧ i ∈ b i := fun i => by
    have : b i ∈ O.filter (fun M => i ∈ M) := by rw [hb i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp this
  have huniq : ∀ i, ∀ M ∈ O, i ∈ M → b i = M := fun i M hM hi => by
    have : M ∈ O.filter (fun M => i ∈ M) := Finset.mem_filter.mpr ⟨hM, hi⟩
    rw [hb i, Finset.mem_singleton] at this
    exact this.symm
  have hbact : ∀ h i, b (π h i) = (b i).image (π h) := fun h i =>
    huniq _ _ (hstab h _ (hbmem i).1) (Finset.mem_image_of_mem _ (hbmem i).2)
  have hOle : O.card ≤ 4 := by
    by_contra h
    have h2 : 5 * 2 ≤ O.card * Λ.card := Nat.mul_le_mul (by omega) hk2
    omega
  set D := derivedLimit π.range with hD
  have hDperf : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ := perfect_type (derivedLimit_perfect _)
  let f : D →* Equiv.Perm ι := π.range.subtype.comp D.subtype
  have hf : ∀ (d : D), ∃ h, π h = f d := fun d => d.1.2
  have hinv : ∀ (d : D) x y, (Setoid.ker b) x y → (Setoid.ker b) (f d x) (f d y) := by
    intro d x y hxy
    obtain ⟨h, e⟩ := hf d
    change b (f d x) = b (f d y)
    rw [← e, hbact, hbact, show b x = b y from hxy]
  have hquot : ∀ (d : D) x, b (f d x) = b x := by
    intro d x
    have hc : Nat.card (Quotient (Setoid.ker b)) ≤ 4 := by
      let m : Quotient (Setoid.ker b) → O :=
        Quotient.lift (fun i => (⟨b i, (hbmem i).1⟩ : O)) fun x y h => Subtype.ext h
      have hm : Function.Injective m := by
        intro u v
        induction u using Quotient.inductionOn
        induction v using Quotient.inductionOn
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
      have h2 := Nat.card_le_card_of_injective m hm
      rw [Nat.card_eq_finsetCard] at h2
      omega
    have h2 := perm_four hc hDperf (quotAct f (Setoid.ker b) hinv) d
    have h3 := DFunLike.congr_fun h2 (Quotient.mk _ x)
    rw [quotAct_mk] at h3
    exact Quotient.exact h3
  have htriv : ∀ (d : D) x, f d x = x := by
    intro d x
    have h1 : ∀ (g : D) y, b y = b x → b (f g y) = b x := fun g y hy => (hquot g y).trans hy
    have hc : Nat.card {y // b y = b x} ≤ 4 := by
      let m : {y // b y = b x} → b x := fun y => ⟨y.1, by
        have h := (hbmem y.1).2
        rwa [y.2] at h⟩
      have hm : Function.Injective m := fun u v h =>
        Subtype.ext (congrArg (fun z : b x => z.1) h)
      have h2 := Nat.card_le_card_of_injective m hm
      rw [Nat.card_eq_finsetCard, hcardM _ (hbmem x).1] at h2
      omega
    have h2 := perm_four hc hDperf (subAct f (fun y => b y = b x) h1) d
    have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 ⟨x, rfl⟩)
    rwa [subAct_val] at h3
  have hbot : D = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun d hd =>
    Subtype.ext (Equiv.ext fun x => htriv ⟨d, hd⟩ x)
  obtain ⟨n, hn⟩ := exists_derivedLimit_eq π.range
  exact ⟨⟨n, hn.symm.trans hbot⟩⟩

section Simple

variable {k V L : Type} [Field k] [AddCommGroup V] [Module k V] [Group L]

/-- A minimal non-zero invariant subspace. -/
def Min (ρ : Representation k L V) (W : Submodule k V) : Prop :=
  Inv ρ W ∧ W ≠ ⊥ ∧ ∀ U ≤ W, Inv ρ U → U = ⊥ ∨ U = W

theorem inv_sup {ρ : Representation k L V} {A B : Submodule k V} (hA : Inv ρ A)
    (hB : Inv ρ B) : Inv ρ (A ⊔ B) := by
  intro g w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add]
  exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)

theorem inv_inf {ρ : Representation k L V} {A B : Submodule k V} (hA : Inv ρ A)
    (hB : Inv ρ B) : Inv ρ (A ⊓ B) := fun g w hw => ⟨hA g w hw.1, hB g w hw.2⟩

theorem exists_min [FiniteDimensional k V] (ρ : Representation k L V) (X : Submodule k V)
    (hX : Inv ρ X) (h0 : X ≠ ⊥) : ∃ W ≤ X, Min ρ W := by
  obtain ⟨W, ⟨hW, hW0, hWX⟩, hmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {W | Inv ρ W ∧ W ≠ ⊥ ∧ W ≤ X} ⟨X, hX, h0, le_rfl⟩
  refine ⟨W, hWX, hW, hW0, fun U hU hUi => ?_⟩
  by_contra h
  rw [not_or] at h
  exact hmin U ⟨hUi, h.1, hU.trans hWX⟩ (lt_of_le_of_ne hU h.2)

/-- A minimal invariant subspace inside `Wa ⊔ Y`, but not inside `Y`, has the same pointwise
stabilisers as the minimal invariant subspace `Wa`. -/
theorem same_support (ρ : Representation k L V) {W Wa Y : Submodule k V} (hW : Min ρ W)
    (hWa : Min ρ Wa) (hY : Inv ρ Y) (hle : W ≤ Wa ⊔ Y) (hnot : ¬ W ≤ Y) (a : L) :
    (∀ w ∈ W, ρ a w = w) ↔ ∀ w ∈ Wa, ρ a w = w := by
  have h1 : W ⊓ Y = ⊥ := (hW.2.2 _ inf_le_left (inv_inf hW.1 hY)).resolve_right fun e =>
    hnot (e ▸ inf_le_right)
  have h2 : Wa ⊓ Y = ⊥ := (hWa.2.2 _ inf_le_left (inv_inf hWa.1 hY)).resolve_right fun e =>
    hnot (hle.trans (sup_le (e ▸ inf_le_right) le_rfl))
  have h3 : Wa ≤ W ⊔ Y := by
    have h4 : Wa ⊓ (W ⊔ Y) = Wa := by
      refine (hWa.2.2 _ inf_le_left (inv_inf hWa.1 (inv_sup hW.1 hY))).resolve_left fun h => ?_
      obtain ⟨w, hw, hwY⟩ := Set.not_subset.mp hnot
      obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (hle hw)
      have hx' : x ∈ W ⊔ Y := by
        have : x = w - y := by rw [← e, add_sub_cancel_right]
        rw [this]
        exact sub_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hy)
      have : x ∈ Wa ⊓ (W ⊔ Y) := ⟨hx, hx'⟩
      rw [h, Submodule.mem_bot] at this
      rw [this, zero_add] at e
      exact hwY (e ▸ hy)
    exact h4 ▸ inf_le_right
  have key : ∀ A B : Submodule k V, Inv ρ A → A ⊓ Y = ⊥ → A ≤ B ⊔ Y →
      (∀ w ∈ B, ρ a w = w) → ∀ w ∈ A, ρ a w = w := by
    intro A B hA hAY hAB hB w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hAB hw)
    have e : ρ a (x + y) - (x + y) = ρ a y - y := by
      rw [map_add, hB x hx]
      abel
    have : ρ a (x + y) - (x + y) ∈ A ⊓ Y :=
      ⟨sub_mem (hA a _ hw) hw, e ▸ sub_mem (hY a y hy) hy⟩
    rw [hAY, Submodule.mem_bot, sub_eq_zero] at this
    exact this
  exact ⟨key Wa W hWa.1 h2 h3, key W Wa hW.1 h1 hle⟩

theorem exists_same_support {ι : Type} [DecidableEq ι] (ρ : Representation k L V)
    (Wf : ι → Submodule k V) (F : Finset ι) (hF : ∀ j ∈ F, Min ρ (Wf j)) {W : Submodule k V}
    (hW : Min ρ W) (hle : W ≤ ⨆ j ∈ F, Wf j) :
    ∃ j ∈ F, ∀ a : L, (∀ w ∈ W, ρ a w = w) ↔ ∀ w ∈ Wf j, ρ a w = w := by
  induction F using Finset.induction with
  | empty =>
    exact absurd (le_bot_iff.mp (by simpa using hle)) hW.2.1
  | insert j F hj ih =>
    rw [Finset.iSup_insert] at hle
    have hF' : ∀ i ∈ F, Min ρ (Wf i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    by_cases h : W ≤ ⨆ i ∈ F, Wf i
    · obtain ⟨i, hi, e⟩ := ih hF' h
      exact ⟨i, Finset.mem_insert_of_mem hi, e⟩
    · have hY : Inv ρ (⨆ i ∈ F, Wf i) := by
        intro g w hw
        have : (⨆ i ∈ F, Wf i) ≤ (⨆ i ∈ F, Wf i).comap (ρ g) :=
          iSup₂_le fun i hi v hv =>
            le_iSup₂ (f := fun i (_ : i ∈ F) => Wf i) i hi ((hF' i hi).1 g v hv)
        exact this hw
      exact ⟨j, Finset.mem_insert_self _ _, fun a =>
        same_support ρ hW (hF j (Finset.mem_insert_self _ _)) hY hle h a⟩

end Simple

/-- A semilinear injection does not lower the dimension. -/
theorem finrank_le_of_semilinear {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (σ : k ≃+* k) (s : V → V) (hadd : ∀ x y, s (x + y) = s x + s y)
    (hsm : ∀ (a : k) x, s (a • x) = σ a • s x) (hinj : Function.Injective s)
    (A B : Submodule k V) (h : ∀ a ∈ A, s a ∈ B) : finrank k A ≤ finrank k B := by
  have h0 : s 0 = 0 := by
    have := hsm 0 0
    rwa [zero_smul, map_zero, zero_smul] at this
  let φ : V →+ V := { toFun := s, map_zero' := h0, map_add' := hadd }
  let b := Module.finBasis k A
  let c : Fin (finrank k A) → B := fun i => ⟨s (b i).1, h _ (b i).2⟩
  have hc : LinearIndependent k c := by
    refine Fintype.linearIndependent_iff.mpr fun d hd i => ?_
    have h1 : ∑ i, d i • s (b i).1 = 0 := by
      have := congrArg Subtype.val hd
      simpa [c] using this
    have h2 : s (∑ i, σ.symm (d i) • (b i).1) = s 0 := by
      change φ (∑ i, σ.symm (d i) • (b i).1) = _
      rw [map_sum, h0, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      change s _ = _
      rw [hsm, σ.apply_symm_apply]
    have h3 : ∑ i, σ.symm (d i) • b i = 0 := Subtype.ext (by simpa using hinj h2)
    have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h3 i
    simpa using congrArg σ h4
  have := hc.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-- If the lifts of the factors generate `L`, each of them is normal. -/
theorem lift_normal {L : Type} [Group L] [Finite L]
    (hgen : ⨆ i : Factors L, FactorAux.lift i = ⊤) (i : Factors L) :
    (FactorAux.lift i).Normal := by
  have h1 : (⊤ : Subgroup L) ≤ Subgroup.normalizer (FactorAux.lift i : Set L) := by
    refine hgen ▸ iSup_le fun j b hb => ?_
    refine Subgroup.mem_normalizer_iff.mpr fun a => ?_
    by_cases hij : i = j
    · subst hij
      exact ⟨fun ha => mul_mem (mul_mem hb ha) (inv_mem hb), fun ha => by
        have := mul_mem (mul_mem (inv_mem hb) ha) hb
        simpa [mul_assoc] using this⟩
    · have hP := CosetCSP.pair_lifts L i j hij
      refine ⟨fun ha => hP.normJ b hb a ha, fun ha => ?_⟩
      have := hP.normJ b⁻¹ (inv_mem hb) _ ha
      simpa [mul_assoc] using this
  exact Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp h1)

/-- **The transitive case.** -/
theorem rad_trivial_of_orbit (p : ℕ) [Fact p.Prime] {k L H : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Group L] [Finite L] [Group H]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤)
    (hgen : ⨆ i : Factors L, FactorAux.lift i = ⊤) (hFC : FactorCommutativity L (pCore p L))
    (c : H → L ≃* L) (π : H →* Equiv.Perm (Factors L))
    (hπ : ∀ h i, (FactorAux.lift i).map (c h).toMonoidHom = FactorAux.lift (π h i))
    (htr : ∀ i j, ∃ h, π h i = j) (h5 : 5 ≤ Nat.card (Factors L))
    (hns : ¬ Group.IsSolvable π.range) (d : ℕ) (hd : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24)) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k L V) (s : H → V → V),
      (∀ h, ∃ σ : k ≃+* k, (∀ x y, s h (x + y) = s h x + s h y) ∧
        ∀ (a : k) x, s h (a • x) = σ a • s h x) →
      (∀ h, Function.Injective (s h)) → (∀ h l v, s h (ρ l v) = ρ (c h l) (s h v)) →
      finrank k V = n → n ≤ d → ∀ g ∈ ⁅(⊤ : Subgroup L), solvRadical L⁆,
      (orderOf g).Coprime p → ρ g = 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ s hs hinj heq hn hnd g hg hco
    rcases subsingleton_or_nontrivial V with h | h
    · exact LinearMap.ext fun v => Subsingleton.elim _ _
    have hd24 : d ≤ 24 := by omega
    -- images of invariant subspaces
    have img : ∀ (h : H) (W : Submodule k V), Min ρ W → ∃ T : Submodule k V, Min ρ T ∧
        (∀ v, v ∈ T ↔ ∃ w ∈ W, s h w = v) := by
      intro h W hW
      obtain ⟨σ, hadd, hsm⟩ := hs h
      have h0 : s h 0 = 0 := by
        have := hsm 0 0
        rwa [zero_smul, map_zero, zero_smul] at this
      let T : Submodule k V :=
        { carrier := {v | ∃ w ∈ W, s h w = v}
          zero_mem' := ⟨0, zero_mem _, h0⟩
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, add_mem hx hy, hadd x y⟩
          smul_mem' := by
            rintro a _ ⟨x, hx, rfl⟩
            exact ⟨σ.symm a • x, W.smul_mem _ hx, by rw [hsm, σ.apply_symm_apply]⟩ }
      have hTi : Inv ρ T := by
        rintro l _ ⟨w, hw, rfl⟩
        refine ⟨ρ ((c h).symm l) w, hW.1 _ w hw, ?_⟩
        rw [heq, (c h).apply_symm_apply]
      refine ⟨T, ⟨hTi, fun e => hW.2.1 ?_, fun U hU hUi => ?_⟩, fun _ => Iff.rfl⟩
      · refine (Submodule.eq_bot_iff _).mpr fun w hw => hinj h ?_
        have : s h w ∈ T := ⟨w, hw, rfl⟩
        rw [e, Submodule.mem_bot] at this
        rw [this, h0]
      let P : Submodule k V :=
        { carrier := {w | w ∈ W ∧ s h w ∈ U}
          zero_mem' := ⟨zero_mem _, by rw [h0]; exact zero_mem _⟩
          add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by
            rw [hadd]
            exact add_mem hx.2 hy.2⟩
          smul_mem' := fun a x hx => ⟨W.smul_mem _ hx.1, by
            rw [hsm]
            exact U.smul_mem _ hx.2⟩ }
      have hPi : Inv ρ P := fun l w hw => ⟨hW.1 _ w hw.1, by
        rw [heq]
        exact hUi _ _ hw.2⟩
      rcases hW.2.2 P (fun _ hw => hw.1) hPi with hP | hP
      · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun u hu => ?_)
        obtain ⟨w, hw, rfl⟩ := hU hu
        have : w ∈ P := ⟨hw, hu⟩
        rw [hP, Submodule.mem_bot] at this
        rw [this, h0]
      · refine Or.inr (le_antisymm hU ?_)
        rintro _ ⟨w, hw, rfl⟩
        have : w ∈ P := by rw [hP]; exact hw
        exact this.2
    set S : Submodule k V := sSup {W | Min ρ W} with hS
    have hSi : Inv ρ S := by
      intro l w hw
      have : S ≤ S.comap (ρ l) := sSup_le fun W hW v hv => le_sSup (s := {W | Min ρ W}) hW
        (hW.1 l v hv)
      exact this hw
    have hS0 : S ≠ ⊥ := by
      obtain ⟨W, -, hW⟩ := exists_min ρ ⊤ (fun _ _ _ => trivial) top_ne_bot
      exact fun e => hW.2.1 (le_bot_iff.mp (e ▸ le_sSup (s := {W | Min ρ W}) hW))
    by_cases hStop : S = ⊤
    · -- the semisimple case
      suffices ∀ W, Min ρ W → ∀ w ∈ W, ρ g w = w by
        refine LinearMap.ext fun v => ?_
        have h1 : S ≤ LinearMap.ker (ρ g - LinearMap.id) := sSup_le fun W hW w hw =>
          LinearMap.mem_ker.mpr (sub_eq_zero.mpr (this W hW w hw))
        have h2 := h1 (hStop ▸ Submodule.mem_top : v ∈ S)
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp h2)
      intro W hW
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.2.1
      let τ : Representation k L W := subRep ρ W hW.1
      have hτ : ∀ (l : L) (w : W), (τ l w : V) = ρ l w := fun l w => subRep_coe ρ W hW.1 l w
      have hτirr : ∀ U : Submodule k W, (∀ l, ∀ u ∈ U, τ l u ∈ U) → U = ⊥ ∨ U = ⊤ := by
        intro U hU
        have h1 : Inv ρ (U.map W.subtype) := by
          rintro l _ ⟨u, hu, rfl⟩
          exact ⟨τ l u, hU l u hu, hτ l u⟩
        rcases hW.2.2 _ (Submodule.map_subtype_le W U) h1 with h2 | h2
        · exact Or.inl (Submodule.map_injective_of_injective W.injective_subtype
            (h2.trans (Submodule.map_bot _).symm))
        · exact Or.inr (Submodule.map_injective_of_injective W.injective_subtype
            (h2.trans (Submodule.map_subtype_top W).symm))
      suffices τ g = 1 by
        intro w hw
        have h1 := congrArg Subtype.val (LinearMap.congr_fun this ⟨w, hw⟩)
        rwa [hτ] at h1
      by_contra hg1
      have hnormal := lift_normal hgen
      -- the factors active on a subspace
      have := Fintype.ofFinite (Factors L)
      let act : Submodule k V → Finset (Factors L) := fun X =>
        Finset.univ.filter fun i => ∃ a ∈ FactorAux.lift i, ∃ x ∈ X, ρ a x ≠ x
      have hact : ∀ X i, i ∈ act X ↔ ∃ a ∈ FactorAux.lift i, ∃ x ∈ X, ρ a x ≠ x := by
        intro X i
        simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = act W := ⟨_, rfl⟩
      have hlift : ∀ i ∉ Λ, ∀ a ∈ FactorAux.lift i, τ a = 1 := by
        intro i hi a ha
        refine LinearMap.ext fun w => Subtype.ext ?_
        rw [hτ]
        by_contra h
        exact hi (hΛ ▸ (hact W i).mpr ⟨a, ha, w.1, w.2, h⟩)
      have hΛne : Λ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h1 : (⊤ : Subgroup L) ≤ MonoidHom.ker τ := hgen ▸ iSup_le fun i a ha =>
          MonoidHom.mem_ker.mpr (hlift i (by rw [h]; simp) a ha)
        exact hg1 (MonoidHom.mem_ker.mp (h1 (Subgroup.mem_top g)))
      -- the dimension bound from the commuting factors
      have htensor : 2 ^ Λ.card ≤ finrank k W := by
        refine TensorBoundAux.two_pow_le_finrank (k := k) Λ W
          (fun i => τ '' (FactorAux.lift i : Set L)) ?_ ?_ ?_
        · rintro i - j - hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          have h1 : ⁅a, b⁆ ∈ pCore p L :=
            hFC i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e))
              (Subgroup.commutator_mem_commutator ha hb)
          have := BlockAux.pCore_normal' (G := L) p
          have h2 := LinearFCAux.normal_pgroup_trivial τ hτirr (pCore p L)
            (BlockAux.pCore_isPGroup p) _ h1
          have e : a * b = ⁅a, b⁆ * (b * a) := by
            rw [commutatorElement_def]
            group
          rw [← map_mul, ← map_mul, e, map_mul, h2, one_mul]
        · intro i hi
          by_contra h
          push Not at h
          have h1 : ⁅FactorAux.lift i, FactorAux.lift i⁆ ≤ MonoidHom.ker τ := by
            refine Subgroup.commutator_le.mpr fun a ha b hb => MonoidHom.mem_ker.mpr ?_
            have h2 := h (τ a) ⟨a, ha, rfl⟩ (τ b) ⟨b, hb, rfl⟩
            have e : ⁅a, b⁆ * (b * a) = a * b := by
              rw [commutatorElement_def]
              group
            have h3 : τ ⁅a, b⁆ * τ (b * a) = τ (b * a) := by
              rw [← map_mul, e, map_mul, map_mul, h2]
            have h4 : τ (b * a) * τ (b * a)⁻¹ = 1 := by
              rw [← map_mul, mul_inv_cancel, map_one]
            have h5 := congrArg (· * τ (b * a)⁻¹) h3
            simp only [mul_assoc, h4, mul_one] at h5
            exact h5
          rw [lift_perfect] at h1
          rw [hΛ, hact] at hi
          obtain ⟨a, ha, x, hx, hax⟩ := hi
          have h2 := congrArg Subtype.val
            (LinearMap.congr_fun (MonoidHom.mem_ker.mp (h1 ha)) ⟨x, hx⟩)
          rw [hτ] at h2
          exact hax h2
        · intro U hU
          refine hτirr U fun l => ?_
          let K : Subgroup L :=
            { carrier := {l | (∀ u ∈ U, τ l u ∈ U) ∧ ∀ u ∈ U, τ l⁻¹ u ∈ U}
              one_mem' := ⟨fun u hu => by rwa [map_one], fun u hu => by rwa [inv_one, map_one]⟩
              mul_mem' := fun {a b} ha hb => ⟨fun u hu => by
                  rw [map_mul]
                  exact ha.1 _ (hb.1 u hu), fun u hu => by
                  rw [mul_inv_rev, map_mul]
                  exact hb.2 _ (ha.2 u hu)⟩
              inv_mem' := fun {a} ha => ⟨ha.2, fun u hu => by
                rw [inv_inv]
                exact ha.1 u hu⟩ }
          have hK : (⊤ : Subgroup L) ≤ K := by
            refine hgen ▸ iSup_le fun i a ha => ?_
            by_cases hi : i ∈ Λ
            · exact ⟨fun u hu => hU i hi _ ⟨a, ha, rfl⟩ u hu,
                fun u hu => hU i hi _ ⟨a⁻¹, inv_mem ha, rfl⟩ u hu⟩
            · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
              · rwa [hlift i hi a ha]
              · rwa [hlift i hi _ (inv_mem ha)]
          exact (hK (Subgroup.mem_top l)).1
      have hWV : finrank k W ≤ d := (Submodule.finrank_le W).trans (hn ▸ hnd)
      -- the orbit of the active set
      obtain ⟨O, hO⟩ : ∃ O : Finset (Finset (Factors L)),
          ∀ M, M ∈ O ↔ ∃ h, Λ.image (π h) = M :=
        ⟨(Set.toFinite {M : Finset (Factors L) | ∃ h, Λ.image (π h) = M}).toFinset,
          fun M => by simp⟩
      have translate : ∀ M, ∃ T : Submodule k V,
          M ∈ O → Min ρ T ∧ act T = M ∧ finrank k W ≤ finrank k T := by
        intro M
        by_cases hM : M ∈ O
        swap
        · exact ⟨⊥, fun h => absurd h hM⟩
        obtain ⟨h, rfl⟩ := (hO M).mp hM
        obtain ⟨T, hT, hmem⟩ := img h W hW
        refine ⟨T, fun _ => ⟨hT, ?_, ?_⟩⟩
        swap
        · obtain ⟨σ, hadd, hsm⟩ := hs h
          exact finrank_le_of_semilinear σ (s h) hadd hsm (hinj h) W T fun w hw =>
            (hmem _).mpr ⟨w, hw, rfl⟩
        ext j
        obtain ⟨i, rfl⟩ : ∃ i, π h i = j := ⟨(π h).symm j, (π h).apply_symm_apply j⟩
        rw [(π h).injective.mem_finset_image, hΛ, hact, hact]
        constructor
        · rintro ⟨a, ha, x, hx, hax⟩
          rw [← hπ] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          obtain ⟨w, hw, rfl⟩ := (hmem x).mp hx
          refine ⟨b, hb, w, hw, fun e => hax ?_⟩
          change ρ (c h b) (s h w) = s h w
          rw [← heq, e]
        · rintro ⟨a, ha, w, hw, haw⟩
          refine ⟨c h a, hπ h i ▸ Subgroup.mem_map_of_mem (c h).toMonoidHom ha, s h w,
            (hmem _).mpr ⟨w, hw, rfl⟩, fun e => haw (hinj h ?_)⟩
          rw [heq, e]
      choose T hT using translate
      have hindep : ∀ F ⊆ O, F.card * finrank k W ≤ finrank k (⨆ M ∈ F, T M : Submodule k V) := by
        intro F
        induction F using Finset.induction with
        | empty => simp
        | insert M F hM ih =>
          intro hsub
          have hMO := hsub (Finset.mem_insert_self _ _)
          have hFO : F ⊆ O := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          have h0 : T M ⊓ (⨆ N ∈ F, T N) = ⊥ := by
            have hY : Inv ρ (⨆ N ∈ F, T N) := by
              intro l w hw
              have : (⨆ N ∈ F, T N) ≤ (⨆ N ∈ F, T N).comap (ρ l) :=
                iSup₂_le fun N hN v hv => le_iSup₂ (f := fun N (_ : N ∈ F) => T N) N hN
                  ((hT N (hFO hN)).1.1 l v hv)
              exact this hw
            refine ((hT M hMO).1.2.2 _ inf_le_left (inv_inf (hT M hMO).1.1 hY)).resolve_right
              fun e => ?_
            obtain ⟨N, hN, hsame⟩ := exists_same_support ρ T F (fun N hN => (hT N (hFO hN)).1)
              (hT M hMO).1 (e ▸ inf_le_right)
            have : act (T M) = act (T N) := by
              ext i
              rw [hact, hact]
              constructor
              · rintro ⟨a, ha, x, hx, hax⟩
                by_contra h
                push Not at h
                exact hax ((hsame a).mpr (fun w hw => h a ha w hw) x hx)
              · rintro ⟨a, ha, x, hx, hax⟩
                by_contra h
                push Not at h
                exact hax ((hsame a).mp (fun w hw => h a ha w hw) x hx)
            rw [(hT M hMO).2.1, (hT N (hFO hN)).2.1] at this
            exact hM (this ▸ hN)
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (T M) (⨆ N ∈ F, T N)
          rw [h0, finrank_bot, add_zero] at h1
          rw [Finset.iSup_insert, h1, Finset.card_insert_of_notMem hM, add_mul, one_mul,
            add_comm]
          exact Nat.add_le_add (hT M hMO).2.2 (ih hFO)
      have hcount : O.card * finrank k W ≤ d :=
        (hindep O le_rfl).trans ((Submodule.finrank_le _).trans (hn ▸ hnd))
      have htrans : Nat.card (Factors L) ≤ O.card * Λ.card := by
        have h1 : (Finset.univ : Finset (Factors L)) ⊆ O.biUnion id := by
          intro i _
          obtain ⟨i0, hi0⟩ := hΛne
          obtain ⟨h, e⟩ := htr i0 i
          exact Finset.mem_biUnion.mpr ⟨Λ.image (π h), (hO _).mpr ⟨h, rfl⟩,
            e ▸ Finset.mem_image_of_mem _ hi0⟩
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
        intro M hM
        obtain ⟨h, rfl⟩ := (hO M).mp hM
        exact (Finset.card_image_of_injective _ (π h).injective).le
      have hO5 : 5 ≤ O.card := by
        by_contra hlt
        have hk1 : 1 ≤ Λ.card := Finset.card_pos.mpr hΛne
        have hO1 : 1 ≤ O.card := Finset.card_pos.mpr ⟨Λ, (hO _).mpr
          ⟨1, by rw [map_one]; exact Finset.image_id⟩⟩
        have hk2 : 2 ≤ Λ.card := by
          by_contra h
          have : O.card * Λ.card ≤ 4 * 1 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hk4 : Λ.card ≤ 4 := by
          by_contra h
          have : 2 ^ 5 ≤ 2 ^ Λ.card := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hdim : O.card * 2 ^ Λ.card ≤ 24 :=
          (Nat.mul_le_mul_left _ htensor).trans (hcount.trans hd24)
        have h3 : Λ.card ≤ 3 := by
          by_contra h
          have e : Λ.card = 4 := by omega
          rw [e] at hdim htrans
          omega
        have h9 : O.card * Λ.card ≤ 9 := by
          rcases (by omega : Λ.card = 2 ∨ Λ.card = 3) with e | e
          · rw [e]
            omega
          · rw [e] at hdim ⊢
            omega
        exact hns (solvable_of_blocks π htr h5 Λ hk2 h3 O hO h9)
      have hsmall : finrank k W ≤ 3 ∨ (p = 2 ∧ finrank k W ≤ 4) := by
        have h1 : 5 * finrank k W ≤ d := (Nat.mul_le_mul_right _ hO5).trans hcount
        rcases hd with h | ⟨hp2, h⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨hp2, by omega⟩
      -- every factor centralizes the radical on `W`
      have claimA : ∀ i : Factors L, ∀ z ∈ solvRadical (FactorAux.lift i),
          ∀ a : FactorAux.lift i, τ (⁅z, a⁆ : FactorAux.lift i) = 1 := by
        intro i z hz a
        have := hnormal i
        let τi : Representation k (FactorAux.lift i) W := τ.comp (FactorAux.lift i).subtype
        obtain ⟨U, -, hU⟩ := exists_min τi ⊤ (fun _ _ _ => trivial) top_ne_bot
        have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU.2.1
        let σ : Representation k (FactorAux.lift i) U := subRep τi U hU.1
        have hσ : ∀ (l : FactorAux.lift i) (u : U), (σ l u : W) = τi l u := fun l u =>
          subRep_coe τi U hU.1 l u
        have hσirr : ∀ X : Submodule k U, (∀ l, ∀ u ∈ X, σ l u ∈ X) → X = ⊥ ∨ X = ⊤ := by
          intro X hX
          have h1 : Inv τi (X.map U.subtype) := by
            rintro l _ ⟨u, hu, rfl⟩
            exact ⟨σ l u, hX l u hu, hσ l u⟩
          rcases hU.2.2 _ (Submodule.map_subtype_le U X) h1 with h2 | h2
          · exact Or.inl (Submodule.map_injective_of_injective U.injective_subtype
              (h2.trans (Submodule.map_bot _).symm))
          · exact Or.inr (Submodule.map_injective_of_injective U.injective_subtype
              (h2.trans (Submodule.map_subtype_top U).symm))
        let q := QuotientGroup.mk' (MonoidHom.ker σ)
        have hQ : ⁅(⊤ : Subgroup (FactorAux.lift i ⧸ MonoidHom.ker σ)),
            (⊤ : Subgroup (FactorAux.lift i ⧸ MonoidHom.ker σ))⁆ = ⊤ := by
          have h := congrArg (Subgroup.map q) (perfect_type (lift_perfect i))
          rwa [Subgroup.map_commutator,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
        have hQirr : ∀ X : Submodule k U,
            (∀ l, ∀ u ∈ X, LinearFCAux.faithfulQuot σ l u ∈ X) → X = ⊥ ∨ X = ⊤ :=
          fun X hX => hσirr X fun l u hu => hX (q l) u hu
        have hUdim : finrank k U ≤ finrank k W := Submodule.finrank_le U
        have h1 := rad_central_of_tiny p hQ (LinearFCAux.faithfulQuot σ)
          (LinearFCAux.faithfulQuot_injective σ) hQirr (by omega)
        have h2 : q z ∈ solvRadical (FactorAux.lift i ⧸ MonoidHom.ker σ) :=
          solvRadical_map_le q (QuotientGroup.mk'_surjective _) (Subgroup.mem_map_of_mem q hz)
        have h3 : q ⁅z, a⁆ = 1 := by
          rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_center_iff.mp (h1 h2) (q a)).symm
        have h4 : σ ⁅z, a⁆ = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff _).mp h3)
        -- the fixed vectors form an invariant subspace containing `U`
        let Fx : Submodule k W :=
          { carrier := {w | ∀ z ∈ solvRadical (FactorAux.lift i), ∀ a : FactorAux.lift i,
              τ (⁅z, a⁆ : FactorAux.lift i) w = w}
            zero_mem' := fun z _ a => map_zero _
            add_mem' := fun hx hy z hz a => by rw [map_add, hx z hz a, hy z hz a]
            smul_mem' := fun r x hx z hz a => by rw [map_smul, hx z hz a] }
        have hFx : ∀ l, ∀ w ∈ Fx, τ l w ∈ Fx := by
          intro l w hw z' hz' a'
          let κ : FactorAux.lift i ≃* FactorAux.lift i := MulAut.conjNormal l⁻¹
          have hκ : κ z' ∈ solvRadical (FactorAux.lift i) :=
            solvRadical_map_le κ.toMonoidHom κ.surjective
              (Subgroup.mem_map_of_mem κ.toMonoidHom hz')
          have h5 := hw (κ z') hκ (κ a')
          have e : (⁅z', a'⁆ : FactorAux.lift i).1 * l =
              l * (⁅κ z', κ a'⁆ : FactorAux.lift i).1 := by
            have e1 : (⁅κ z', κ a'⁆ : FactorAux.lift i) = κ ⁅z', a'⁆ :=
              (map_commutatorElement κ z' a').symm
            rw [e1]
            change _ = l * (MulAut.conjNormal l⁻¹ (⁅z', a'⁆ : FactorAux.lift i) : L)
            rw [MulAut.conjNormal_apply]
            group
          change τ (⁅z', a'⁆ : FactorAux.lift i).1 (τ l w) = τ l w
          rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, h5]
        have hFxne : Fx ≠ ⊥ := by
          intro e
          obtain ⟨u, hu⟩ := exists_ne (0 : U)
          have : (u : W) ∈ Fx := by
            intro z' hz' a'
            have h5 : σ ⁅z', a'⁆ = 1 := by
              have h6 : q z' ∈ solvRadical (FactorAux.lift i ⧸ MonoidHom.ker σ) :=
                solvRadical_map_le q (QuotientGroup.mk'_surjective _)
                  (Subgroup.mem_map_of_mem q hz')
              have h7 : q ⁅z', a'⁆ = 1 := by
                rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
                exact (Subgroup.mem_center_iff.mp (h1 h6) (q a')).symm
              exact MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff _).mp h7)
            have h8 := congrArg Subtype.val (LinearMap.congr_fun h5 u)
            rwa [hσ] at h8
          rw [e, Submodule.mem_bot] at this
          exact hu (Subtype.ext this)
        have htop : Fx = ⊤ := (hτirr Fx hFx).resolve_left hFxne
        refine LinearMap.ext fun w => ?_
        have : w ∈ Fx := htop ▸ Submodule.mem_top
        exact this z hz a
      apply hg1
      let q := QuotientGroup.mk' (MonoidHom.ker τ)
      have hcent : ∀ i : Factors L, ⁅FactorAux.lift i, solvRadical L⁆ ≤ MonoidHom.ker τ := by
        intro i
        have := hnormal i
        have hin : ⁅FactorAux.lift i, solvRadical L⁆ ≤
            (solvRadical (FactorAux.lift i)).map (FactorAux.lift i).subtype := by
          have h1 : (FactorAux.lift i ⊓ solvRadical L).subgroupOf (FactorAux.lift i) ≤
              solvRadical (FactorAux.lift i) := by
            have h2 : Group.IsSolvable
                ((FactorAux.lift i ⊓ solvRadical L).subgroupOf (FactorAux.lift i)) := by
              have := (text_solvRadical_proved L).1
              let f : (FactorAux.lift i ⊓ solvRadical L).subgroupOf (FactorAux.lift i) →*
                  solvRadical L :=
                ((FactorAux.lift i).subtype.comp (Subgroup.subtype _)).codRestrict _
                  fun x => (Subgroup.mem_subgroupOf.mp x.2).2
              exact Group.isSolvable_of_isSolvable_injective (f := f) fun x y e =>
                Subtype.ext (Subtype.ext (congrArg (fun z : solvRadical L => z.1) e))
            exact (text_solvRadical_proved _).2 _ inferInstance h2
          intro x hx
          have hx' := Subgroup.commutator_le_inf (FactorAux.lift i) (solvRadical L) hx
          exact ⟨⟨x, hx'.1⟩, h1 (Subgroup.mem_subgroupOf.mpr hx'), rfl⟩
        have key : ∀ y ∈ ⁅FactorAux.lift i, solvRadical L⁆, ∀ a ∈ FactorAux.lift i,
            ⁅y, a⁆ ∈ MonoidHom.ker τ := by
          intro y hy a ha
          obtain ⟨z, hz, rfl⟩ := hin hy
          exact MonoidHom.mem_ker.mpr (claimA i z hz ⟨a, ha⟩)
        set A := (FactorAux.lift i).map q with hA
        set R := (solvRadical L).map q with hR
        have h1 : ⁅⁅A, R⁆, A⁆ = ⊥ := by
          rw [hA, hR, ← Subgroup.map_commutator, ← Subgroup.map_commutator,
            Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
          exact Subgroup.commutator_le.mpr key
        have h2 : ⁅⁅R, A⁆, A⁆ = ⊥ := by rwa [Subgroup.commutator_comm R A]
        have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := A) (H₂ := A) (H₃ := R)
          h1 h2
        have hAA : ⁅A, A⁆ = A := by rw [hA, ← Subgroup.map_commutator, lift_perfect]
        rw [hAA, hA, hR, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
          QuotientGroup.ker_mk'] at h3
        exact h3
      have hall : ⁅(⊤ : Subgroup L), solvRadical L⁆ ≤ MonoidHom.ker τ := by
        have h1 : (⊤ : Subgroup L) ≤ (Subgroup.centralizer ((solvRadical L).map q : Set _)).comap
            q := by
          refine hgen ▸ iSup_le fun i a ha => Subgroup.mem_comap.mpr ?_
          refine Subgroup.mem_centralizer_iff.mpr fun r hr => ?_
          obtain ⟨x, hx, rfl⟩ := hr
          have h2 := hcent i (Subgroup.commutator_mem_commutator ha hx)
          have h3 : q ⁅a, x⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h2
          rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h3
          exact h3.symm
        refine Subgroup.commutator_le.mpr fun l _ x hx => (QuotientGroup.eq_one_iff _).mp ?_
        change q ⁅l, x⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        have h2 := Subgroup.mem_centralizer_iff.mp (h1 (Subgroup.mem_top l)) (q x)
          (Subgroup.mem_map_of_mem q hx)
        exact h2.symm
      exact MonoidHom.mem_ker.mp (hall hg)
    · -- pass to the socle and the quotient by it
      have himg : ∀ h, ∀ v ∈ S, s h v ∈ S := by
        intro h v hv
        obtain ⟨σ, hadd, hsm⟩ := hs h
        have h0 : s h 0 = 0 := by
          have := hsm 0 0
          rwa [zero_smul, map_zero, zero_smul] at this
        let P : Submodule k V :=
          { carrier := {w | s h w ∈ S}
            zero_mem' := by
              change s h 0 ∈ S
              rw [h0]
              exact zero_mem _
            add_mem' := fun {x y} hx hy => by
              change s h (x + y) ∈ S
              rw [hadd]
              exact add_mem hx hy
            smul_mem' := fun a x hx => by
              change s h (a • x) ∈ S
              rw [hsm]
              exact S.smul_mem _ hx }
        have : S ≤ P := sSup_le fun W hW w hw => by
          obtain ⟨T, hT, hmem⟩ := img h W hW
          exact le_sSup (s := {W | Min ρ W}) hT ((hmem _).mpr ⟨w, hw, rfl⟩)
        exact this hv
      have hback : ∀ h v, s h v ∈ S → v ∈ S := by
        intro h v hv
        obtain ⟨σ, hadd, hsm⟩ := hs h
        by_contra hvS
        have h1 := finrank_le_of_semilinear σ (s h) hadd hsm (hinj h) (S ⊔ k ∙ v) S
          fun a ha => by
            obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
            obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp hy
            rw [hadd, hsm]
            exact add_mem (himg h x hx) (S.smul_mem _ hv)
        have h2 : S < S ⊔ k ∙ v := lt_of_le_of_ne le_sup_left fun e =>
          hvS (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
        exact absurd (Submodule.finrank_lt_finrank_of_lt h2) (not_lt.mpr h1)
      have hlt : finrank k S < n := hn ▸ Submodule.finrank_lt hStop
      have hpos : 0 < finrank k S :=
        Nat.pos_of_ne_zero fun h => hS0 (Submodule.finrank_eq_zero.mp h)
      have hsum := Submodule.finrank_quotient_add_finrank S
      refine trivial_of_sub_quot p ρ S hSi g ?_ ?_ hco
      · refine ih _ hlt S (subRep ρ S hSi) (fun h w => ⟨s h w.1, himg h _ w.2⟩) (fun h => ?_)
          (fun h x y e => Subtype.ext (hinj h (congrArg Subtype.val e)))
          (fun h l v => Subtype.ext ?_) rfl (by omega) g hg hco
        · obtain ⟨σ, hadd, hsm⟩ := hs h
          refine ⟨σ, fun x y => Subtype.ext (hadd _ _), fun a x => Subtype.ext (hsm _ _)⟩
        · change s h (subRep ρ S hSi l v : V) = (subRep ρ S hSi (c h l) _ : V)
          rw [subRep_coe, subRep_coe, heq]
      · have wd : ∀ h (x y : V), x - y ∈ S → s h x - s h y ∈ S := by
          intro h x y hxy
          obtain ⟨σ, hadd, -⟩ := hs h
          have e : s h x = s h (x - y) + s h y := by rw [← hadd, sub_add_cancel]
          rw [e, add_sub_cancel_right]
          exact himg h _ hxy
        let s' : H → V ⧸ S → V ⧸ S := fun h => Quotient.map' (s h) fun x y e =>
          (Submodule.quotientRel_def S).mpr (wd h x y ((Submodule.quotientRel_def S).mp e))
        have hs' : ∀ h v, s' h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (s h v) :=
          fun _ _ => rfl
        refine ih _ (by omega) (V ⧸ S) (quotRep ρ S hSi) s' (fun h => ?_) (fun h => ?_)
          (fun h l v => ?_) rfl (by omega) g hg hco
        · obtain ⟨σ, hadd, hsm⟩ := hs h
          refine ⟨σ, fun x y => ?_, fun a x => ?_⟩
          · induction x using Submodule.Quotient.induction_on with
            | _ x =>
              induction y using Submodule.Quotient.induction_on with
              | _ y =>
                rw [← Submodule.Quotient.mk_add, hs', hs', hs', hadd,
                  Submodule.Quotient.mk_add]
          · induction x using Submodule.Quotient.induction_on with
            | _ x => rw [← Submodule.Quotient.mk_smul, hs', hs', hsm, Submodule.Quotient.mk_smul]
        · intro x y e
          induction x using Submodule.Quotient.induction_on with
          | _ x =>
            induction y using Submodule.Quotient.induction_on with
            | _ y =>
              rw [hs', hs', Submodule.Quotient.eq] at e
              rw [Submodule.Quotient.eq]
              obtain ⟨σ, hadd, -⟩ := hs h
              refine hback h _ ?_
              have e' : s h x = s h (x - y) + s h y := by rw [← hadd, sub_add_cancel]
              rwa [e', add_sub_cancel_right] at e
        · induction v using Submodule.Quotient.induction_on with
          | _ v => rw [quotRep_mk, hs', hs', quotRep_mk, heq]

/-! ## Semilinear groups -/

/-- For `L` perfect with `L / O_solv(L)` a power of a simple group, the lifts of the factors
generate `L`, and there are at least as many factors as copies. -/
theorem lifts_of_power {L : Type} [Group L] [Finite L]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) {S : Type} [Group S] [IsSimpleGroup S]
    {t : ℕ} (e : L ⧸ solvRadical L ≃* (Fin t → S)) :
    (⨆ i : Factors L, FactorAux.lift i = ⊤) ∧ t ≤ Nat.card (Factors L) := by
  classical
  let N : Fin t → Subgroup (Fin t → S) := fun j =>
    (MonoidHom.mulSingle (fun _ : Fin t => S) j).range
  have hinj : ∀ j, Function.Injective (MonoidHom.mulSingle (fun _ : Fin t => S) j) := by
    intro j a b h
    have h1 := congrFun h j
    simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] using h1
  have hNn : ∀ j, (N j).Normal := by
    intro j
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨s, rfl⟩ := hx
    refine ⟨g j * s * (g j)⁻¹, ?_⟩
    funext m
    by_cases h : m = j
    · subst h
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  obtain ⟨s0, hs0⟩ := exists_ne (1 : S)
  have hmem : ∀ j, MonoidHom.mulSingle (fun _ : Fin t => S) j s0 ∈ N j := fun j => ⟨s0, rfl⟩
  have hne : ∀ j, N j ≠ ⊥ := by
    intro j h
    have h1 := hmem j
    rw [h, Subgroup.mem_bot] at h1
    exact hs0 (hinj j (h1.trans (map_one _).symm))
  have hmin : ∀ j, IsMinimalNormal (N j) := by
    intro j
    refine ⟨hNn j, hne j, fun E hE hle => ?_⟩
    have hc : (E.comap (MonoidHom.mulSingle (fun _ : Fin t => S) j)).Normal := hE.comap _
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
      (E.comap (MonoidHom.mulSingle (fun _ : Fin t => S) j)) with h | h
    · refine Or.inl ((Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_)
      obtain ⟨s, rfl⟩ := hle hx
      have : s ∈ E.comap (MonoidHom.mulSingle (fun _ : Fin t => S) j) := hx
      rw [h, Subgroup.mem_bot] at this
      rw [this, map_one]
    · refine Or.inr (le_antisymm hle ?_)
      rintro _ ⟨s, rfl⟩
      have : s ∈ E.comap (MonoidHom.mulSingle (fun _ : Fin t => S) j) :=
        h ▸ Subgroup.mem_top s
      exact this
  have hfac : ∀ j, N j ∈ socleFactors (Fin t → S) := by
    intro j
    refine ⟨le_iSup (fun M : {M : Subgroup (Fin t → S) // IsMinimalNormal M} => M.1)
      ⟨N j, hmin j⟩, fun g _ x hx => (hNn j).conj_mem x hx g, ?_⟩
    exact (MonoidHom.ofInjective (hinj j)).symm.isSimpleGroup
  let idx : Fin t → Factors L := fun j =>
    ⟨(N j).map e.symm.toMonoidHom, PGroupAux.socleFactors_map e.symm (hfac j)⟩
  constructor
  · set J : Subgroup L := ⨆ i : Factors L, FactorAux.lift i with hJ
    have hJn : J.Normal := by
      refine ⟨fun x hx g => ?_⟩
      have h1 : J.map (MulAut.conj g).toMonoidHom ≤ J := by
        rw [hJ, Subgroup.map_iSup]
        exact iSup_le fun i => (conj_lift g i).le.trans
          (le_iSup (fun i : Factors L => FactorAux.lift i) _)
      exact h1 ⟨x, hx, rfl⟩
    have htop : J.map (rad L) = ⊤ := by
      refine top_le_iff.mp fun y _ => ?_
      have h1 : e y ∈ (J.map (rad L)).map e.toMonoidHom := by
        refine Subgroup.pi_mem_of_mulSingle_mem (e y) fun j => ?_
        refine ⟨e.symm (Pi.mulSingle j (e y j)), ?_, e.apply_symm_apply _⟩
        have h2 : e.symm (Pi.mulSingle j (e y j)) ∈ (idx j).1 :=
          ⟨Pi.mulSingle j (e y j), ⟨e y j, rfl⟩, rfl⟩
        rw [← map_lift (idx j)] at h2
        exact Subgroup.map_mono (le_iSup (fun i : Factors L => FactorAux.lift i) (idx j)) h2
      obtain ⟨z, hz, h2⟩ := h1
      rwa [← e.injective h2]
    let f : solvRadical L →* L ⧸ J := (QuotientGroup.mk' J).comp (solvRadical L).subtype
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J y
      have : rad L x ∈ J.map (rad L) := htop ▸ Subgroup.mem_top _
      obtain ⟨z, hz, h⟩ := this
      refine ⟨⟨z⁻¹ * x, QuotientGroup.eq.mp h⟩, ?_⟩
      refine QuotientGroup.eq.mpr ?_
      change (z⁻¹ * x)⁻¹ * x ∈ J
      have : (z⁻¹ * x)⁻¹ * x = x⁻¹ * z * x := by group
      rw [this]
      have h3 := hJn.conj_mem z hz x⁻¹
      rwa [inv_inv] at h3
    have hs : Group.IsSolvable (L ⧸ J) := by
      have := (text_solvRadical_proved L).1
      exact Group.isSolvable_of_surjective hf
    have hperf : ⁅(⊤ : Subgroup (L ⧸ J)), (⊤ : Subgroup (L ⧸ J))⁆ = ⊤ := by
      have h := congrArg (Subgroup.map (QuotientGroup.mk' J)) hL
      rwa [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
    refine top_le_iff.mp fun x _ => ?_
    exact (QuotientGroup.eq_one_iff x).mp (trivial_of_perfect_solvable hperf _)
  · have hidx : Function.Injective idx := by
      intro j j' h
      have h1 : N j = N j' := by
        have := congrArg Subtype.val h
        exact Subgroup.map_injective e.symm.injective this
      by_contra hjj
      have h2 := h1 ▸ hmem j
      obtain ⟨s, hs⟩ := h2
      have h3 := congrFun hs j
      rw [MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hjj,
        Pi.mulSingle_eq_same] at h3
      exact hs0 h3.symm
    have := Nat.card_le_card_of_injective idx hidx
    rwa [Nat.card_fin] at this

/-- An action by automorphisms permutes the factors. -/
theorem factor_action {L H : Type} [Group L] [Finite L] [Group H] (c : H →* MulAut L) :
    ∃ π : H →* Equiv.Perm (Factors L), ∀ h i,
      (FactorAux.lift i).map (c h).toMonoidHom = FactorAux.lift (π h i) := by
  have ex : ∀ (h : H) (i : Factors L), ∃ j : Factors L,
      (FactorAux.lift i).map (c h).toMonoidHom = FactorAux.lift j := by
    intro h i
    have : Group.IsSolvable (c h⁻¹).toMonoidHom.ker := by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr (show Function.Injective (c h⁻¹).toMonoidHom from
        (c h⁻¹).injective)]
      infer_instance
    obtain ⟨j, hj⟩ := ImmunityAux.factor_of_surjective (c h⁻¹).toMonoidHom (c h⁻¹).surjective i
    refine ⟨j, ?_⟩
    have e : (c h).toMonoidHom.comp (c h⁻¹).toMonoidHom = MonoidHom.id L := by
      refine MonoidHom.ext fun x => ?_
      change (c h * c h⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← hj, Subgroup.map_map, e, Subgroup.map_id]
  choose f hf using ex
  have inj : ∀ i j : Factors L, FactorAux.lift i = FactorAux.lift j → i = j := fun i j h =>
    Subtype.ext (by rw [← map_lift i, ← map_lift j, h])
  have f1 : ∀ i, f 1 i = i := fun i => inj _ _ (by
    rw [← hf, map_one]
    exact Subgroup.map_id _)
  have fm : ∀ a b i, f (a * b) i = f a (f b i) := fun a b i => inj _ _ (by
    rw [← hf, ← hf, ← hf, Subgroup.map_map, map_mul]
    rfl)
  refine ⟨
    { toFun := fun h =>
        { toFun := f h
          invFun := f h⁻¹
          left_inv := fun i => by rw [← fm, inv_mul_cancel, f1]
          right_inv := fun i => by rw [← fm, mul_inv_cancel, f1] }
      map_one' := Equiv.ext f1
      map_mul' := fun a b => Equiv.ext (fm a b) }, hf⟩

/-- Linear groups of dimension at most `15`, or `24` in characteristic `2`, satisfy
factor-commutativity modulo `O_p`. -/
theorem fc_of_linear (p : ℕ) [Fact p.Prime] {k L V : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Group L] [Finite L] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k L V) (hρ : Function.Injective ρ)
    (hgen : ⨆ i : Factors L, FactorAux.lift i = ⊤)
    (hd : finrank k V ≤ 15 ∨ (p = 2 ∧ finrank k V ≤ 24)) :
    FactorCommutativity L (pCore p L) := by
  intro E hE E' hE' hne
  have hP := CosetCSP.pair_lifts L ⟨E, hE⟩ ⟨E', hE'⟩ (fun h => hne (congrArg Subtype.val h))
  have h1 := lift_normal hgen ⟨E, hE⟩
  have h2 := lift_normal hgen ⟨E', hE'⟩
  change ⁅FactorAux.lift (⟨E, hE⟩ : Factors L), FactorAux.lift ⟨E', hE'⟩⁆ ≤ _
  refine le_pCore_of_coprime p _ fun g hg hco => hρ ?_
  exact (LinearFCAux.core_all _ p Fact.out hd k L _ _ hP V rfl ρ g hg hco).trans
    (map_one ρ).symm

/-- A group of semilinear permutations of `F ^ d` with a perfect normal subgroup `L` acts on the
`d`-space over the algebraic closure: `L` linearly and faithfully, all of `H` semilinearly. -/
theorem semilinear_data {F : Type} [Field F] [Finite F] (d : ℕ) {H : Type} [Group H]
    (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F)) (L : Subgroup H) [L.Normal]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) :
    ∃ (ρ : Representation (AlgebraicClosure F) L (Fin d → AlgebraicClosure F))
      (s : H → (Fin d → AlgebraicClosure F) → (Fin d → AlgebraicClosure F)),
      Function.Injective ρ ∧
      (∀ h, ∃ σ : AlgebraicClosure F ≃+* AlgebraicClosure F,
        (∀ x y, s h (x + y) = s h x + s h y) ∧ ∀ a x, s h (a • x) = σ a • s h x) ∧
      (∀ h, Function.Injective (s h)) ∧
      ∀ h l v, s h (ρ l v) = ρ (MulAut.conjNormal h l) (s h v) := by
  classical
  let k := AlgebraicClosure F
  let ι : F →+* k := algebraMap F k
  have hadd : ∀ h x y, φ h (x + y) = φ h x + φ h y := fun h => (hsl h).1
  choose σ hσ using fun h => (hsl h).2
  have h0 : ∀ h, φ h 0 = 0 := fun h => by
    have h1 := hadd h 0 0
    rw [add_zero] at h1
    exact (add_left_cancel (show φ h 0 + φ h 0 = φ h 0 + 0 by rw [add_zero, ← h1]))
  have cancel : ∀ h v, φ h (φ h⁻¹ v) = v := fun h v => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  let M : H → Matrix (Fin d) (Fin d) F := fun h => Matrix.of fun i j => φ h (Pi.single j 1) i
  have hM : ∀ h v, φ h v = M h *ᵥ (σ h ∘ v) := by
    intro h v
    let ψ : (Fin d → F) →+ (Fin d → F) :=
      { toFun := φ h, map_zero' := h0 h, map_add' := hadd h }
    have h1 : v = ∑ j, v j • Pi.single j (1 : F) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h2 : φ h v = ∑ j, σ h (v j) • φ h (Pi.single j 1) := by
      conv_lhs => rw [h1]
      change ψ (∑ j, v j • Pi.single j 1) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => hσ h _ _
    rw [h2]
    funext i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change σ h (v j) * φ h (Pi.single j 1) i = φ h (Pi.single j 1) i * σ h (v j)
    exact mul_comm _ _
  have hMunit : ∀ h, IsUnit ((M h).map ι) := by
    intro h
    have h1 : IsUnit (M h) := Matrix.mulVec_surjective_iff_isUnit.mp fun w =>
      ⟨σ h ∘ φ h⁻¹ w, by rw [← hM, cancel]⟩
    exact h1.map ι.mapMatrix
  let σb : H → (k ≃+* k) := fun h => IsAlgClosure.equivOfEquiv k k (σ h)
  have hσb : ∀ h a, σb h (ι a) = ι (σ h a) := fun h a =>
    IsAlgClosure.equivOfEquiv_algebraMap k k (σ h) a
  let s : H → (Fin d → k) → (Fin d → k) := fun h w => (M h).map ι *ᵥ (σb h ∘ w)
  -- the elements of `L` are linear
  let Lin : Subgroup H :=
    { carrier := {h | ∀ (a : F) v, φ h (a • v) = a • φ h v}
      one_mem' := fun a v => by
        rw [map_one]
        rfl
      mul_mem' := fun {x y} hx hy a v => by
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx]
      inv_mem' := fun {x} hx a v => (φ x).injective (by rw [cancel, hx, cancel]) }
  have hsinv : ∀ h (a : F) v, φ h⁻¹ (a • v) = (σ h).symm a • φ h⁻¹ v := fun h a v =>
    (φ h).injective (by rw [cancel, hσ, cancel, RingEquiv.apply_symm_apply])
  have hcomm : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Lin := by
    refine Subgroup.commutator_le.mpr fun x _ y _ a v => ?_
    simp only [commutatorElement_def, map_mul, Equiv.Perm.mul_apply]
    rw [hsinv, hsinv, hσ, hσ]
    have h1 := DFunLike.congr_fun (ringAut_commute (σ x) (σ y))
      ((σ x).symm ((σ y).symm a))
    change σ x (σ y ((σ x).symm ((σ y).symm a))) =
      σ y (σ x ((σ x).symm ((σ y).symm a))) at h1
    rw [h1, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hLL : ⁅L, L⁆ = L := by
    have h := congrArg (Subgroup.map L.subtype) hL
    rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  have hLlin : L ≤ Lin := by
    intro x hx
    rw [← hLL] at hx
    exact hcomm (Subgroup.commutator_mono le_top le_top hx)
  let g : L →* Module.End F (Fin d → F) :=
    { toFun := fun l =>
        { toFun := φ l.1
          map_add' := hadd _
          map_smul' := hLlin l.2 }
      map_one' := LinearMap.ext fun v => by
        change φ ((1 : L) : H) v = v
        rw [OneMemClass.coe_one, map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun v => by
        change φ ((a * b : L) : H) v = φ a.1 (φ b.1 v)
        rw [MulMemClass.coe_mul, map_mul]
        rfl }
  let mat : L → Matrix (Fin d) (Fin d) F := fun l => LinearMap.toMatrix' (g l)
  have hmat : ∀ l v, mat l *ᵥ v = φ l.1 v := fun l v => LinearMap.toMatrix'_mulVec (g l) v
  let ρm : L →* Matrix (Fin d) (Fin d) k :=
    { toFun := fun l => (mat l).map ι
      map_one' := by
        have : mat 1 = 1 := by
          change LinearMap.toMatrix' (g 1) = 1
          rw [map_one]
          exact LinearMap.toMatrix'_id
        rw [this, Matrix.map_one ι ι.map_zero ι.map_one]
      map_mul' := fun a b => by
        have : mat (a * b) = mat a * mat b := by
          change LinearMap.toMatrix' (g (a * b)) = _
          rw [map_mul]
          exact LinearMap.toMatrix'_mul _ _
        rw [this, Matrix.map_mul] }
  let ρ : Representation k L (Fin d → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) k ≃ₐ[k]
      Module.End k (Fin d → k)).toAlgHom.toRingHom.toMonoidHom.comp ρm
  have hρ : ∀ l w, ρ l w = (mat l).map ι *ᵥ w := fun _ _ => rfl
  refine ⟨ρ, s, ?_, fun h => ⟨σb h, fun x y => ?_, fun a x => ?_⟩, fun h x y e => ?_,
    fun h l v => ?_⟩
  · intro a b e
    have h1 : (mat a).map ι = (mat b).map ι := Matrix.toLinAlgEquiv'.injective e
    have h2 : mat a = mat b := Matrix.map_injective ι.injective h1
    refine Subtype.ext (hφ (Equiv.ext fun v => ?_))
    rw [← hmat, ← hmat, h2]
  · have : σb h ∘ (x + y) = σb h ∘ x + σb h ∘ y := funext fun i => map_add (σb h) _ _
    change (M h).map ι *ᵥ (σb h ∘ (x + y)) = _
    rw [this, Matrix.mulVec_add]
  · have : σb h ∘ (a • x) = σb h a • (σb h ∘ x) := funext fun i => map_mul (σb h) _ _
    change (M h).map ι *ᵥ (σb h ∘ (a • x)) = _
    rw [this, Matrix.mulVec_smul]
  · have h1 := Matrix.mulVec_injective_iff_isUnit.mpr (hMunit h) e
    exact funext fun i => (σb h).injective (congrFun h1 i)
  · set cl : L := MulAut.conjNormal h l with hcl
    have key : M h * (mat l).map (σ h) = mat cl * M h := by
      refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
      obtain ⟨w, rfl⟩ : ∃ w : Fin d → F, σ h ∘ w = u :=
        ⟨(σ h).symm ∘ u, funext fun i => (σ h).apply_symm_apply _⟩
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      have h1 : (mat l).map (σ h) *ᵥ (σ h ∘ w) = σ h ∘ (mat l *ᵥ w) := funext fun i =>
        (RingHom.map_mulVec (σ h : F →+* F) (mat l) w i).symm
      rw [h1, ← hM, ← hM, hmat, hmat, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← map_mul, ← map_mul]
      have h2 : (cl : H) * h = h * l.1 := by
        rw [hcl, MulAut.conjNormal_apply]
        group
      rw [h2]
    have hmapσ : ((mat l).map ι).map (σb h) = ((mat l).map (σ h)).map ι :=
      Matrix.ext fun i j => hσb h _
    have h1 : σb h ∘ ((mat l).map ι *ᵥ v) =
        (((mat l).map ι).map (σb h)) *ᵥ (σb h ∘ v) := funext fun i =>
      RingHom.map_mulVec (σb h : k →+* k) ((mat l).map ι) v i
    change (M h).map ι *ᵥ (σb h ∘ ((mat l).map ι *ᵥ v)) =
      (mat cl).map ι *ᵥ ((M h).map ι *ᵥ (σb h ∘ v))
    rw [h1, hmapσ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      ← Matrix.map_mul, key]

/-- From the radical of `L` to every normal subgroup of `H` meeting `L` inside the radical. -/
theorem comm_le_pCore (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [Finite H]
    (L R : Subgroup H) [L.Normal] [R.Normal]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (hR : L ⊓ R ≤ solvRadical H)
    (h : ∀ g ∈ ⁅(⊤ : Subgroup L), solvRadical L⁆, (orderOf g).Coprime p → g = 1) :
    ⁅L, R⁆ ≤ pCore p H := by
  have hLL : ⁅L, L⁆ = L := by
    have h := congrArg (Subgroup.map L.subtype) hL
    rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  have hN := le_pCore_of_coprime p _ h
  have hLR : L ⊓ R ≤ (solvRadical L).map L.subtype := by
    intro x hx
    have h1 : Group.IsSolvable ((solvRadical H).subgroupOf L) := by
      have := (text_solvRadical_proved H).1
      let f : (solvRadical H).subgroupOf L →* solvRadical H :=
        (L.subtype.comp (Subgroup.subtype _)).codRestrict _
          fun y => Subgroup.mem_subgroupOf.mp y.2
      exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun z : solvRadical H => z.1) e))
    have h2 := (text_solvRadical_proved L).2 _ inferInstance h1
    exact ⟨⟨x, hx.1⟩, h2 (Subgroup.mem_subgroupOf.mpr (hR hx)), rfl⟩
  have hSL : ⁅(solvRadical L).map L.subtype, L⁆ ≤ pCore p H := by
    have e : ⁅(solvRadical L).map L.subtype, L⁆ =
        (⁅(⊤ : Subgroup L), solvRadical L⁆).map L.subtype := by
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
        Subgroup.commutator_comm]
    rw [e]
    exact (Subgroup.map_mono hN).trans (ImmunityAux.pCore_subtype_le p L)
  set q := QuotientGroup.mk' (pCore p H) with hq
  have h1 : ⁅⁅L.map q, R.map q⁆, L.map q⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, hq,
      QuotientGroup.ker_mk']
    exact (Subgroup.commutator_mono ((Subgroup.commutator_le_inf L R).trans hLR) le_rfl).trans
      hSL
  have h2 : ⁅⁅R.map q, L.map q⁆, L.map q⁆ = ⊥ := by rwa [Subgroup.commutator_comm (R.map q)]
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := L.map q) (H₂ := L.map q)
    (H₃ := R.map q) h1 h2
  rwa [← Subgroup.map_commutator, hLL, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, hq,
    QuotientGroup.ker_mk'] at h3

/-- **Phase-B factors** (all dimensions up to `24`), given Schreier's conjecture. -/
theorem residual_phaseB (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 24)
    {F : Type} [Field F] [Finite F] [CharP F p] {H : Type} [Group H] [Finite H]
    (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F)) (L : Subgroup H) [L.Normal]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) {S : Type} [Group S] [IsSimpleGroup S]
    (hS : IsPhaseB S) {t : ℕ} (e : L ⧸ solvRadical L ≃* (Fin t → S)) (R : Subgroup H)
    [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H := by
  refine comm_le_pCore p L R hL hR fun g hg hco => ?_
  obtain ⟨ρ, -, hρ, -⟩ := semilinear_data d φ hφ hsl L hL
  refine hρ (Eq.trans ?_ (map_one ρ).symm)
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  refine coprime_trivial p _ 24 (fun V _ _ _ _ τ hV hirr g hg _ => ?_) d
    (Fin d → AlgebraicClosure F) ρ (Module.finrank_fin_fun _) hd g hg hco
  let q := QuotientGroup.mk' (MonoidHom.ker τ)
  have hQ : ⁅(⊤ : Subgroup (L ⧸ MonoidHom.ker τ)),
      (⊤ : Subgroup (L ⧸ MonoidHom.ker τ))⁆ = ⊤ := by
    have h := congrArg (Subgroup.map q) hL
    rwa [Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h
  have lift_one : ∀ (X : Type) [Group X] [Finite X], IsPhaseA X →
      ∀ f : L ⧸ MonoidHom.ker τ →* X, f = 1 := by
    intro X _ _ hX f
    have h1 := hom_trivial_of_phaseB hL hS e hX (f.comp q)
    exact QuotientGroup.monoidHom_ext _ h1
  have h1 := rad_central_of_small p hQ (LinearFCAux.faithfulQuot τ)
    (LinearFCAux.faithfulQuot_injective τ)
    (fun W hW => hirr W fun l w hw => hW (q l) w hw) hV
    (fun X _ hX f => lift_one _ (phaseA_of_count hOut _ fun K =>
      count_perm K X hX K.subtype K.subtype_injective) f)
    (fun r hr A _ _ hA hcard f => by
      have : Fact r.Prime := ⟨hr⟩
      exact lift_one _ (phaseA_of_count hOut _ fun K => count_aut r A hA hcard K) f)
  have h2 : (⁅(⊤ : Subgroup L), solvRadical L⁆).map q ≤ ⊥ := by
    rw [Subgroup.map_commutator]
    refine Subgroup.commutator_le.mpr fun a _ b hb => Subgroup.mem_bot.mpr ?_
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp
      (h1 (solvRadical_map_le q (QuotientGroup.mk'_surjective _) hb)) a)
  have h3 := Subgroup.mem_bot.mp (h2 (Subgroup.mem_map_of_mem q hg))
  exact MonoidHom.mem_ker.mp ((QuotientGroup.eq_one_iff _).mp h3)

/-- **Transitively permuted factors**, given factor-commutativity of `L`. -/
theorem residual_transitive (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24))
    {F : Type} [Field F] [Finite F] [CharP F p] {H : Type} [Group H] [Finite H]
    (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F)) (L : Subgroup H) [L.Normal]
    (hL : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤) (hFC : FactorCommutativity L (pCore p L))
    {S : Type} [Group S] [IsSimpleGroup S] {t : ℕ} (e : L ⧸ solvRadical L ≃* (Fin t → S))
    (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H := by
  obtain ⟨hgen, hcard⟩ := lifts_of_power hL e
  obtain ⟨π, hπ⟩ := factor_action (MulAut.conjNormal (H := L))
  refine comm_le_pCore p L R hL hR fun g hg hco => ?_
  obtain ⟨ρ, s, hρ, hs, hsinj, heq⟩ := semilinear_data d φ hφ hsl L hL
  refine hρ (Eq.trans ?_ (map_one ρ).symm)
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have inj : ∀ i j : Factors L, FactorAux.lift i = FactorAux.lift j → i = j := fun i j h =>
    Subtype.ext (by rw [← map_lift i, ← map_lift j, h])
  refine rad_trivial_of_orbit p hL hgen hFC (fun h => MulAut.conjNormal h) π hπ
    (fun i j => ?_) (ht.trans hcard) (fun hsol => hns ?_) d hd d
    (Fin d → AlgebraicClosure F) ρ s hs hsinj heq (Module.finrank_fin_fun _) le_rfl g hg hco
  · obtain ⟨h, e'⟩ := htr i.1 i.2 j.1 j.2
    exact ⟨h, inj _ _ ((hπ h i).symm.trans e')⟩
  · obtain ⟨⟨n, hn⟩⟩ := hsol
    refine ⟨n, fun h hh E hE => ?_⟩
    have h1 : π.rangeRestrict h ∈ derivedSeries π.range n :=
      map_derivedSeries_le_derivedSeries π.rangeRestrict n (Subgroup.mem_map_of_mem _ hh)
    rw [hn, Subgroup.mem_bot] at h1
    have h2 : π h = 1 := congrArg Subtype.val h1
    have h3 := hπ h ⟨E, hE⟩
    rw [h2] at h3
    exact h3

end ResidualAux

open ResidualAux

/-- Semisimilarities of a bilinear form are semilinear. -/
theorem symplecticSemisimilarity_le_semilinear {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (B : LinearMap.BilinForm F V) :
    symplecticSemisimilarityGroup B ≤ semilinearGroup F V := by
  intro g hg
  obtain ⟨hadd, σ, -, hsm, -⟩ := hg
  exact ⟨hadd, σ, hsm⟩

/-- Semisimilarities of a quadratic form are semilinear. -/
theorem semisimilarity_le_semilinear {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : semisimilarityGroup Q ≤ semilinearGroup F V := by
  intro g hg
  obtain ⟨hadd, σ, -, hsm, -⟩ := hg
  exact ⟨hadd, σ, hsm⟩

/-- Lemma 5.4(4), case (a), for every group of semilinear permutations in dimension at most
`24`. -/
theorem lem_5_4_4a_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 24) (F : Type) [Field F] [Finite F] [CharP F p]
    (H : Subgroup (semilinearGroup F (Fin d → F))) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (hS : IsPhaseB S) (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (R : Subgroup H) [R.Normal]
    (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H :=
  residual_phaseB hOut p d hd ((semilinearGroup F (Fin d → F)).subtype.comp H.subtype)
    ((semilinearGroup F (Fin d → F)).subtype_injective.comp H.subtype_injective)
    (fun h => h.1.2) L (by rw [← commutator_def]; exact hL) hS e R hR

/-- Lemma 5.4(4), case (b), for `ΓL(d, q)`. -/
theorem lem_5_4_4b_linear_proved (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (H : Subgroup (semilinearGroup F (Fin d → F))) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H := by
  have hL' : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by
    rw [← commutator_def]
    exact hL
  obtain ⟨hgen, -⟩ := lifts_of_power hL' e
  let φ : H →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp H.subtype
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp H.subtype_injective
  obtain ⟨ρ, -, hρ, -⟩ := semilinear_data d φ hφ (fun h => h.1.2) L hL'
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hFC := fc_of_linear p ρ hρ hgen (by rwa [Module.finrank_fin_fun])
  exact residual_transitive p d (by omega) φ hφ (fun h => h.1.2) L hL' hFC e ht htr hns R hR

/-- Lemma 5.4(4), case (b), for `ΓSp(16, q)`, from Theorem 5.2(2). -/
theorem lem_5_4_4b_symplectic_of (h522 : ImmunityAux.Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup (symplecticSemisimilarityGroup B)) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H := by
  have hL' : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by
    rw [← commutator_def]
    exact hL
  let φ : H →* Equiv.Perm (Fin 16 → F) :=
    (symplecticSemisimilarityGroup B).subtype.comp H.subtype
  have hφ : Function.Injective φ :=
    (symplecticSemisimilarityGroup B).subtype_injective.comp H.subtype_injective
  have hsl : ∀ h, φ h ∈ semilinearGroup F (Fin 16 → F) := fun h => by
    obtain ⟨hadd, σ, -, hsm, -⟩ := h.1.2
    exact ⟨hadd, σ, hsm⟩
  have hFC : FactorCommutativity L (pCore p L) := by
    let ψ : H →* symplecticSemisimilarityGroup B := H.subtype
    have h1 := immunity_symplectic OrthoAux.coreAll h522 p hp F B hB halt (L.map ψ) ⊥
    exact ImmunityAux.factorCommutativity_of_equiv p (QuotientGroup.quotientBot.trans
      (L.equivMapOfInjective ψ H.subtype_injective).symm) h1
  exact residual_transitive p 16 (Or.inl (by norm_num)) φ hφ hsl L hL' hFC e ht htr hns R hR

/-- Lemma 5.4(4), case (b), for `ΓO⁻(16, q)`, from Theorem 5.2(2). -/
theorem lem_5_4_4b_orthogonal_of (h522 : ImmunityAux.Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (Q : QuadraticForm F (Fin 16 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (H : Subgroup (semisimilarityGroup Q)) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H := by
  have hL' : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := by
    rw [← commutator_def]
    exact hL
  let φ : H →* Equiv.Perm (Fin 16 → F) := (semisimilarityGroup Q).subtype.comp H.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp H.subtype_injective
  have hsl : ∀ h, φ h ∈ semilinearGroup F (Fin 16 → F) := fun h => by
    obtain ⟨hadd, σ, -, hsm, -⟩ := h.1.2
    exact ⟨hadd, σ, hsm⟩
  have hFC : FactorCommutativity L (pCore p L) := by
    let ψ : H →* semisimilarityGroup Q := H.subtype
    have h1 := immunity_orthogonal OrthoAux.coreAll h522 p hp F Q hQ hminus (L.map ψ) ⊥
    exact ImmunityAux.factorCommutativity_of_equiv p (QuotientGroup.quotientBot.trans
      (L.equivMapOfInjective ψ H.subtype_injective).symm) h1
  exact residual_transitive p 16 (Or.inl (by norm_num)) φ hφ hsl L hL' hFC e ht htr hns R hR

end CosetCSP
