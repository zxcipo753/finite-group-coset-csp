/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.EngineGroups
import CosetCSP.Proofs.PhaseAClosure

/-!
# Splitting a set of irreducible modules into terminal blocks

Let `N` be a normal subgroup of a finite group `H`, and for every index `x` let `V x` be an
irreducible `𝔽_p[H]`-module on which `N` acts through a solvable group. A set `C` of indices is
*terminal* when an element of `N` that acts trivially on `V u` for one `u ∈ C` acts trivially on
`V x` for every `x ∈ C`. Every finite set of indices splits into terminal blocks by elements of the
group algebra: each block has an element that acts as the identity on the modules of the block and
as zero on the other modules of the set.
-/

open scoped commutatorElement

namespace CosetCSP

namespace BlockAux

section Cores

variable (p : ℕ) [Fact p.Prime] {G G' : Type*} [Group G] [Group G']

instance pCore_normal' : (pCore p G).Normal := by
  have : ∀ A : {A : Subgroup G // A.Normal ∧ IsPGroup p A}, A.1.Normal := fun A => A.2.1
  exact Subgroup.iSup_normal fun A : {A : Subgroup G // A.Normal ∧ IsPGroup p A} => A.1

theorem pCore_isPGroup [Finite G] : IsPGroup p (pCore p G) := by
  have : ∀ A : {A : Subgroup G // A.Normal ∧ IsPGroup p A}, A.1.Normal := fun A => A.2.1
  exact Sylow.iSup_of_normal (fun A : {A : Subgroup G // A.Normal ∧ IsPGroup p A} => A.1)
    fun A => A.2.2

instance pPrimeCore_normal' : (pPrimeCore p G).Normal := by
  have : ∀ A : {A : Subgroup G // A.Normal ∧ (Nat.card A).Coprime p}, A.1.Normal :=
    fun A => A.2.1
  exact Subgroup.iSup_normal
    fun A : {A : Subgroup G // A.Normal ∧ (Nat.card A).Coprime p} => A.1

theorem card_sup_dvd [Finite G] (A B : Subgroup G) [B.Normal] :
    Nat.card (A ⊔ B : Subgroup G) ∣ Nat.card A * Nat.card B := by
  have h1 : Nat.card (A ⊔ B : Subgroup G) =
      Nat.card (B.subgroupOf (A ⊔ B)) * (B.subgroupOf (A ⊔ B)).index :=
    (Subgroup.card_mul_index _).symm
  have h2 : Nat.card (B.subgroupOf (A ⊔ B)) = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have h3 : (B.subgroupOf (A ⊔ B)).index = (B.subgroupOf A).index := by
    have e := QuotientGroup.quotientInfEquivProdNormalQuotient A B
    exact (Nat.card_congr e.toEquiv).symm
  rw [h1, h2, h3, mul_comm]
  exact mul_dvd_mul_right (Subgroup.index_dvd_card _) _

theorem pPrimeCore_coprime [Finite G] : (Nat.card (pPrimeCore p G)).Coprime p := by
  have hfin : Finite (Subgroup G) := inferInstance
  obtain ⟨A, ⟨hAn, hAc⟩, hmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
    {A : Subgroup G | A.Normal ∧ (Nat.card A).Coprime p} ⟨⊥, inferInstance, by simp⟩
  have hle : pPrimeCore p G ≤ A := by
    refine iSup_le fun ⟨B, hBn, hBc⟩ => ?_
    have := hAn
    have := hBn
    have hsup : (Nat.card (B ⊔ A : Subgroup G)).Coprime p :=
      Nat.Coprime.coprime_dvd_left (card_sup_dvd B A) (Nat.Coprime.mul_left hBc hAc)
    have h : ¬ A < B ⊔ A := hmax (B ⊔ A) ⟨inferInstance, hsup⟩
    have e : A = B ⊔ A := (le_sup_right : A ≤ B ⊔ A).eq_of_not_lt h
    exact le_sup_left.trans e.symm.le
  exact Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_le hle) hAc

theorem map_pPrimeCore_le (e : G ≃* G') :
    (pPrimeCore p G).map e.toMonoidHom ≤ pPrimeCore p G' := by
  rw [pPrimeCore, Subgroup.map_iSup]
  refine iSup_le fun ⟨A, hAn, hAc⟩ => ?_
  refine le_iSup (fun B : {B : Subgroup G' // B.Normal ∧ (Nat.card B).Coprime p} => B.1)
    ⟨A.map e.toMonoidHom, hAn.map _ e.surjective, ?_⟩
  have h : Nat.card (A.map e.toMonoidHom) = Nat.card A :=
    (Nat.card_congr (e.subgroupMap A).toEquiv).symm
  rw [h]
  exact hAc

theorem map_pCore_le (e : G ≃* G') [Finite G] :
    (pCore p G).map e.toMonoidHom ≤ pCore p G' := by
  rw [pCore, Subgroup.map_iSup]
  refine iSup_le fun ⟨A, hAn, hAc⟩ => ?_
  exact le_iSup (fun B : {B : Subgroup G' // B.Normal ∧ IsPGroup p B} => B.1)
    ⟨A.map e.toMonoidHom, hAn.map _ e.surjective, hAc.map _⟩

end Cores

variable (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [Finite H] (N : Subgroup H) [N.Normal]
  {X : Type} (V : X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module (ZMod p) (V x)]
  [∀ x, Finite (V x)] (ρ : ∀ x, Representation (ZMod p) H (V x))

/-- The action of `H` on `V x` by units. -/
abbrev unitsAct (x : X) : H →* (Module.End (ZMod p) (V x))ˣ := (ρ x).toHomUnits

/-- The restriction of the actions of `N` to the modules of the block. -/
def blockHom (B : Finset X) : N →* ∀ x : B, (Module.End (ZMod p) (V x.1))ˣ :=
  MonoidHom.pi fun x => (unitsAct p V ρ x.1).comp N.subtype

/-- The group through which `N` acts on the modules of the block. -/
abbrev blockGroup (B : Finset X) : Subgroup (∀ x : B, (Module.End (ZMod p) (V x.1))ˣ) :=
  (blockHom p N V ρ B).range

instance finite_end (x : X) : Finite (Module.End (ZMod p) (V x)) :=
  Finite.of_injective (fun f : Module.End (ZMod p) (V x) => (f : V x → V x)) DFunLike.coe_injective

/-- A set of indices is terminal: acting trivially on one module of the set forces trivial action on
all of them. -/
def Terminal (C : Finset X) : Prop :=
  ∀ u0 ∈ C, ∀ h ∈ N, ρ u0 h = 1 → ∀ x ∈ C, ρ x h = 1

/-- Conjugation by `h` as an automorphism of the block group. -/
def blockConj (B : Finset X) (h : H) : blockGroup p N V ρ B ≃* blockGroup p N V ρ B :=
  let cc : (∀ x : B, (Module.End (ZMod p) (V x.1))ˣ) ≃*
      (∀ x : B, (Module.End (ZMod p) (V x.1))ˣ) :=
    MulAut.conj (fun x : B => unitsAct p V ρ x.1 h)
  (cc.subgroupMap (blockGroup p N V ρ B)).trans (MulEquiv.subgroupCongr (by
    apply le_antisymm
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨⟨h * n.1 * h⁻¹, (inferInstance : N.Normal).conj_mem n.1 n.2 h⟩, ?_⟩
      funext x
      change unitsAct p V ρ x.1 (h * n.1 * h⁻¹) =
        unitsAct p V ρ x.1 h * unitsAct p V ρ x.1 n.1 * (unitsAct p V ρ x.1 h)⁻¹
      rw [map_mul, map_mul, map_inv]
    · rintro _ ⟨n, rfl⟩
      have hn : h⁻¹ * n.1 * h ∈ N := by
        have := (inferInstance : N.Normal).conj_mem n.1 n.2 h⁻¹
        rwa [inv_inv] at this
      refine ⟨blockHom p N V ρ B ⟨h⁻¹ * n.1 * h, hn⟩, ⟨_, rfl⟩, ?_⟩
      funext x
      change unitsAct p V ρ x.1 h * unitsAct p V ρ x.1 (h⁻¹ * n.1 * h) *
        (unitsAct p V ρ x.1 h)⁻¹ = unitsAct p V ρ x.1 n.1
      rw [map_mul, map_mul, map_inv]
      group))

theorem blockConj_val (B : Finset X) (h : H) (m : blockGroup p N V ρ B) (x : B) :
    (blockConj p N V ρ B h m).1 x =
      unitsAct p V ρ x.1 h * m.1 x * (unitsAct p V ρ x.1 h)⁻¹ := rfl

variable (hirr : ∀ x, ∀ W : Submodule (ZMod p) (V x), (∀ h, ∀ v ∈ W, ρ x h v ∈ W) →
  W = ⊥ ∨ W = ⊤)

include hirr

/-- The vectors of `V x` fixed by an `H`-stable subgroup of the block group: either none but zero,
or all of them. -/
theorem fixed_dichotomy (B : Finset X) (x : B) (W : Subgroup (blockGroup p N V ρ B))
    (hW : ∀ h : H, ∀ w ∈ W, blockConj p N V ρ B h w ∈ W) :
    (∀ v : V x.1, (∀ w ∈ W, (w.1 x : Module.End (ZMod p) (V x.1)) v = v) → v = 0) ∨
      ∀ w ∈ W, w.1 x = 1 := by
  let F : Submodule (ZMod p) (V x.1) :=
    { carrier := {v | ∀ w ∈ W, (w.1 x : Module.End (ZMod p) (V x.1)) v = v}
      add_mem' := fun ha hb w hw => by rw [map_add, ha w hw, hb w hw]
      zero_mem' := fun w _ => map_zero _
      smul_mem' := fun a v hv w hw => by rw [map_smul, hv w hw] }
  have hF : ∀ h, ∀ v ∈ F, ρ x.1 h v ∈ F := by
    intro h v hv w hw
    have hw' := hW h⁻¹ w hw
    have e := hv _ hw'
    rw [blockConj_val] at e
    have e1 : (w.1 x : Module.End (ZMod p) (V x.1)) * ρ x.1 h =
        ρ x.1 h * ((unitsAct p V ρ x.1 h⁻¹ * w.1 x * (unitsAct p V ρ x.1 h⁻¹)⁻¹ :
          (Module.End (ZMod p) (V x.1))ˣ) : Module.End (ZMod p) (V x.1)) := by
      have u : w.1 x * unitsAct p V ρ x.1 h = unitsAct p V ρ x.1 h *
          (unitsAct p V ρ x.1 h⁻¹ * w.1 x * (unitsAct p V ρ x.1 h⁻¹)⁻¹) := by
        rw [map_inv, inv_inv]
        group
      exact congrArg Units.val u
    have e2 := congrArg (fun f : Module.End (ZMod p) (V x.1) => f v) e1
    simp only [Module.End.mul_apply] at e2
    rw [e2, e]
  rcases hirr x.1 F hF with h | h
  · refine Or.inl fun v hv => ?_
    have : v ∈ F := hv
    rwa [h, Submodule.mem_bot] at this
  · refine Or.inr fun w hw => Units.ext (LinearMap.ext fun v => ?_)
    have : v ∈ F := h ▸ Submodule.mem_top
    exact this w hw

/-- The block group has no non-trivial normal `p`-subgroup. -/
theorem pCore_blockGroup (B : Finset X) : pCore p (blockGroup p N V ρ B) = ⊥ := by
  have hp : p.Prime := Fact.out
  set P := pCore p (blockGroup p N V ρ B) with hP
  have hinv : ∀ h : H, ∀ w ∈ P, blockConj p N V ρ B h w ∈ P := fun h w hw =>
    map_pCore_le p (blockConj p N V ρ B h) ⟨w, hw, rfl⟩
  refine (Subgroup.eq_bot_iff_forall P).mpr fun w hw => Subtype.ext (funext fun x => ?_)
  rcases fixed_dichotomy p N V ρ hirr B x P hinv with h | h
  swap
  · exact h w hw
  rcases subsingleton_or_nontrivial (V x.1) with hs | hs
  · exact Units.ext (LinearMap.ext fun v => Subsingleton.elim _ _)
  exfalso
  let : MulAction P (V x.1) :=
    { smul := fun g v => (g.1.1 x : Module.End (ZMod p) (V x.1)) v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hdvd : p ∣ Nat.card (V x.1) := by
    have : Module.Finite (ZMod p) (V x.1) := Module.Finite.of_finite
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V x.1)
    have h2 : 0 < Module.finrank (ZMod p) (V x.1) := Module.finrank_pos
    rw [h1, Nat.card_zmod]
    exact dvd_pow_self p h2.ne'
  have h0 : (0 : V x.1) ∈ MulAction.fixedPoints P (V x.1) := fun g => map_zero _
  obtain ⟨v, hv, hne⟩ := (pCore_isPGroup p :
    IsPGroup p P).exists_fixed_point_of_prime_dvd_card_of_fixed_point (V x.1) hdvd h0
  refine hne (h v fun g hg => ?_).symm
  exact hv ⟨g, hg⟩

variable (hsolv : ∀ x, Group.IsSolvable (N.map (unitsAct p V ρ x)))

include hsolv

omit hirr in
theorem blockGroup_solvable (B : Finset X) : Group.IsSolvable (blockGroup p N V ρ B) := by
  have : ∀ x : B, Group.IsSolvable (N.map (unitsAct p V ρ x.1)) := fun x => hsolv x.1
  have hm : ∀ m : blockGroup p N V ρ B, ∀ x : B, m.1 x ∈ N.map (unitsAct p V ρ x.1) := by
    rintro ⟨_, n, rfl⟩ x
    exact ⟨n.1, n.2, rfl⟩
  let f : blockGroup p N V ρ B →* ∀ x : B, N.map (unitsAct p V ρ x.1) :=
    MonoidHom.pi fun x =>
      ((Pi.evalMonoidHom (fun x : B => (Module.End (ZMod p) (V x.1))ˣ) x).comp
        (blockGroup p N V ρ B).subtype).codRestrict _ fun m => hm m x
  refine PhaseAAux.solvable_of_separating (fun x : B => N.map (unitsAct p V ρ x.1))
    (fun x => (Pi.evalMonoidHom _ x).comp f) fun y hy => ?_
  exact Subtype.ext (funext fun x => congrArg Subtype.val (hy x))

/-- A set that is not terminal splits, by an element of the group algebra, into two non-empty
parts. -/
theorem exists_split_block (B : Finset X) (hB : ¬ Terminal p N V ρ B) :
    ∃ (P : X → Prop) (_ : DecidablePred P) (a : MonoidAlgebra (ZMod p) H),
      (∃ x ∈ B, P x) ∧ (∃ x ∈ B, ¬ P x) ∧
      (∀ x ∈ B, P x → (ρ x).asAlgebraHom a = 1) ∧
      (∀ x ∈ B, ¬ P x → (ρ x).asAlgebraHom a = 0) := by
  classical
  have hp : p.Prime := Fact.out
  set M := blockGroup p N V ρ B with hM
  have hsol := blockGroup_solvable p N V ρ hsolv B
  have hcore := pCore_blockGroup p N V ρ hirr B
  set L := pPrimeCore p M with hL
  have hLinv : ∀ h : H, ∀ w ∈ L, blockConj p N V ρ B h w ∈ L := fun h w hw =>
    map_pPrimeCore_le p (blockConj p N V ρ B h) ⟨w, hw, rfl⟩
  let Ker : B → Subgroup M := fun x =>
    L ⊓ ((Pi.evalMonoidHom (fun x : B => (Module.End (ZMod p) (V x.1))ˣ) x).comp
      M.subtype).ker
  have hKmem : ∀ x : B, ∀ w : M, w ∈ Ker x ↔ w ∈ L ∧ w.1 x = 1 := fun _ _ => Iff.rfl
  by_cases hdiff : ∃ y z : B, ¬ Ker y ≤ Ker z
  · obtain ⟨y, z, hyz⟩ := hdiff
    set W := Ker y with hW
    have : Fintype W := Fintype.ofFinite _
    have hcard : (Nat.card W : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have h1 : (Nat.card W).Coprime p :=
        Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_le (inf_le_left : W ≤ L))
          (pPrimeCore_coprime p)
      have h2 : p ∣ 1 := h1 ▸ Nat.dvd_gcd h dvd_rfl
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hlift : ∀ w : W, ∃ n : N, blockHom p N V ρ B n = w.1.1 := fun w => w.1.2
    choose lift hl using hlift
    let a : MonoidAlgebra (ZMod p) H :=
      (Nat.card W : ZMod p)⁻¹ • ∑ w : W, MonoidAlgebra.of (ZMod p) H (lift w).1
    have ha : ∀ x : B, (ρ x.1).asAlgebraHom a =
        (Nat.card W : ZMod p)⁻¹ • ∑ w : W, (w.1.1 x : Module.End (ZMod p) (V x.1)) := by
      intro x
      change (ρ x.1).asAlgebraHom
        ((Nat.card W : ZMod p)⁻¹ • ∑ w : W, MonoidAlgebra.of (ZMod p) H (lift w).1) = _
      rw [map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
      rw [Representation.asAlgebraHom_of]
      exact congrArg Units.val (congrFun (hl w) x)
    have hWinv : ∀ h : H, ∀ w ∈ W, blockConj p N V ρ B h w ∈ W := by
      intro h w hw
      obtain ⟨hwL, hw1⟩ := (hKmem y w).mp hw
      refine (hKmem y _).mpr ⟨hLinv h w hwL, ?_⟩
      rw [blockConj_val, hw1, mul_one, mul_inv_cancel]
    have hone : ∀ x : B, W ≤ Ker x → (ρ x.1).asAlgebraHom a = 1 := by
      intro x hx
      rw [ha]
      have h1 : ∀ w : W, (w.1.1 x : Module.End (ZMod p) (V x.1)) = 1 := fun w => by
        rw [((hKmem x _).mp (hx w.2)).2, Units.val_one]
      rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    have hzero : ∀ x : B, ¬ W ≤ Ker x → (ρ x.1).asAlgebraHom a = 0 := by
      intro x hx
      rcases fixed_dichotomy p N V ρ hirr B x W hWinv with h | h
      swap
      · exact absurd (fun w hw => (hKmem x w).mpr
          ⟨(inf_le_left : W ≤ L) hw, h w hw⟩) hx
      refine LinearMap.ext fun v => h _ fun w0 hw0 => ?_
      have e : (w0.1 x : Module.End (ZMod p) (V x.1)) * (ρ x.1).asAlgebraHom a =
          (ρ x.1).asAlgebraHom a := by
        rw [ha, mul_smul_comm, Finset.mul_sum]
        refine congrArg _ ?_
        refine Fintype.sum_equiv (Equiv.mulLeft (⟨w0, hw0⟩ : W)) _ _ fun w => ?_
        rfl
      exact congrArg (fun f : Module.End (ZMod p) (V x.1) => f v) e
    refine ⟨fun x => ∃ hx : x ∈ B, W ≤ Ker ⟨x, hx⟩, inferInstance, a,
      ⟨y.1, y.2, y.2, le_rfl⟩, ⟨z.1, z.2, fun ⟨_, h⟩ => hyz h⟩, fun x hx hP => ?_,
      fun x hx hP => ?_⟩
    · obtain ⟨_, h⟩ := hP
      exact hone ⟨x, hx⟩ h
    · exact hzero ⟨x, hx⟩ fun h => hP ⟨hx, h⟩
  · exfalso
    refine hB fun u0 hu0 h hh h0 x hx => ?_
    have hsame : ∀ y z : B, Ker y ≤ Ker z := fun y z =>
      not_not.mp fun hn => hdiff ⟨y, z, hn⟩
    set m : M := ⟨blockHom p N V ρ B ⟨h, hh⟩, ⟨_, rfl⟩⟩ with hm
    have hm0 : m.1 ⟨u0, hu0⟩ = 1 := Units.ext h0
    have hmtriv : m = 1 := by
      by_cases hbot : L = ⊥
      · have h1 := lem_4_6_1_proved p M hcore
        rw [← hL, hbot] at h1
        have h2 : m ∈ Subgroup.centralizer ((⊥ : Subgroup M) : Set M) :=
          Subgroup.mem_centralizer_iff.mpr fun g hg => by
            rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hg
            rw [hg, one_mul, mul_one]
        exact Subgroup.mem_bot.mp (h1 h2)
      have hmL : m ∈ L := by
        refine lem_4_6_1_proved p M hcore (Subgroup.mem_centralizer_iff.mpr fun n hn => ?_)
        have hcL : ⁅m, n⁆ ∈ L := by
          rw [commutatorElement_def]
          exact mul_mem ((inferInstance : L.Normal).conj_mem n hn m) (inv_mem hn)
        have hc0 : ⁅m, n⁆.1 ⟨u0, hu0⟩ = 1 := by
          change ⁅m.1 ⟨u0, hu0⟩, n.1 ⟨u0, hu0⟩⁆ = 1
          rw [hm0, commutatorElement_one_left]
        have hK : ⁅m, n⁆ ∈ Ker ⟨u0, hu0⟩ := (hKmem _ _).mpr ⟨hcL, hc0⟩
        have h1 : ⁅m, n⁆ = 1 := Subtype.ext (funext fun z =>
          ((hKmem z _).mp (hsame ⟨u0, hu0⟩ z hK)).2)
        exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
      have hK : m ∈ Ker ⟨u0, hu0⟩ := (hKmem _ _).mpr ⟨hmL, hm0⟩
      exact Subtype.ext (funext fun z => ((hKmem z _).mp (hsame ⟨u0, hu0⟩ z hK)).2)
    have h1 : m.1 ⟨x, hx⟩ = 1 := by rw [hmtriv]; rfl
    exact congrArg Units.val h1

/-- Every finite set of indices splits into terminal blocks: there are elements of the group
algebra, one for each block, acting on the modules of the set as the identity on the block and as
zero elsewhere. -/
theorem exists_blocks (B : Finset X) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (blk : X → I)
      (e : I → MonoidAlgebra (ZMod p) H),
      (∀ x ∈ B, ∀ i, (ρ x).asAlgebraHom (e i) = if blk x = i then 1 else 0) ∧
      (∀ i, Terminal p N V ρ (B.filter fun x => blk x = i)) := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases hT : Terminal p N V ρ B
    · refine ⟨Unit, inferInstance, inferInstance, fun _ => (), fun _ => 1, fun x _ i => ?_,
        fun i => ?_⟩
      · rw [map_one, if_pos (Subsingleton.elim _ _)]
      · have : (B.filter fun _ => () = i) = B :=
          Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
        rwa [this]
    obtain ⟨P, hPd, a, ⟨y, hy, hPy⟩, ⟨z, hz, hPz⟩, h1, h0⟩ :=
      exists_split_block p N V ρ hirr hsolv B hT
    have s1 : B.filter P ⊂ B :=
      Finset.filter_ssubset.mpr ⟨z, hz, hPz⟩
    have s2 : (B.filter fun x => ¬ P x) ⊂ B :=
      Finset.filter_ssubset.mpr ⟨y, hy, not_not.mpr hPy⟩
    obtain ⟨I1, _, _, b1, e1, he1, ht1⟩ := ih _ s1
    obtain ⟨I2, _, _, b2, e2, he2, ht2⟩ := ih _ s2
    refine ⟨I1 ⊕ I2, inferInstance, inferInstance,
      fun x => if P x then Sum.inl (b1 x) else Sum.inr (b2 x),
      Sum.elim (fun i => a * e1 i) (fun i => (1 - a) * e2 i), fun x hx i => ?_, fun i => ?_⟩
    · cases i with
      | inl i =>
        rw [Sum.elim_inl, map_mul]
        beta_reduce
        by_cases hP : P x
        · rw [h1 x hx hP, one_mul, he1 x (Finset.mem_filter.mpr ⟨hx, hP⟩), if_pos hP]
          exact if_congr Sum.inl_injective.eq_iff.symm rfl rfl
        · rw [h0 x hx hP, zero_mul, if_neg hP, if_neg Sum.inr_ne_inl]
      | inr i =>
        rw [Sum.elim_inr, map_mul, map_sub, map_one]
        beta_reduce
        by_cases hP : P x
        · rw [h1 x hx hP, sub_self, zero_mul, if_pos hP, if_neg Sum.inl_ne_inr]
        · rw [h0 x hx hP, sub_zero, one_mul, he2 x (Finset.mem_filter.mpr ⟨hx, hP⟩), if_neg hP]
          exact if_congr Sum.inr_injective.eq_iff.symm rfl rfl
    · cases i with
      | inl i =>
        have : (B.filter fun x => (if P x then Sum.inl (b1 x) else Sum.inr (b2 x)) =
            (Sum.inl i : I1 ⊕ I2)) = (B.filter P).filter fun x => b1 x = i := by
          ext x
          simp only [Finset.mem_filter]
          by_cases hP : P x
          · simp [hP]
          · simp [hP]
        rw [this]
        exact ht1 i
      | inr i =>
        have : (B.filter fun x => (if P x then Sum.inl (b1 x) else Sum.inr (b2 x)) =
            (Sum.inr i : I1 ⊕ I2)) =
              (B.filter fun x => ¬ P x).filter fun x => b2 x = i := by
          ext x
          simp only [Finset.mem_filter]
          by_cases hP : P x
          · simp [hP]
          · simp [hP]
        rw [this]
        exact ht2 i

/-- When `N` acts on all the modules of a set through isomorphic groups, and non-trivially on one of
them, the largest normal subgroup of order prime to `p` of the block group moves every non-zero
vector of every module: only zero is fixed. -/
theorem fixed_pPrimeCore_eq_zero (B : Finset X)
    (hiso : ∀ x ∈ B, ∀ y ∈ B, Nonempty
      (N.map (unitsAct p V ρ x) ≃* N.map (unitsAct p V ρ y)))
    (hne : blockGroup p N V ρ B ≠ ⊥) (x : B) (v : V x.1)
    (hv : ∀ w ∈ pPrimeCore p (blockGroup p N V ρ B),
      (w.1 x : Module.End (ZMod p) (V x.1)) v = v) : v = 0 := by
  classical
  set M := blockGroup p N V ρ B with hM
  -- the images of `N` are non-trivial
  have hnt : Nontrivial (N.map (unitsAct p V ρ x.1)) := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    intro hbot
    refine hne ((Subgroup.eq_bot_iff_forall M).mpr ?_)
    rintro _ ⟨n, rfl⟩
    funext y
    have hy : Subsingleton (N.map (unitsAct p V ρ y.1)) := by
      obtain ⟨e⟩ := hiso x.1 x.2 y.1 y.2
      have : Subsingleton (N.map (unitsAct p V ρ x.1)) := by
        rw [hbot]
        infer_instance
      exact e.symm.toEquiv.subsingleton
    have h1 : (⟨unitsAct p V ρ y.1 n.1, ⟨n.1, n.2, rfl⟩⟩ : N.map (unitsAct p V ρ y.1)) = 1 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val h1
  -- the projections of the block group
  have hm : ∀ m : M, ∀ y : B, m.1 y ∈ N.map (unitsAct p V ρ y.1) := by
    rintro ⟨_, n, rfl⟩ y
    exact ⟨n.1, n.2, rfl⟩
  let A := N.map (unitsAct p V ρ x.1)
  have : Group.IsSolvable A := hsolv x.1
  have hA : pCore p A = ⊥ := by
    -- the image at `x` is the block group of the single index `x`
    let ev : blockGroup p N V ρ {x.1} →* A :=
      ((Pi.evalMonoidHom (fun y : ({x.1} : Finset X) => (Module.End (ZMod p) (V y.1))ˣ)
        ⟨x.1, Finset.mem_singleton_self _⟩).comp (blockGroup p N V ρ {x.1}).subtype).codRestrict
        A (by
          rintro ⟨_, n, rfl⟩
          exact ⟨n.1, n.2, rfl⟩)
    have evinj : Function.Injective ev := by
      intro a b hab
      refine Subtype.ext (funext fun y => ?_)
      have hy : y = ⟨x.1, Finset.mem_singleton_self _⟩ :=
        Subtype.ext (Finset.mem_singleton.mp y.2)
      rw [hy]
      exact congrArg Subtype.val hab
    have evsurj : Function.Surjective ev := by
      rintro ⟨_, n, hn, rfl⟩
      exact ⟨⟨blockHom p N V ρ {x.1} ⟨n, hn⟩, ⟨_, rfl⟩⟩, rfl⟩
    let e := MulEquiv.ofBijective ev ⟨evinj, evsurj⟩
    refine le_bot_iff.mp fun a ha => ?_
    have h1 := map_pCore_le p e.symm ⟨a, ha, rfl⟩
    rw [pCore_blockGroup p N V ρ hirr {x.1}, Subgroup.mem_bot] at h1
    change e.symm a = 1 at h1
    have h2 := congrArg e h1
    rwa [map_one, MulEquiv.apply_symm_apply] at h2
  have hψ : ∀ y : B, Nonempty (N.map (unitsAct p V ρ y.1) ≃* A) := fun y => hiso y.1 y.2 x.1 x.2
  let ψ : ∀ y : B, N.map (unitsAct p V ρ y.1) ≃* A := fun y => Classical.choice (hψ y)
  let f : M →* ∀ _ : B, A := MonoidHom.pi fun y => (ψ y).toMonoidHom.comp
    (((Pi.evalMonoidHom (fun y : B => (Module.End (ZMod p) (V y.1))ˣ) y).comp
      M.subtype).codRestrict _ fun m => hm m y)
  have finj : Function.Injective f := by
    intro a b hab
    refine Subtype.ext (funext fun y => ?_)
    have h1 := congrFun hab y
    exact congrArg Subtype.val ((ψ y).injective h1)
  let Q : Subgroup (∀ _ : B, A) := f.range
  let fe : M ≃* Q := MonoidHom.ofInjective finj
  have hQ : ∀ y : B, Function.Surjective (fun q : Q => (q : ∀ _ : B, A) y) := by
    intro y a
    obtain ⟨n, hn, e⟩ := ((ψ y).symm a).2
    refine ⟨fe ⟨blockHom p N V ρ B ⟨n, hn⟩, ⟨_, rfl⟩⟩, ?_⟩
    change ψ y _ = a
    have : (⟨(blockHom p N V ρ B ⟨n, hn⟩) y, ⟨n, hn, rfl⟩⟩ :
        N.map (unitsAct p V ρ y.1)) = (ψ y).symm a := Subtype.ext e
    exact (congrArg (ψ y) this).trans ((ψ y).apply_symm_apply a)
  obtain ⟨n, hn, hnx⟩ := lem_3_5_1_proved p (fun _ : B => A) hA (fun _ => MulEquiv.refl A) Q hQ x
  have hn' : fe.symm n ∈ pPrimeCore p M := map_pPrimeCore_le p fe.symm ⟨n, hn, rfl⟩
  have hinv : ∀ h : H, ∀ w ∈ pPrimeCore p M,
      blockConj p N V ρ B h w ∈ pPrimeCore p M := fun h w hw =>
    map_pPrimeCore_le p (blockConj p N V ρ B h) ⟨w, hw, rfl⟩
  rcases fixed_dichotomy p N V ρ hirr B x (pPrimeCore p M) hinv with h | h
  · exact h v hv
  · refine absurd ?_ hnx
    have h1 := h _ hn'
    have h2 : f (fe.symm n) = n.1 := by
      have := congrArg Subtype.val (fe.apply_symm_apply n)
      exact this
    rw [← h2]
    change ψ x _ = 1
    have : (⟨(fe.symm n).1 x, hm _ x⟩ : N.map (unitsAct p V ρ x.1)) = 1 := Subtype.ext h1
    exact (congrArg (ψ x) this).trans (map_one _)

end BlockAux

end CosetCSP
