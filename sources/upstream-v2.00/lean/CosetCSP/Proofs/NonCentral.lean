/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.CentralCover
import CosetCSP.Proofs.RadicalSetup
import CosetCSP.Proofs.PGroupOverPhaseB

/-!
# The non-central step: a kernel which a monolith lift does not centralize

`noncentral_step_proved : NonCentralStep`, from `noncentral_step_mixed`, which asks nothing at the
prime of the slot data of the groups already solved. The group `K` has a minimal normal elementary
abelian `p`-subgroup `Z`, and some perfect monolith lift of `K` does not centralize `Z`. In shifted
form the
new variables are grouped by the module which the group `H̄` of quotient solutions sees on `Z`. For
one class pick a variable `u₀` and the perfect group `L` of the class of a slot of `u₀` whose lift
moves `Z`. An element `ω` of the augmentation ideal of `L` acts as the identity on the modules of
the class. Pin `u₀`: the pinned solution lies in the kernels of all slots of the class, so its
commutators with lifts of elements of `L` act trivially on every `Z`, because a monolith lift
commutes with its slot kernel modulo `O_p`. These single commutators already give the part of `z*`
on the class.
-/

open scoped commutatorElement Pointwise

namespace CosetCSP

namespace NonCentralAux

open SlotAux RadicalAux SupportAux CoherentLiftAux CentralCoverAux

/-! ## Separating one module from the others -/

/-- Among finitely many finite simple modules, one element of the ring acts as the identity on those
isomorphic to a given one and as zero on the others. -/
theorem exists_separating {R : Type*} [Ring R] {I : Type*} [Finite I] (M : I → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, IsSimpleModule R (M i)]
    [∀ i, Finite (M i)] (i0 : I) :
    ∃ e : R, ∀ i, (Nonempty (M i ≃ₗ[R] M i0) → ∀ m : M i, e • m = m) ∧
      (¬ Nonempty (M i ≃ₗ[R] M i0) → ∀ m : M i, e • m = 0) := by
  classical
  cases nonempty_fintype I
  let P : I → Prop := fun i => Nonempty (M i ≃ₗ[R] M i0)
  let f : (∀ i, M i) →+ (∀ i, M i) := AddMonoidHom.mk' (fun n i => if P i then n i else 0)
    fun a b => by
      funext i
      by_cases h : P i
      · simp only [Pi.add_apply, ite_eq_left h]
      · simp only [Pi.add_apply, ite_eq_right h, add_zero]
  have hf : ∀ (n : ∀ i, M i) i, f n i = if P i then n i else 0 := fun _ _ => rfl
  have key : ∀ (g : Module.End R (∀ i, M i)) (n : ∀ i, M i), f (g n) = g (f n) := by
    intro g n
    funext i
    let φ : ∀ j, M j →ₗ[R] M i := fun j =>
      (LinearMap.proj i).comp (g.comp (LinearMap.single R M j))
    have expand : ∀ m : ∀ i, M i, g m i = ∑ j, φ j (m j) := by
      intro m
      conv_lhs => rw [← Finset.univ_sum_single m]
      rw [map_sum, Finset.sum_apply]
      rfl
    have term : ∀ j, (if P i then φ j (n j) else 0) = φ j (f n j) := by
      intro j
      rcases (φ j).bijective_or_eq_zero with h | h
      · have iso : Nonempty (M j ≃ₗ[R] M i) := ⟨LinearEquiv.ofBijective (φ j) h⟩
        have same : P i ↔ P j := by
          obtain ⟨a⟩ := iso
          exact ⟨fun ⟨b⟩ => ⟨a.trans b⟩, fun ⟨b⟩ => ⟨a.symm.trans b⟩⟩
        rw [hf]
        by_cases hi : P i
        · rw [ite_eq_left hi, ite_eq_left (same.mp hi)]
        · rw [ite_eq_right hi, ite_eq_right fun h => hi (same.mpr h), map_zero]
      · rw [h]
        simp
    rw [hf, expand, expand]
    rw [← Finset.sum_congr rfl fun j _ => term j]
    split_ifs
    · rfl
    · rw [Finset.sum_const_zero]
  let F : Module.End (Module.End R (∀ i, M i)) (∀ i, M i) :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g n => key g n }
  have : Fintype (∀ i, M i) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := jacobson_density (R := R) F Finset.univ
  have act : ∀ i (m : M i), e • m = if P i then m else 0 := by
    intro i m
    have h := congrFun (he (Pi.single i m) (Finset.mem_univ _)) i
    change f (Pi.single i m) i = e • (Pi.single i m : ∀ i, M i) i at h
    rw [hf, Pi.single_eq_same] at h
    exact h.symm
  exact ⟨e, fun i => ⟨fun h m => (act i m).trans (ite_eq_left h),
    fun h m => (act i m).trans (ite_eq_right h)⟩⟩

/-- Finitely many irreducible representations on one finite space, sorted into classes: the group
algebra sees no difference inside a class, and for every class one element acts as the identity on
it and as zero outside. -/
theorem exists_classes {H V I : Type} [Group H] [Finite I] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]
    (ρ : I → Representation (ZMod p) H V)
    (hirr : ∀ i, ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ i g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ s : Setoid I,
      (∀ i j, s.r i j → ∀ a, (ρ j).asAlgebraHom a = 1 → (ρ i).asAlgebraHom a = 1) ∧
      ∀ j, ∃ e, ∀ i, (s.r i j → (ρ i).asAlgebraHom e = 1) ∧
        (¬ s.r i j → (ρ i).asAlgebraHom e = 0) := by
  classical
  have simple : ∀ i, IsSimpleModule (MonoidAlgebra (ZMod p) H) (ρ i).asModule := by
    intro i
    refine (Representation.irreducible_iff_isSimpleModule_asModule (ρ i)).mp ?_
    have : Nontrivial (Subrepresentation (ρ i)) := by
      refine ⟨⊥, ⊤, fun h => ?_⟩
      have h' := congrArg Subrepresentation.toSubmodule h
      exact bot_ne_top (α := Submodule (ZMod p) V) h'
    refine ⟨fun W => ?_⟩
    rcases hirr i W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  have : ∀ i, Finite (ρ i).asModule := fun _ => inferInstanceAs (Finite V)
  let s : Setoid I :=
    ⟨fun i j => Nonempty ((ρ i).asModule ≃ₗ[MonoidAlgebra (ZMod p) H] (ρ j).asModule),
      fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨a⟩ => ⟨a.symm⟩, fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩
  have act : ∀ i (a : MonoidAlgebra (ZMod p) H) (m : (ρ i).asModule),
      (ρ i).asModuleEquiv (a • m) = (ρ i).asAlgebraHom a ((ρ i).asModuleEquiv m) :=
    fun i a m => (ρ i).asModuleEquiv_map_smul a m
  have one : ∀ i (a : MonoidAlgebra (ZMod p) H),
      (ρ i).asAlgebraHom a = 1 ↔ ∀ m : (ρ i).asModule, a • m = m := by
    intro i a
    constructor
    · intro h m
      apply (ρ i).asModuleEquiv.injective
      rw [act, h, Module.End.one_apply]
    · intro h
      refine LinearMap.ext fun v => ?_
      have := act i a ((ρ i).asModuleEquiv.symm v)
      rw [h, LinearEquiv.apply_symm_apply] at this
      exact this.symm
  refine ⟨s, fun i j h a ha => ?_, fun j => ?_⟩
  · obtain ⟨φ⟩ := h
    refine (one i a).mpr fun m => φ.injective ?_
    rw [map_smul]
    exact (one j a).mp ha (φ m)
  · have := simple
    obtain ⟨e, he⟩ := exists_separating (R := MonoidAlgebra (ZMod p) H)
      (fun i => (ρ i).asModule) j
    refine ⟨e, fun i => ⟨fun h => (one i e).mpr ((he i).1 h), fun h => ?_⟩⟩
    refine LinearMap.ext fun v => ?_
    have := act i e ((ρ i).asModuleEquiv.symm v)
    rw [(he i).2 h, map_zero, LinearEquiv.apply_symm_apply] at this
    exact this.symm

/-! ## The slots on a quotient domain -/

/-- What the slot data of a model group give to the class groups. -/
structure BaseOK {Y : Type} [Group Y] (S : SlotData Y) : Prop where
  kernel_injective : Function.Injective S.kernel
  phaseB : ∀ j, IsPhaseB (Y ⧸ S.kernel j)
  monolithic : ∀ j, IsMonolithic (Y ⧸ S.kernel j)
  nonabelian : ∀ j, ¬ ∀ a ∈ socle (Y ⧸ S.kernel j), ∀ b ∈ socle (Y ⧸ S.kernel j), a * b = b * a
  phaseA : IsPhaseA (Y ⧸ S.aux)
  phaseA_slot : ∀ j, IsPhaseA ((Y ⧸ S.kernel j) ⧸ socle (Y ⧸ S.kernel j))
  solvable : Group.IsSolvable (S.total ⊓ S.aux : Subgroup Y)

theorem baseOK_of {p : ℕ} {Y : Type} [Group Y] {S : SlotData Y} {C : GroupClass}
    (h : S.Hypothesis3 p C) : BaseOK S :=
  ⟨h.kernel_injective, h.phaseB, h.monolithic, h.nonabelian, h.phaseA_aux, h.phaseA_slot,
    h.solvable_total_aux⟩

/-- The slot map from `Y ⧸ W`, for `W` in all slot kernels and in `A`. -/
def slotHom {Y : Type} [Group Y] (S : SlotData Y) (W : Subgroup Y) [W.Normal]
    (hW : W ≤ S.total ⊓ S.aux) (j : Fin S.count) : Y ⧸ W →* Y ⧸ S.kernel j :=
  QuotientGroup.lift W (QuotientGroup.mk' (S.kernel j))
    (by
      rw [QuotientGroup.ker_mk']
      exact hW.trans (inf_le_left.trans (iInf_le _ j)))

theorem slotHom_mk {Y : Type} [Group Y] (S : SlotData Y) (W : Subgroup Y) [W.Normal]
    (hW : W ≤ S.total ⊓ S.aux) (j : Fin S.count) (y : Y) :
    slotHom S W hW j (QuotientGroup.mk' W y) = QuotientGroup.mk' (S.kernel j) y :=
  rfl

/-- The slots that a group `D` receives from an isomorphism onto a quotient `Y ⧸ W`, where `W` lies
in all slot kernels and in `A`. The central subgroup is trivial. -/
@[reducible] noncomputable def baseOfSlots {Y : Type} [Group Y] [Finite Y] (S : SlotData Y)
    (W : Subgroup Y) [W.Normal] (hW : W ≤ S.total ⊓ S.aux) (ok : BaseOK S) {D : Type} [Group D]
    (θ : D ≃* Y ⧸ W) : SlotBase D where
  Z := ⊥
  Z_normal := inferInstance
  Z_comm a ha b _ := by rw [Subgroup.mem_bot.mp ha, one_mul, mul_one]
  A := (S.aux.map (QuotientGroup.mk' W)).comap θ.toMonoidHom
  A_normal :=
    have := Subgroup.Normal.map (H := S.aux) inferInstance (QuotientGroup.mk' W)
      (QuotientGroup.mk'_surjective W)
    inferInstance
  Z_le_A := bot_le
  phaseA := by
    have := Subgroup.Normal.map (H := S.aux) inferInstance (QuotientGroup.mk' W)
      (QuotientGroup.mk'_surjective W)
    let A := (S.aux.map (QuotientGroup.mk' W)).comap θ.toMonoidHom
    let g : Y →* D ⧸ A :=
      (QuotientGroup.mk' A).comp (θ.symm.toMonoidHom.comp (QuotientGroup.mk' W))
    have hg : S.aux ≤ g.ker := fun y hy => by
      refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_comap.mpr ?_)
      change θ (θ.symm (QuotientGroup.mk' W y)) ∈ S.aux.map (QuotientGroup.mk' W)
      rw [θ.apply_symm_apply]
      exact Subgroup.mem_map_of_mem _ hy
    refine phaseA_of_surjective (QuotientGroup.lift S.aux g hg)
      (QuotientGroup.lift_surjective_of_surjective _ _ ?_ _) ok.phaseA
    exact (QuotientGroup.mk'_surjective A).comp
      (θ.symm.surjective.comp (QuotientGroup.mk'_surjective W))
  count := S.count
  Kt j := Y ⧸ S.kernel j
  group _ := inferInstance
  finite _ := inferInstance
  map j := (slotHom S W hW j).comp θ.toMonoidHom
  map_surjective j := by
    have h : Function.Surjective (slotHom S W hW j) := fun c => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (S.kernel j) c
      exact ⟨QuotientGroup.mk' W y, rfl⟩
    exact h.comp θ.surjective
  Z_le_ker _ := bot_le
  ker_injective j j' h := by
    have le : ∀ i i' : Fin S.count,
        (∀ d : D, slotHom S W hW i (θ d) = 1 → slotHom S W hW i' (θ d) = 1) →
        S.kernel i ≤ S.kernel i' := by
      intro i i' h y hy
      have h1 := h (θ.symm (QuotientGroup.mk' W y))
      rw [θ.apply_symm_apply, slotHom_mk, slotHom_mk] at h1
      exact (QuotientGroup.eq_one_iff y).mp (h1 ((QuotientGroup.eq_one_iff y).mpr hy))
    refine ok.kernel_injective (le_antisymm (le j j' fun d hd => ?_) (le j' j fun d hd => ?_))
    · exact (SetLike.ext_iff.mp h d).mp hd
    · exact (SetLike.ext_iff.mp h d).mpr hd
  phaseB := ok.phaseB
  monolithic := ok.monolithic
  nonabelian := ok.nonabelian
  solvable := by
    let R : Subgroup (Y ⧸ W) := (S.total ⊓ S.aux).map (QuotientGroup.mk' W)
    have : Group.IsSolvable (S.total ⊓ S.aux : Subgroup Y) := ok.solvable
    have hR : Group.IsSolvable R := Group.isSolvable_of_surjective
      ((QuotientGroup.mk' W).subgroupMap_surjective (S.total ⊓ S.aux))
    let T : Subgroup D := (S.aux.map (QuotientGroup.mk' W)).comap θ.toMonoidHom ⊓
      ⨅ j, ((slotHom S W hW j).comp θ.toMonoidHom).ker
    have mem : ∀ a : T, θ a.1 ∈ R := fun a => by
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp a.2
      have h1' : θ a.1 ∈ S.aux.map (QuotientGroup.mk' W) := h1
      obtain ⟨y, hy, e⟩ := h1'
      refine ⟨y, Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun j => ?_, hy⟩, e⟩
      have h3 : slotHom S W hW j (θ a.1) = 1 :=
        MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp h2 j)
      rw [← e, slotHom_mk] at h3
      exact (QuotientGroup.eq_one_iff y).mp h3
    let f : T →* R := (θ.toMonoidHom.comp T.subtype).codRestrict R mem
    exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b h =>
      Subtype.ext (θ.injective (congrArg Subtype.val h))

/-- A perfect subgroup of `D` which satisfies the conditions of the slot `j` lifts into the perfect
monolith lift of the model. -/
theorem exists_lift_monolith {Y : Type} [Group Y] [Finite Y] (S : SlotData Y)
    (W : Subgroup Y) [W.Normal] (hW : W ≤ S.total ⊓ S.aux) (ok : BaseOK S) {D : Type} [Group D]
    [Finite D] (θ : D ≃* Y ⧸ W) (j : Fin S.count) (M : Subgroup D) (hM : ⁅M, M⁆ = M)
    (h1 : M ≤ (socle ((baseOfSlots S W hW ok θ).Kt j)).comap
      ((baseOfSlots S W hW ok θ).map j))
    (h2 : M ≤ (baseOfSlots S W hW ok θ).A)
    (h3 : ∀ j', j' ≠ j → M ≤ ((baseOfSlots S W hW ok θ).map j').ker) :
    ∃ N : Subgroup Y, N ≤ S.monolithLift j ∧
      N.map (QuotientGroup.mk' W) = M.map θ.toMonoidHom := by
  have perf : ⁅M.map θ.toMonoidHom, M.map θ.toMonoidHom⁆ = M.map θ.toMonoidHom :=
    LiftAux.map_perfect hM _
  obtain ⟨N, hN, hmap⟩ := exists_perfect_over (QuotientGroup.mk' W) perf
    (fun c _ => QuotientGroup.mk'_surjective W c)
  refine ⟨N, ?_, hmap⟩
  let E : Subgroup Y := (socle (Y ⧸ S.kernel j)).comap (QuotientGroup.mk' (S.kernel j)) ⊓
    S.aux ⊓ ⨅ (j' : Fin S.count) (_ : j' ≠ j), S.kernel j'
  have le : N ≤ E := by
    intro n hn
    have : QuotientGroup.mk' W n ∈ M.map θ.toMonoidHom := hmap ▸ Subgroup.mem_map_of_mem _ hn
    obtain ⟨m, hm, e⟩ := this
    have e' : θ m = QuotientGroup.mk' W n := e
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨?_, ?_⟩,
      Subgroup.mem_iInf.mpr fun j' => Subgroup.mem_iInf.mpr fun hj => ?_⟩
    · have h : slotHom S W hW j (θ m) ∈ socle (Y ⧸ S.kernel j) := h1 hm
      rwa [e', slotHom_mk] at h
    · have h : θ m ∈ S.aux.map (QuotientGroup.mk' W) := h2 hm
      rw [e'] at h
      have h4 : n ∈ (S.aux.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) := h
      rwa [Subgroup.comap_map_eq_self] at h4
      rw [QuotientGroup.ker_mk']
      exact hW.trans inf_le_right
    · have h : slotHom S W hW j' (θ m) = 1 := MonoidHom.mem_ker.mp (h3 j' hj hm)
      rw [e', slotHom_mk] at h
      exact (QuotientGroup.eq_one_iff n).mp h
  have sub : ⁅N.subgroupOf E, N.subgroupOf E⁆ = N.subgroupOf E := by
    apply Subgroup.map_injective E.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le le, hN]
  have h := Subgroup.map_mono (f := E.subtype) (LiftAux.perfect_le_derivedLimit sub)
  rw [Subgroup.map_subgroupOf_eq_of_le le] at h
  exact h

/-! ## The instance -/

/-- The class of a family is closed under isomorphisms. -/
theorem familyClass_of_iso {ι : Type} (G : ι → Type) [∀ i, Group (G i)] (A A' : Type) [Group A]
    [Group A'] (h : familyClass G A) (e : Nonempty (A ≃* A')) : familyClass G A' := by
  obtain ⟨i, ⟨a⟩⟩ := h
  obtain ⟨b⟩ := e
  exact ⟨i, ⟨b.symm.trans a⟩⟩

/-- A finite group of one element is Phase A. -/
theorem phaseA_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsPhaseA G := fun H => by
  unfold OuterSocleQuotientSolvable
  infer_instance

variable {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
  (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal] {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]

omit [Finite ι] in
/-- The instance step: an instance in shifted form over the family and `K` with a coherent family of
large width has a solution. -/
theorem noncentral_instance (data : ∀ i, SlotData (G i)) (hdata : ∀ i, BaseOK (data i))
    (SK : SlotData K) (hSK : BaseOK SK) (hZ : Z ≤ SK.total ⊓ SK.aux)
    (ρ : Representation (ZMod p) (K ⧸ Z) V)
    (hirr : ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hOp : ∀ j, ∀ m ∈ SK.monolithLift j, ∀ n ∈ SK.kernel j,
      ρ (QuotientGroup.mk' Z ⁅m, n⁆) = 1)
    (e0 : Fin SK.count)
    (he0 : ¬ ∀ l ∈ SK.monolithLift e0, ρ (QuotientGroup.mk' Z l) = 1)
    (R k₀ k : ℕ) (hR : 2 ≤ R) (hk : k₀ + R + 1 ≤ k) (hsolve : CohSolves (familyClass G) R k₀)
    (D : ShiftedForm p) (har : D.J.Arity R) (S : D.J.Family) (hS : D.J.IsCohFamily k S)
    (hmal : ∀ U : Finset D.J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U,
      a * b⁻¹ * c ∈ S U)
    (hrel : ∀ c, D.J.rel c = S (D.J.scope c))
    (hscopes : ∀ U : Finset D.J.X, U.card ≤ R → ∃ c, D.J.scope c = U)
    [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)]
    (hbar : (D.J.quotInst D.Q D.π S R).Sol = (D.Hbar : Set (∀ x, D.Q x)))
    (new : D.J.X → Prop) (θ : ∀ x : {x // new x}, D.Q x.1 ≃* K ⧸ Z)
    (ψ : ∀ x : {x // new x}, D.A x.1 ≃ₗ[ZMod p] V)
    (hψ : ∀ (x : {x // new x}) (q : D.Q x.1) (a : D.A x.1), ψ x (q • a) = ρ (θ x q) (ψ x a))
    (hold : ∀ x, ¬ new x → Subsingleton (D.A x)) (hQK : ∀ x, familyClass G (D.Q x))
    (holdK : ∀ x, ¬ new x → familyClass G (D.J.K x))
    (hnewK : ∀ x, new x → ∀ M : Subgroup (D.J.K x), M ≠ ⊤ → familyClass G M)
    (hstart : ∀ x, new x → ∃ z ∈ S {x}, D.π x (z ⟨x, Finset.mem_singleton_self x⟩) = 1) :
    D.J.Sol.Nonempty := by
  classical
  -- the slots on every quotient domain
  have base : ∀ x, ∃ B : SlotBase (D.Q x), B.Z = ⊥ ∧
      (∀ j, IsPhaseA (B.Kt j ⧸ socle (B.Kt j))) ∧
      (new x → ∀ hx : new x,
        (∀ j (M : Subgroup (D.Q x)), ⁅M, M⁆ = M → M ≤ (socle (B.Kt j)).comap (B.map j) →
          M ≤ B.A → (∀ j', j' ≠ j → M ≤ (B.map j').ker) → ∀ a ∈ M, ∀ n, B.map j n = 1 →
          ρ (θ ⟨x, hx⟩ ⁅a, n⁆) = 1) ∧
        ∃ j0, ∀ M : Subgroup (D.Q x), M.Normal → ⁅M, M⁆ = M →
          M ≤ (socle (B.Kt j0)).comap (B.map j0) → M ≤ B.A →
          (∀ j', j' ≠ j0 → M ≤ (B.map j').ker) →
          (∀ y ∈ socle (B.Kt j0), ∃ a ∈ M, B.map j0 a = y) → ∃ a ∈ M, ρ (θ ⟨x, hx⟩ a) ≠ 1) := by
    intro x
    have : Finite (D.Q x) := inferInstance
    by_cases hx : new x
    · let B := baseOfSlots SK Z hZ hSK (θ ⟨x, hx⟩)
      refine ⟨B, rfl, hSK.phaseA_slot, fun _ _ => ⟨?_, e0, ?_⟩⟩
      · intro j M hM h1 h2 h3 a ha n hn
        obtain ⟨N, hN, hmap⟩ :=
          exists_lift_monolith SK Z hZ hSK (θ ⟨x, hx⟩) j M hM h1 h2 h3
        have : θ ⟨x, hx⟩ a ∈ N.map (QuotientGroup.mk' Z) := by
          rw [hmap]
          exact ⟨a, ha, rfl⟩
        obtain ⟨m, hm, em⟩ := this
        obtain ⟨n', en⟩ := QuotientGroup.mk'_surjective Z (θ ⟨x, hx⟩ n)
        have hn' : n' ∈ SK.kernel j := by
          have h : slotHom SK Z hZ j (θ ⟨x, hx⟩ n) = 1 := hn
          rw [← en, slotHom_mk] at h
          exact (QuotientGroup.eq_one_iff n').mp h
        have := hOp j m (hN hm) n' hn'
        rwa [map_commutatorElement, em, en, ← map_commutatorElement] at this
      · intro M hMn hM h1 h2 h3 hfill
        by_contra hcon
        have triv : ∀ a ∈ M, ρ (θ ⟨x, hx⟩ a) = 1 := fun a ha =>
          not_not.mp fun h => hcon ⟨a, ha, h⟩
        obtain ⟨N, hN, hmap⟩ :=
          exists_lift_monolith SK Z hZ hSK (θ ⟨x, hx⟩) e0 M hM h1 h2 h3
        have : (M.map (θ ⟨x, hx⟩).toMonoidHom).Normal :=
          Subgroup.Normal.map hMn _ (θ ⟨x, hx⟩).surjective
        let P : Subgroup K := (M.map (θ ⟨x, hx⟩).toMonoidHom).comap (QuotientGroup.mk' Z)
        let L := SK.monolithLift e0
        have hL : ⁅L, L⁆ = L := LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
        have hLE : L ≤ (socle (K ⧸ SK.kernel e0)).comap (QuotientGroup.mk' (SK.kernel e0)) ⊓
            SK.aux ⊓ ⨅ (j' : Fin SK.count) (_ : j' ≠ e0), SK.kernel j' :=
          Subgroup.map_subtype_le _
        have hle : L ≤ P ⊔ (SK.total ⊓ SK.aux) := by
          intro l hl
          obtain ⟨hl12, hl3⟩ := Subgroup.mem_inf.mp (hLE hl)
          obtain ⟨hl1, hl2⟩ := Subgroup.mem_inf.mp hl12
          obtain ⟨a, ha, ea⟩ := hfill _ hl1
          have : θ ⟨x, hx⟩ a ∈ N.map (QuotientGroup.mk' Z) := by
            rw [hmap]
            exact ⟨a, ha, rfl⟩
          obtain ⟨m, hm, em⟩ := this
          have hmL : m ∈ L := hN hm
          have same : (m : K ⧸ SK.kernel e0) = (l : K ⧸ SK.kernel e0) := by
            have h : slotHom SK Z hZ e0 (θ ⟨x, hx⟩ a) = QuotientGroup.mk' (SK.kernel e0) l := ea
            rwa [← em, slotHom_mk] at h
          have diff : m⁻¹ * l ∈ SK.total ⊓ SK.aux := by
            have hmem : m⁻¹ * l ∈ L := mul_mem (inv_mem hmL) hl
            obtain ⟨h12, h3'⟩ := Subgroup.mem_inf.mp (hLE hmem)
            refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun j' => ?_,
              (Subgroup.mem_inf.mp h12).2⟩
            by_cases hj : j' = e0
            · rw [hj]
              exact QuotientGroup.eq.mp same
            · exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h3' j') hj
          have inP : m ∈ P := by
            change QuotientGroup.mk' Z m ∈ M.map (θ ⟨x, hx⟩).toMonoidHom
            rw [em]
            exact ⟨a, ha, rfl⟩
          have := mul_mem (Subgroup.mem_sup_left (T := SK.total ⊓ SK.aux) inP)
            (Subgroup.mem_sup_right (S := P) diff)
          rwa [mul_inv_cancel_left] at this
        have hLP : L ≤ P := by
          let q := QuotientGroup.mk' P
          have hq : L.map q ≤ (SK.total ⊓ SK.aux).map q := by
            refine (Subgroup.map_mono hle).trans ?_
            rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
          have : Group.IsSolvable (SK.total ⊓ SK.aux : Subgroup K) := hSK.solvable
          have hs : Group.IsSolvable ((SK.total ⊓ SK.aux).map q) :=
            Group.isSolvable_of_surjective (q.subgroupMap_surjective _)
          have bot := perfect_eq_bot_of_le_solvable (LiftAux.map_perfect hL q) hq hs
          have := (Subgroup.map_eq_bot_iff L).mp bot
          rwa [QuotientGroup.ker_mk'] at this
        refine he0 fun l hl => ?_
        obtain ⟨a, ha, ea⟩ := hLP hl
        have e : θ ⟨x, hx⟩ a = QuotientGroup.mk' Z l := ea
        rw [← e]
        exact triv a ha
    · obtain ⟨i, ⟨f⟩⟩ := hQK x
      refine ⟨baseOfSlots (data i) ⊥ bot_le (hdata i) (f.trans QuotientGroup.quotientBot.symm),
        rfl, (hdata i).phaseA_slot, fun h => absurd h hx⟩
  choose B hBZ hBA hBnew using base
  -- the group of tuples, seen on the quotient domains
  let J : Instance := D.J.quotInst D.Q D.π S R
  let B' : ∀ x, SlotBase (J.K x) := B
  let q : (∀ x, D.Q x) →* (∀ x, J.K x ⧸ (B' x).Z) :=
    MonoidHom.pi fun x => (QuotientGroup.mk' (B' x).Z).comp (Pi.evalMonoidHom D.Q x)
  let Hb : Subgroup (∀ x, J.K x ⧸ (B' x).Z) := D.Hbar.map q
  let qH : D.Hbar →* Hb := (q.comp D.Hbar.subtype).codRestrict Hb fun h => ⟨h.1, h.2, rfl⟩
  have qHs : Function.Surjective qH := by
    rintro ⟨_, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have honto : ∀ x c, ∃ h ∈ Hb, h x = c := by
    intro x c
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (B' x).Z c
    obtain ⟨h, hh⟩ := D.Hbar_surjective x d
    exact ⟨q h.1, ⟨h.1, h.2, rfl⟩, congrArg (QuotientGroup.mk' (B' x).Z) hh⟩
  have hslot : ∀ (s : Slot J B') (h : D.Hbar),
      slotMap J B' Hb s (qH h) = (B' s.1).map s.2 (h.1 s.1) := fun s h =>
    slotMap_apply J B' Hb s (qH h) (h.1 s.1) rfl
  have haux : ∀ (x : D.J.X) (h : D.Hbar),
      auxMap J B' Hb x (qH h) = QuotientGroup.mk' (B x).A (h.1 x) := fun x h =>
    auxMap_apply J B' Hb x (qH h) (h.1 x) rfl
  have nq : ∀ s s' : Slot J B', ∀ g : (B' s.1).Kt s.2 →* (B' s'.1).Kt s'.2,
      Function.Surjective g → ¬ socle ((B' s.1).Kt s.2) ≤ g.ker := by
    intro s s' g hg hker
    refine (B' s'.1).phaseB s'.2 (phaseA_of_surjective (QuotientGroup.lift _ g hker)
      (QuotientGroup.lift_surjective_of_surjective _ g hg hker) (hBA s.1 s.2))
  -- the representations of the new variables
  let f : {x // new x} → D.Hbar →* K ⧸ Z := fun x =>
    (θ x).toMonoidHom.comp ((Pi.evalMonoidHom D.Q x.1).comp D.Hbar.subtype)
  have fs : ∀ x, Function.Surjective (f x) := by
    intro x c
    obtain ⟨h, hh⟩ := D.Hbar_surjective x.1 ((θ x).symm c)
    refine ⟨h, ?_⟩
    change θ x (h.1 x.1) = c
    have e : h.1 x.1 = (θ x).symm c := hh
    rw [e, MulEquiv.apply_symm_apply]
  have hf : ∀ (x : {x // new x}) (g : D.Hbar) (a : D.A x.1),
      ψ x ((g : ∀ x, D.Q x) x.1 • a) = ρ (f x g) (ψ x a) := fun x g a => hψ x _ a
  let ρx : {x // new x} → Representation (ZMod p) D.Hbar V := fun x => ρ.comp (f x)
  have irr : ∀ x, ∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρx x g v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro x W hW
    refine hirr W fun c v hv => ?_
    obtain ⟨g, rfl⟩ := fs x c
    exact hW g v hv
  have : Finite {x // new x} := inferInstance
  obtain ⟨st, hsame, hsep⟩ := exists_classes ρx irr
  -- the part of `z*` on one class is a discrepancy
  have part : ∀ (u0 : {x // new x}) (e : MonoidAlgebra (ZMod p) D.Hbar),
      (∀ x, (st.r x u0 → (ρx x).asAlgebraHom e = 1) ∧
        (¬ st.r x u0 → (ρx x).asAlgebraHom e = 0)) →
      Representation.asAlgebraHom (actRep D) e D.zstar ∈ witnessSpace D := by
    intro u0 e he
    obtain ⟨hstill, j0, hmove⟩ := hBnew u0.1 u0.2 u0.2
    let root : Slot J B' := ⟨u0.1, j0⟩
    obtain ⟨L, hL, h1, h2, h3, h4⟩ := exists_class_group J B' Hb honto nq root
    -- the normal perfect group of the class, in `H̄`
    let N : Subgroup Hb := Subgroup.normalClosure (L : Set Hb)
    have hLN : L ≤ N := Subgroup.subset_normalClosure
    let Lb : Subgroup D.Hbar := (derivedLimit (N.comap qH)).map (N.comap qH).subtype
    have Lbn : Lb.Normal := by
      have : N.Normal := Subgroup.normalClosure_normal
      have : (derivedLimit (N.comap qH)).Characteristic := by
        refine Subgroup.characteristic_iff_comap_eq.mpr fun φ => ?_
        unfold derivedLimit
        rw [Subgroup.comap_iInf]
        exact iInf_congr fun n =>
          Subgroup.characteristic_iff_comap_eq.mp (derivedSeries_characteristic _ n) φ
      exact ConjAct.normal_of_characteristic_of_normal
    have Lbp : ⁅Lb, Lb⁆ = Lb := LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
    have inN : ∀ a ∈ Lb, qH a ∈ N := fun a ha =>
      (Subgroup.map_subtype_le (derivedLimit (N.comap qH)) ha : a ∈ N.comap qH)
    have Np : N ≤ Lb.map qH := by
      have : N.Normal := Subgroup.normalClosure_normal
      have img : (Lb.map qH).Normal := Subgroup.Normal.map Lbn qH qHs
      refine Subgroup.normalClosure_le_normal fun l hl => ?_
      have lift : L ≤ Lb.map qH := by
        let g : N.comap qH →* Hb := qH.comp (N.comap qH).subtype
        have hrange : L ≤ g.range := fun t ht => by
          obtain ⟨a, rfl⟩ := qHs t
          exact ⟨⟨a, hLN ht⟩, rfl⟩
        obtain ⟨M, hM, hmap⟩ := exists_perfect_over g hL hrange
        intro t ht
        rw [← hmap] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact ⟨a.1, ⟨a, LiftAux.perfect_le_derivedLimit hM ha, rfl⟩, rfl⟩
      exact lift hl
    have fill : ∀ y ∈ socle ((B u0.1).Kt j0), ∃ a ∈ Lb, slotMap J B' Hb root (qH a) = y := by
      intro y hy
      obtain ⟨l, hl, el⟩ := h4 y hy
      obtain ⟨a, ha, rfl⟩ := Np (hLN hl)
      exact ⟨a, ha, el⟩
    have n1 : ∀ a ∈ Lb, slotMap J B' Hb root (qH a) ∈ socle ((B' root.1).Kt root.2) := by
      intro a ha
      have : N ≤ (socle ((B' root.1).Kt root.2)).comap (slotMap J B' Hb root) :=
        Subgroup.normalClosure_le_normal fun l hl => h1 l hl
      exact this (inN a ha)
    have n2 : ∀ s, ¬ Coupled J B' Hb root s → ∀ a ∈ Lb, slotMap J B' Hb s (qH a) = 1 := by
      intro s hs a ha
      have : N ≤ (slotMap J B' Hb s).ker :=
        Subgroup.normalClosure_le_normal fun l hl => h2 s hs l hl
      exact this (inN a ha)
    have n3 : ∀ x, ∀ a ∈ Lb, auxMap J B' Hb x (qH a) = 1 := by
      intro x a ha
      have : N ≤ (auxMap J B' Hb x).ker :=
        Subgroup.normalClosure_le_normal fun l hl => h3 x l hl
      exact this (inN a ha)
    -- the group of the class at one variable
    have off : ∀ x : D.J.X, (¬ ∃ j, Coupled J B' Hb root ⟨x, j⟩) → ∀ a ∈ Lb, a.1 x = 1 := by
      intro x hx a ha
      have : N ≤ ((Pi.evalMonoidHom (fun x => J.K x ⧸ (B' x).Z) x).comp Hb.subtype).ker :=
        Subgroup.normalClosure_le_normal fun l hl => class_off J B' Hb root L hL h2 h3 x hx l hl
      have h : QuotientGroup.mk' (B x).Z (a.1 x) = 1 := this (inN a ha)
      have h' : a.1 x ∈ (B x).Z := (QuotientGroup.eq_one_iff (a.1 x)).mp h
      rwa [hBZ x, Subgroup.mem_bot] at h'
    have cond : ∀ (x : D.J.X) (j : Fin (B x).count), Coupled J B' Hb root ⟨x, j⟩ →
        let M := Lb.map ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype)
        M ≤ (socle ((B x).Kt j)).comap ((B x).map j) ∧ M ≤ (B x).A ∧
          ∀ j', j' ≠ j → M ≤ ((B x).map j').ker := by
      intro x j hc M
      obtain ⟨φ, hφ⟩ := hc
      refine ⟨?_, ?_, fun j' hj' => ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        change (B x).map j (a.1 x) ∈ socle ((B x).Kt j)
        have e1 : slotMap J B' Hb ⟨x, j⟩ (qH a) = (B x).map j (a.1 x) := hslot ⟨x, j⟩ a
        rw [← e1, hφ]
        exact socle_map_le φ.toMonoidHom φ.surjective ⟨_, n1 a ha, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩
        refine (QuotientGroup.eq_one_iff (a.1 x)).mp ?_
        exact (haux x a).symm.trans (n3 x a ha)
      · rintro _ ⟨a, ha, rfl⟩
        change (B x).map j' (a.1 x) = 1
        have e1 : slotMap J B' Hb ⟨x, j'⟩ (qH a) = (B x).map j' (a.1 x) := hslot ⟨x, j'⟩ a
        rw [← e1]
        exact n2 _ (fun h => hj' (coupled_unique J B' Hb honto h ⟨φ, hφ⟩)) a ha
    have Mn : ∀ x : D.J.X,
        (Lb.map ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype)).Normal := by
      intro x
      refine Subgroup.Normal.map Lbn _ fun c => ?_
      obtain ⟨h, hh⟩ := D.Hbar_surjective x c
      exact ⟨h, hh⟩
    have Mp : ∀ x : D.J.X, ⁅Lb.map ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype),
        Lb.map ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype)⁆ =
        Lb.map ((Pi.evalMonoidHom D.Q x).comp D.Hbar.subtype) := fun x =>
      LiftAux.map_perfect Lbp _
    -- the elements that are trivial at `u0` lie in the slot kernels of the class
    have atRoot : ∀ g : D.Hbar, g.1 u0.1 = 1 → ∀ (x : D.J.X) (j : Fin (B x).count),
        Coupled J B' Hb root ⟨x, j⟩ → (B x).map j (g.1 x) = 1 := by
      intro g hg x j hc
      obtain ⟨φ, hφ⟩ := hc
      have e1 : slotMap J B' Hb ⟨x, j⟩ (qH g) = (B x).map j (g.1 x) := hslot ⟨x, j⟩ g
      have e2 : slotMap J B' Hb root (qH g) = 1 := by
        rw [hslot root g]
        change (B u0.1).map j0 (g.1 u0.1) = 1
        rw [hg, map_one]
      rw [← e1, hφ, e2, map_one]
    -- the pinned tuple
    let Kept : D.J.X → Prop := fun x => new x ∧ ∃ j, Coupled J B' Hb root ⟨x, j⟩
    let W : ∀ x, Subgroup (D.Q x) := fun x =>
      ⨅ (j : Fin (B x).count) (_ : Coupled J B' Hb root ⟨x, j⟩), ((B x).map j).ker
    have hW : ∀ x, Kept x → ∀ g ∈ D.Hbar, g u0.1 = 1 → g x ∈ W x := by
      intro x _ g hg h1g
      refine Subgroup.mem_iInf.mpr fun j => Subgroup.mem_iInf.mpr fun hc => ?_
      exact atRoot ⟨g, hg⟩ h1g x j hc
    have hWne : ∀ x, Kept x → W x ≠ ⊤ := by
      rintro x ⟨_, j, hc⟩ htop
      refine (B x).phaseB j ?_
      have : Subsingleton ((B x).Kt j) := by
        refine subsingleton_of_forall_eq 1 fun y => ?_
        obtain ⟨d, rfl⟩ := (B x).map_surjective j y
        have hd : d ∈ W x := htop ▸ Subgroup.mem_top d
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hd j) hc
      exact phaseA_of_subsingleton _
    obtain ⟨s0, δ0, s, hs0, hw0, hs1, hz⟩ := exists_kept_witness D new R k₀ k hR hk
      (familyClass G) (familyClass_of_iso G) hsolve har S hS hmal hrel hscopes hbar hQK holdK
      hnewK u0 Kept (fun _ h => h.1) W hW hWne (hstart u0.1 u0.2)
    -- the augmentation element of the class
    have moves : ∃ a ∈ Lb, ρx u0 a ≠ 1 := by
      have c := cond u0.1 j0 ((coupled_equivalence J B' Hb).refl root)
      obtain ⟨m, hm, hne⟩ := hmove _ (Mn u0.1) (Mp u0.1) c.1 c.2.1 c.2.2 (fun y hy => by
        obtain ⟨a, ha, ea⟩ := fill y hy
        refine ⟨a.1 u0.1, ⟨a, ha, rfl⟩, ?_⟩
        rw [← ea]
        exact (hslot root a).symm)
      obtain ⟨a, ha, rfl⟩ := hm
      exact ⟨a, ha, hne⟩
    obtain ⟨ω, hω, hω1⟩ : ∃ ω ∈ aug p Lb, (ρx u0).asAlgebraHom ω = 1 := by
      have top : Reducible p (ρx u0) ⊤ := by
        intro W' hW'
        rcases irr u0 W' (fun g v hv => hW' g (Subgroup.mem_top g) v hv) with h | h
        · refine ⟨⊤, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩
          · rw [h]
            exact disjoint_bot_left
          · rw [h, bot_sup_eq]
        · refine ⟨⊥, fun g _ v hv => ?_, disjoint_bot_right, ?_⟩
          · rw [(Submodule.mem_bot _).mp hv, map_zero]
            exact zero_mem _
          · rw [h, sup_bot_eq]
      have red : Reducible p (ρx u0) Lb := reducible_normal p (ρx u0) le_top
        (fun g _ m hm => by simpa using Lbn.conj_mem m hm g⁻¹) top
      have full : moved p (ρx u0) Lb = ⊤ := by
        refine (irr u0 _ fun g w hw => ?_).resolve_left fun hbot => ?_
        · have h : moved p (ρx u0) Lb ≤ (moved p (ρx u0) Lb).comap (ρx u0 g) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨a, ha, v, rfl⟩
            have e1 : ρx u0 g (ρx u0 a v - v) =
                ρx u0 (g * a * g⁻¹) (ρx u0 g v) - ρx u0 g v := by
              rw [map_sub]
              congr 1
              have : ρx u0 (g * a * g⁻¹) * ρx u0 g = ρx u0 g * ρx u0 a := by
                rw [← map_mul, ← map_mul]
                congr 1
                group
              exact (congrArg (fun f : Module.End (ZMod p) V => f v) this).symm
            change ρx u0 g (ρx u0 a v - v) ∈ moved p (ρx u0) Lb
            rw [e1]
            exact Submodule.subset_span ⟨_, Lbn.conj_mem a ha g, _, rfl⟩
          exact h hw
        · obtain ⟨a, ha, hne⟩ := moves
          refine hne (LinearMap.ext fun v => ?_)
          have : ρx u0 a v - v ∈ moved p (ρx u0) Lb := Submodule.subset_span ⟨a, ha, v, rfl⟩
          rw [hbot, Submodule.mem_bot, sub_eq_zero] at this
          exact this
      obtain ⟨ω, hω, h⟩ := exists_projector p (ρx u0) red
      exact ⟨ω, hω, LinearMap.ext fun v => h v (full ▸ Submodule.mem_top)⟩
    -- every element of the augmentation ideal gives a discrepancy
    have key : ∀ a ∈ aug p Lb, ∃ d ∈ witnessSpace D, ∀ c (x : D.J.scope c) (hx : new x.1),
        st.r ⟨x.1, hx⟩ u0 → ψ ⟨x.1, hx⟩ (d c x) =
          (ρx ⟨x.1, hx⟩).asAlgebraHom a (ψ ⟨x.1, hx⟩ (δ0 c x)) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨g, hg, rfl⟩ := ha
        choose ah hah using fun x => D.π_surjective x (g.1 x)
        choose h hh eh using hw0
        choose ac hac eac using fun c => D.exists_lift_Hc g c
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
        have hπh : ∀ (c : D.J.C) (x : D.J.scope c), D.π x.1 (h c x) = s.1 x.1 := fun c x =>
          (π_of_witness D (eh c) x).trans (hs0 x.1)
        let d : ∀ c, D.Vloc c := fun c x => D.π x.1 (ac c x) • δ0 c x -
          ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • δ0 c x + α c x -
          ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x)
        have comm : ∀ (x : D.J.X) (hx : new x), ρ (θ ⟨x, hx⟩ ⁅g.1 x, s.1 x⁆) = 1 := by
          intro x hx
          by_cases hc : ∃ j, Coupled J B' Hb root ⟨x, j⟩
          · obtain ⟨j, hj⟩ := hc
            have c := cond x j hj
            exact (hBnew x hx hx).1 j _ (Mp x) c.1 c.2.1 c.2.2 (g.1 x) ⟨g, hg, rfl⟩ (s.1 x)
              (atRoot s hs1 x j hj)
          · rw [off x hc g hg, commutatorElement_one_left, map_one, map_one]
        have still : Still D (fun x => ⁅ah x, s0 x⁆) := by
          intro x b
          have e1 : D.π x ⁅ah x, s0 x⁆ = ⁅g.1 x, s.1 x⁆ := by
            rw [map_commutatorElement, hah, hs0]
          change D.π x ⁅ah x, s0 x⁆ • b = b
          rw [e1]
          by_cases hx : new x
          · refine (ψ ⟨x, hx⟩).injective ?_
            rw [hψ ⟨x, hx⟩, comm x hx, Module.End.one_apply]
          · have := hold x hx
            exact Subsingleton.elim _ _
        have wit : Witness D (fun x => ⁅ah x, s0 x⁆) d := by
          intro c
          refine ⟨⁅ac c, h c⁆, ?_, funext fun x => ?_⟩
          · rw [commutatorElement_def]
            exact mul_mem (mul_mem (mul_mem (hac c) (hh c)) (inv_mem (hac c))) (inv_mem (hh c))
          · have h1 : s0 x.1 = D.ι x.1 (Multiplicative.ofAdd (δ0 c x)) * h c x :=
              congrFun (eh c) x
            change ⁅ah x.1, s0 x.1⁆ = D.ι x.1 _ * ⁅ac c x, h c x⁆
            rw [h1, ← hα c x]
            exact commutator_ι D x.1 (ac c x) (h c x) (α c x) (δ0 c x)
        refine ⟨d, (mem_witnessSpace D).mpr ⟨_, still, wit⟩, fun c x hx hr => ?_⟩
        have e1 : D.π x.1 (ac c x) = g.1 x.1 := eac c x
        have trivs : ρx ⟨x.1, hx⟩ s = 1 := by
          have h0 : ρx u0 s = 1 := by
            change ρ (θ u0 (s.1 u0.1)) = 1
            rw [hs1, map_one, map_one]
          have := hsame ⟨x.1, hx⟩ u0 hr (MonoidAlgebra.of (ZMod p) D.Hbar s)
          rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of] at this
          exact this h0
        have hsα : s.1 x.1 • α c x = α c x := by
          refine (ψ ⟨x.1, hx⟩).injective ?_
          rw [hψ ⟨x.1, hx⟩]
          change ρx ⟨x.1, hx⟩ s (ψ ⟨x.1, hx⟩ (α c x)) = _
          rw [trivs, Module.End.one_apply]
        have hcm : ∀ b : D.A x.1, ⁅g.1 x.1, s.1 x.1⁆ • b = b := by
          intro b
          refine (ψ ⟨x.1, hx⟩).injective ?_
          rw [hψ ⟨x.1, hx⟩, comm x.1 hx, Module.End.one_apply]
        have ed : d c x = g.1 x.1 • δ0 c x - δ0 c x := by
          change D.π x.1 (ac c x) • δ0 c x -
            ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • δ0 c x + α c x -
            ⁅D.π x.1 (ac c x), D.π x.1 (h c x)⁆ • (D.π x.1 (h c x) • α c x) = _
          rw [e1, hπh c x, hcm, hcm, hsα, add_sub_cancel_right]
        rw [ed, map_sub, map_sub, map_one, Representation.asAlgebraHom_of, LinearMap.sub_apply,
          Module.End.one_apply, hψ ⟨x.1, hx⟩]
        rfl
      | zero =>
        exact ⟨0, zero_mem _, fun c x hx _ => by
          rw [map_zero, LinearMap.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero]⟩
      | add a b _ _ ha hb =>
        obtain ⟨d1, hd1, q1⟩ := ha
        obtain ⟨d2, hd2, q2⟩ := hb
        refine ⟨d1 + d2, add_mem hd1 hd2, fun c x hx hr => ?_⟩
        rw [map_add, LinearMap.add_apply, ← q1 c x hx hr, ← q2 c x hx hr, ← map_add]
        rfl
      | smul t a _ ha =>
        obtain ⟨d1, hd1, q1⟩ := ha
        refine ⟨t • d1, Submodule.smul_mem _ t hd1, fun c x hx hr => ?_⟩
        rw [map_smul, LinearMap.smul_apply, ← q1 c x hx hr, ← map_smul]
        rfl
    obtain ⟨d, hd, hdω⟩ := key ω hω
    have same : Representation.asAlgebraHom (actRep D) e D.zstar =
        Representation.asAlgebraHom (actRep D) e d := by
      refine coord_ext D new ψ hold fun c x hx => ?_
      rw [coord_alg D new ψ f hf, coord_alg D new ψ f hf]
      by_cases hr : st.r ⟨x.1, hx⟩ u0
      · have one : (ρx ⟨x.1, hx⟩).asAlgebraHom ω = 1 := hsame _ _ hr ω hω1
        have kept : Kept x.1 := by
          refine ⟨hx, not_not.mp fun hc => ?_⟩
          have zero : (ρx ⟨x.1, hx⟩).asAlgebraHom ω = 0 := by
            refine LinearMap.ext fun v => aug_apply_fixed p _ hω fun g hg => ?_
            change ρ (θ ⟨x.1, hx⟩ (g.1 x.1)) v = v
            rw [off x.1 hc g hg, map_one, map_one, Module.End.one_apply]
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          rw [zero] at one
          exact hv (LinearMap.congr_fun one v).symm
        change (ρx ⟨x.1, hx⟩).asAlgebraHom e (ψ ⟨x.1, hx⟩ (D.zstar c x)) =
          (ρx ⟨x.1, hx⟩).asAlgebraHom e (ψ ⟨x.1, hx⟩ (d c x))
        rw [hdω c x hx hr, one, Module.End.one_apply, hz c x kept]
      · change (ρx ⟨x.1, hx⟩).asAlgebraHom e _ = (ρx ⟨x.1, hx⟩).asAlgebraHom e _
        rw [(he ⟨x.1, hx⟩).2 hr, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [same]
    exact asAlgebraHom_mem D e hd
  -- the classes add up to `z*`
  have : Fintype (Quotient st) := Fintype.ofFinite _
  choose e he using fun cls : Quotient st => hsep cls.out
  have hsum : ∑ cls, Representation.asAlgebraHom (actRep D) (e cls) D.zstar = D.zstar := by
    refine coord_ext D new ψ hold fun c x hx => ?_
    have h1 : ψ ⟨x.1, hx⟩
          ((∑ cls, Representation.asAlgebraHom (actRep D) (e cls) D.zstar) c x) =
        ∑ cls, (ρx ⟨x.1, hx⟩).asAlgebraHom (e cls) (ψ ⟨x.1, hx⟩ (D.zstar c x)) := by
      simp only [Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun cls _ => coord_alg D new ψ f hf (e cls) D.zstar c x hx
    rw [h1, Finset.sum_eq_single (Quotient.mk st ⟨x.1, hx⟩)]
    · have hr : st.r ⟨x.1, hx⟩ (Quotient.mk st ⟨x.1, hx⟩).out :=
        st.symm' (Quotient.mk_out (s := st) ⟨x.1, hx⟩)
      rw [(he _ ⟨x.1, hx⟩).1 hr, Module.End.one_apply]
    · intro cls _ hne
      have hr : ¬ st.r ⟨x.1, hx⟩ cls.out := fun h =>
        hne ((Quotient.out_eq cls).symm.trans (Quotient.sound h).symm)
      rw [(he cls ⟨x.1, hx⟩).2 hr, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine sol_of_mem D ?_
  have h1 : D.zstar ∈ witnessSpace D := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun cls _ => part cls.out (e cls) (he cls)
  exact neg_mem h1

end NonCentralAux

open NonCentralAux CentralCoverAux SlotAux in
/-- The non-central step when the slot data of the family satisfy no condition at a prime. -/
theorem noncentral_step_mixed (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal] (hZmin : IsMinimalNormal Z)
    (hZab : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hZexp : ∀ a ∈ Z, a ^ p = 1)
    (hquot : ∃ i, Nonempty (K ⧸ Z ≃* G i))
    (hproper : ∀ H : Subgroup K, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (S : ∀ i, IsPhaseB (G i) → SlotData (G i)) (hS : ∀ i (h : IsPhaseB (G i)), BaseOK (S i h))
    {FA : GroupClass} (SK : SlotData K) (hSK : SK.Hypothesis3 p FA)
    (hZle : Z ≤ SK.total ⊓ SK.aux) (hnc : ∃ j, ⁅SK.monolithLift j, Z⁆ ≠ ⊥) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k := by
  classical
  have hsubc : ∀ (K : Type) [Group K], familyClass G K → ∀ H : Subgroup K,
      familyClass G H := by
    intro X _ hX H
    obtain ⟨i, ⟨f⟩⟩ := hX
    obtain ⟨j, ⟨g⟩⟩ := hsub i (H.map f.toMonoidHom)
    exact ⟨j, ⟨(f.subgroupMap H).trans g⟩⟩
  obtain ⟨V, hV1, hV2, hV3, ρ, c, hcadd, hρ, hirr, hV4⟩ :=
    RadicalAux.exists_minimalModule K p Z hZmin hZab hZexp
  obtain ⟨e0, he0⟩ := hnc
  -- distinct data of the monoliths: commutation modulo `O_p`
  have hZp : IsPGroup p Z := fun z => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (by simpa using hZexp z.1 z.2)⟩
  have hOp : ∀ j, ∀ m ∈ SK.monolithLift j, ∀ n ∈ SK.kernel j,
      ρ (QuotientGroup.mk' Z ⁅m, n⁆) = 1 := by
    intro j m hm n hn
    let L := SK.monolithLift j
    have hL : ⁅L, L⁆ = L := LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
    have hLE : L ≤ (socle (K ⧸ SK.kernel j)).comap (QuotientGroup.mk' (SK.kernel j)) ⊓
        SK.aux ⊓ ⨅ (j' : Fin SK.count) (_ : j' ≠ j), SK.kernel j' :=
      Subgroup.map_subtype_le _
    have htot : ⁅L, SK.kernel j⁆ ≤ SK.total := by
      refine (Subgroup.commutator_le_inf _ _).trans fun y hy => ?_
      refine Subgroup.mem_iInf.mpr fun j' => ?_
      by_cases h : j' = j
      · rw [h]
        exact hy.2
      · exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (hLE hy.1).2 j') h
    let π := QuotientGroup.mk' (pCore p K)
    have bot : ⁅L.map π, SK.total.map π⁆ = ⊥ := by
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact hSK.lift_total j
    have first : ⁅⁅L.map π, (SK.kernel j).map π⁆, L.map π⁆ = ⊥ := by
      refine le_bot_iff.mp (le_trans ?_ bot.le)
      rw [← Subgroup.map_commutator, Subgroup.commutator_comm (L.map π) (SK.total.map π)]
      exact Subgroup.commutator_mono (Subgroup.map_mono htot) le_rfl
    have second : ⁅⁅(SK.kernel j).map π, L.map π⁆, L.map π⁆ = ⊥ := by
      rw [Subgroup.commutator_comm ((SK.kernel j).map π) (L.map π)]
      exact first
    have three := Subgroup.commutator_commutator_eq_bot_of_rotate first second
    rw [LiftAux.map_perfect hL π, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at three
    have cz : ⁅m, n⁆ ∈ Subgroup.centralizer (Z : Set K) :=
      PGroupAux.pCore_le_centralizer p Z hZmin hZp
        (three (Subgroup.commutator_mem_commutator hm hn))
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := c.surjective v
    rw [hρ, Module.End.one_apply]
    refine congrArg c (Subtype.ext ?_)
    change ⁅m, n⁆ * z.1 * ⁅m, n⁆⁻¹ = z.1
    rw [← Subgroup.mem_centralizer_iff.mp cz _ z.2, mul_inv_cancel_right]
  have move : ¬ ∀ l ∈ SK.monolithLift e0, ρ (QuotientGroup.mk' Z l) = 1 := by
    intro h
    refine he0 (Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun l hl => ?_)
    refine Subgroup.mem_centralizer_iff.mpr fun z hz => ?_
    have h2 := hρ l ⟨z, hz⟩
    rw [h l hl, Module.End.one_apply] at h2
    have h3 : z = l * z * l⁻¹ := congrArg Subtype.val (c.injective h2)
    conv_lhs => rw [h3]
    rw [inv_mul_cancel_right]
  -- the models of the members of the family
  let data : ∀ i, SlotData (G i) := fun i =>
    if h : IsPhaseB (G i) then S i h else noSlots (G i)
  have hdata : ∀ i, BaseOK (data i) := by
    intro i
    by_cases h : IsPhaseB (G i)
    · have e : data i = S i h := by simp [data, h]
      rw [e]
      exact hS i h
    · have e : data i = noSlots (G i) := by simp [data, h]
      rw [e]
      have hA : IsPhaseA (G i) := not_not.mp h
      exact
        { kernel_injective := fun j => j.elim0
          phaseB := fun j => j.elim0
          monolithic := fun j => j.elim0
          nonabelian := fun j => j.elim0
          phaseA := phaseA_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
            hA
          phaseA_slot := fun j => j.elim0
          solvable := by
            have : (noSlots (G i)).total ⊓ (noSlots (G i)).aux = ⊥ := inf_bot_eq _
            rw [this]
            infer_instance }
  refine RadicalAux.solves_adjoin_shifted (familyClass G) (familyClass_of_iso G) hsubc hsolve
    K p Z hZab hZexp hquot hproper ρ c hcadd hρ r hr ?_
  intro R k₀ k hR hk hsolveR D har Sf hSf hmal hrel hscopes _ _ hbar new θ ψ hψ hold hQK holdK
    hnewK hstart
  exact noncentral_instance G K Z data hdata SK (baseOK_of hSK) hZle ρ hirr hOp e0 move R k₀ k
    hR hk hsolveR D har Sf hSf hmal hrel hscopes hbar new θ ψ hψ hold hQK holdK hnewK hstart

/-- The non-central step of Theorem 4.11. -/
theorem noncentral_step_proved : NonCentralStep := by
  intro p _ ι _ G _ _ hsub hsolve K _ _ Z _ hZmin hZab hZexp hquot hproper τ T _ Q _ _ S SK
    hS hSK _ hZle _ hnc r hr
  exact noncentral_step_mixed p G hsub hsolve K Z hZmin hZab hZexp hquot hproper S
    (fun i h => NonCentralAux.baseOK_of (hS i h).1) SK hSK hZle hnc r hr

end CosetCSP
