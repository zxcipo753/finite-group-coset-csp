/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.SlotRetraction
import CosetCSP.Proofs.ExactLift
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.ClassInduction

/-!
# Central-cover lifting over Phase-B groups

Let a finite family of groups, closed under subgroups, be solved at every arity, let `K` be a finite
group with an abelian normal subgroup `Z` such that `K / Z` and every proper subgroup of `K` lie in
the family, and let the Phase-B members and `K` carry slot data with a common family of supplements,
the perfect monolith lifts of `K` commuting with `Z`. Then the family with `K` adjoined is solved at
every arity.

The proof is an induction on the total size of the domains. Exact pinning-lifting modulo `Z` gives a
group of quotient solutions after a shift by one of them. If the preimage of its projection to some
variable is a proper subgroup, the translated instance has smaller domains. Otherwise the group is
onto every domain modulo `Z`, and the retraction through the monolith slots produces a solution.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace CentralCoverAux

open SlotAux ClassInductionAux

/-! ## Frames from slot data -/

/-- What the slot data `S` and the abelian normal subgroup `Z` of a model group `Y` satisfy, over
the class `FA` and the supplements `(T, Q)`. -/
structure ModelOK (FA : GroupClass) {τ : Type} (T : τ → Type) [∀ t, Group (T t)]
    (Q : ∀ t, Subgroup (T t)) {Y : Type} [Group Y] (S : SlotData Y) (Z : Subgroup Y) : Prop where
  Z_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a
  Z_le : Z ≤ S.total ⊓ S.aux
  kernel_injective : Function.Injective S.kernel
  phaseB : ∀ j, IsPhaseB (Y ⧸ S.kernel j)
  monolithic : ∀ j, IsMonolithic (Y ⧸ S.kernel j)
  nonabelian : ∀ j, ¬ ∀ a ∈ socle (Y ⧸ S.kernel j), ∀ b ∈ socle (Y ⧸ S.kernel j), a * b = b * a
  phaseA : IsPhaseA (Y ⧸ S.aux)
  solvable : Group.IsSolvable (S.total ⊓ S.aux : Subgroup Y)
  central : ∀ j, ⁅S.monolithLift j, Z⁆ = ⊥
  covered : S.Covered FA T Q

/-- A model group with its slot data and its abelian normal subgroup. -/
structure Model where
  /-- The group. -/
  Y : Type
  group : Group Y
  finite : Finite Y
  /-- The slot data. -/
  S : SlotData Y
  /-- The abelian normal subgroup. -/
  Z : Subgroup Y
  normal : Z.Normal

attribute [instance] Model.group Model.finite Model.normal

/-- A class of groups closed under isomorphism. -/
def IsoClosed (FA : GroupClass) : Prop :=
  ∀ (A B : Type) [Group A] [Group B], (A ≃* B) → FA A → FA B

variable {FA : GroupClass} {τ : Type} {T : τ → Type} [∀ t, Group (T t)] {Q : ∀ t, Subgroup (T t)}

/-- The frame that a domain group receives from an isomorphism onto a model group. -/
@[reducible] noncomputable def frame (hFA : IsoClosed FA) (M : Model)
    (ok : ModelOK FA T Q M.S M.Z)
    {D : Type} [Group D] [Finite D] (e : D ≃* M.Y) : SlotFrame FA T Q D where
  Z := M.Z.comap e.toMonoidHom
  Z_normal := inferInstance
  Z_comm a ha b hb := e.injective (by
    rw [map_mul, map_mul]
    exact ok.Z_comm _ ha _ hb)
  A := M.S.aux.comap e.toMonoidHom
  A_normal := inferInstance
  Z_le_A := Subgroup.comap_mono (ok.Z_le.trans inf_le_right)
  phaseA := by
    have h : (M.S.aux.comap e.toMonoidHom).map (e : D →* M.Y) = M.S.aux :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective _
    let c := QuotientGroup.congr (M.S.aux.comap e.toMonoidHom) M.S.aux e h
    exact phaseA_of_surjective c.symm.toMonoidHom c.symm.surjective ok.phaseA
  count := M.S.count
  Kt j := M.Y ⧸ M.S.kernel j
  group _ := inferInstance
  finite _ := inferInstance
  map j := (QuotientGroup.mk' (M.S.kernel j)).comp e.toMonoidHom
  map_surjective j := (QuotientGroup.mk'_surjective _).comp e.surjective
  Z_le_ker j z hz := by
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    exact (Subgroup.mem_inf.mp (ok.Z_le hz)).1 |> fun h => Subgroup.mem_iInf.mp h j
  ker_injective j j' h := by
    refine ok.kernel_injective (Subgroup.comap_injective (f := e.toMonoidHom) e.surjective ?_)
    have k : ∀ i, ((QuotientGroup.mk' (M.S.kernel i)).comp e.toMonoidHom).ker =
        (M.S.kernel i).comap e.toMonoidHom := fun i => by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    simpa only [k] using h
  phaseB := ok.phaseB
  monolithic := ok.monolithic
  nonabelian := ok.nonabelian
  solvable := by
    let R : Subgroup D := M.S.aux.comap e.toMonoidHom ⊓
      ⨅ j, ((QuotientGroup.mk' (M.S.kernel j)).comp e.toMonoidHom).ker
    have mem : ∀ a : R, e a.1 ∈ M.S.total ⊓ M.S.aux := fun a => by
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp a.2
      refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun j => ?_, h1⟩
      exact (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_iInf.mp h2 j)
    let f : R →* (M.S.total ⊓ M.S.aux : Subgroup M.Y) :=
      (e.toMonoidHom.comp R.subtype).codRestrict _ mem
    have := ok.solvable
    exact Group.isSolvable_of_isSolvable_injective (f := f) fun a b h =>
      Subtype.ext (e.injective (congrArg Subtype.val h))
  central j N hN h1 h2 h3 m hm z hz := by
    let E : Subgroup M.Y := (socle (M.Y ⧸ M.S.kernel j)).comap
      (QuotientGroup.mk' (M.S.kernel j)) ⊓ M.S.aux ⊓
        ⨅ (j' : Fin M.S.count) (_ : j' ≠ j), M.S.kernel j'
    have le : N.map e.toMonoidHom ≤ E := by
      rintro _ ⟨n, hn, rfl⟩
      refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨h1 hn, h2 hn⟩, ?_⟩
      refine Subgroup.mem_iInf.mpr fun j' => Subgroup.mem_iInf.mpr fun hj => ?_
      exact (QuotientGroup.eq_one_iff _).mp (h3 j' hj hn)
    have perf : ⁅N.map e.toMonoidHom, N.map e.toMonoidHom⁆ = N.map e.toMonoidHom :=
      LiftAux.map_perfect hN _
    have inLift : N.map e.toMonoidHom ≤ M.S.monolithLift j := by
      have sub : ⁅(N.map e.toMonoidHom).subgroupOf E, (N.map e.toMonoidHom).subgroupOf E⁆ =
          (N.map e.toMonoidHom).subgroupOf E := by
        apply Subgroup.map_injective E.subtype_injective
        rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le le, perf]
      have h := Subgroup.map_mono (f := E.subtype) (LiftAux.perfect_le_derivedLimit sub)
      rw [Subgroup.map_subgroupOf_eq_of_le le] at h
      exact h
    have c : ⁅e m, e z⁆ ∈ ⁅M.S.monolithLift j, M.Z⁆ :=
      Subgroup.commutator_mem_commutator (inLift ⟨m, hm, rfl⟩) hz
    rw [ok.central j, Subgroup.mem_bot] at c
    refine e.injective ?_
    rw [map_mul, map_mul]
    exact commutatorElement_eq_one_iff_mul_comm.mp c
  cls := Classical.choose ok.covered
  model := (Classical.choose_spec ok.covered).1
  covered iso := by
    have h := (Classical.choose_spec ok.covered).2 iso
    let P : Subgroup M.Y := ⨅ j, ((Q (Classical.choose ok.covered j)).map
      (iso j).toMonoidHom).comap (QuotientGroup.mk' (M.S.kernel j))
    have c : (⨅ j, ((Q (Classical.choose ok.covered j)).map (iso j).toMonoidHom).comap
        ((QuotientGroup.mk' (M.S.kernel j)).comp e.toMonoidHom) : Subgroup D) =
        P.comap e.toMonoidHom := by
      rw [Subgroup.comap_iInf]
      rfl
    have onto : (P.comap e.toMonoidHom).map e.toMonoidHom = P :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective _
    have iso' : P.comap e.toMonoidHom ≃* P :=
      (e.subgroupMap (P.comap e.toMonoidHom)).trans (MulEquiv.subgroupCongr onto)
    exact c ▸ hFA _ _ iso'.symm h

/-! ## The lifting -/

/-- The lifting, for a family `G`, a group `K` and models: every domain is isomorphic to a member of
`G`, with the model `inl i`, or to `K`, with the model `inr`. -/
theorem solves_adjoin_cover {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (K : Type) [Group K] [Finite K]
    (hproper : ∀ H : Subgroup K, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (M : ι ⊕ Unit → Model) (ok : ∀ m, ModelOK (phaseAClass G) T Q (M m).S (M m).Z)
    (hl : ∀ i, Nonempty (G i ≃* (M (.inl i)).Y)) (hr' : Nonempty (K ≃* (M (.inr ())).Y))
    (hq : ∀ m, familyClass G ((M m).Y ⧸ (M m).Z))
    (nq : ∀ m m', (M m).S.NonQuotient (M m').S) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k := by
  classical
  obtain ⟨k1, h1⟩ := hsolve r hr
  have hrk1 : r ≤ k1 := h1.1
  have hk1 : 1 ≤ k1 := hr.trans hrk1
  obtain ⟨k0, h0⟩ := hsolve k1 hk1
  refine ⟨k0 + k1, by omega, ?_⟩
  have hisoA : IsoClosed (phaseAClass G) := by
    intro A B _ _ e h
    obtain ⟨i, hi, ⟨f⟩⟩ := h
    exact ⟨i, hi, ⟨e.symm.trans f⟩⟩
  have hA : CohSolves (phaseAClass G) r k1 :=
    cohSolves_mono (fun K' _ h => by
      obtain ⟨i, _, f⟩ := h
      exact ⟨i, f⟩) h1
  -- The class of the family with `K` is closed under subgroups.
  have closed : ∀ (D : Type) [Group D], (familyClass G D ∨ Nonempty (D ≃* K)) →
      ∀ H : Subgroup D, familyClass G H ∨ Nonempty (H ≃* K) := by
    intro D _ hD H
    by_cases htop : H = ⊤
    · have e : H ≃* D := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      rcases hD with ⟨i, ⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Or.inl ⟨i, ⟨e.trans f⟩⟩
      · exact Or.inr ⟨e.trans f⟩
    rcases hD with ⟨i, ⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨j, ⟨g⟩⟩ := hsub i (H.map f.toMonoidHom)
      exact Or.inl ⟨j, ⟨(f.subgroupMap H).trans g⟩⟩
    · have ne : H.map f.toMonoidHom ≠ ⊤ := fun h => by
        refine htop (Subgroup.map_injective (f := f.toMonoidHom) f.injective ?_)
        rw [h, Subgroup.map_top_of_surjective _ f.surjective]
      obtain ⟨j, ⟨g⟩⟩ := hproper _ ne
      exact Or.inl ⟨j, ⟨(f.subgroupMap H).trans g⟩⟩
  suffices main : ∀ (n : ℕ) (J : Instance), (∑ x, Nat.card (J.K x)) = n → J.IsCoset →
      J.Over (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) →
      J.Arity r → J.Accepts (k0 + k1) → J.Sol.Nonempty by
    intro J hJ hover har hacc
    exact main _ J rfl hJ hover har hacc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro J hn hJ hover har hacc
    have hS := PinningAux.fixpoint_isCoh J (k0 + k1)
    -- The model of every variable.
    have model : ∀ x, ∃ m, Nonempty (J.K x ≃* (M m).Y) := by
      intro x
      rcases hover x with ⟨i, ⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ⟨.inl i, ⟨f.trans (Classical.choice (hl i))⟩⟩
      · exact ⟨.inr (), ⟨f.trans (Classical.choice hr')⟩⟩
    choose m hm using model
    let e : ∀ x, J.K x ≃* (M (m x)).Y := fun x => Classical.choice (hm x)
    let Z : ∀ x, Subgroup (J.K x) := fun x => (M (m x)).Z.comap (e x).toMonoidHom
    have : ∀ x, (Z x).Normal := fun x => inferInstanceAs
      ((M (m x)).Z.comap (e x).toMonoidHom).Normal
    let instF : ∀ x, Fintype (J.K x ⧸ Z x) := fun _ => Fintype.ofFinite _
    have hZ : ∀ x, familyClass G (J.K x ⧸ Z x) := by
      intro x
      obtain ⟨i, ⟨f⟩⟩ := hq (m x)
      have h : (Z x).map (e x : J.K x →* (M (m x)).Y) = (M (m x)).Z :=
        Subgroup.map_comap_eq_self_of_surjective (e x).surjective _
      exact ⟨i, ⟨(QuotientGroup.congr (Z x) (M (m x)).Z (e x) h).trans f⟩⟩
    have hark1 : J.Arity k1 := fun c => (har c).trans hrk1
    have hX := exactLift_quot (familyClass G) k1 k0 (k0 + k1) hk1 h0 le_rfl J hJ hark1 hacc Z hZ
    let Qi := J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
      (J.cohFixpoint (k0 + k1)) k1
    have hQi : Qi.IsCoset :=
      (thm_2_3_2_proved J hJ k1 (k0 + k1) hark1 (by omega) hacc (fun x => J.K x ⧸ Z x)
        (fun x => QuotientGroup.mk' (Z x)) (fun x => QuotientGroup.mk'_surjective (Z x))).1
    -- The solutions of the quotient instance, as tuples of quotient elements.
    let Sol : Set (∀ x, J.K x ⧸ Z x) := Qi.Sol
    have solm : ∀ a ∈ Sol, ∀ b ∈ Sol, ∀ c ∈ Sol, a * b⁻¹ * c ∈ Sol := by
      intro a ha b hb c hc
      change ∀ cc, Qi.proj (Qi.scope cc) a * (Qi.proj (Qi.scope cc) b)⁻¹ *
        Qi.proj (Qi.scope cc) c ∈ Qi.rel cc
      intro cc
      obtain ⟨H, g, eq⟩ := hQi cc
      have h1 : Qi.proj (Qi.scope cc) a ∈ Qi.rel cc := ha cc
      have h2 : Qi.proj (Qi.scope cc) b ∈ Qi.rel cc := hb cc
      have h3 : Qi.proj (Qi.scope cc) c ∈ Qi.rel cc := hc cc
      rw [eq] at h1 h2 h3 ⊢
      exact MaltsevClosure.coset_maltsev H g h1 h2 h3
    have solne : Sol.Nonempty := by
      have h0' : (J.mapLocal (fun x => QuotientGroup.mk' (Z x)) ∅ ''
          J.cohFixpoint (k0 + k1) ∅).Nonempty := hacc.image _
      rw [hX ∅ (by simp)] at h0'
      exact h0'.of_image
    obtain ⟨y0, hy0⟩ := solne
    -- The group of quotient solutions, shifted to contain the identity.
    let Hb : Subgroup (∀ x, J.K x ⧸ Z x) :=
      { carrier := {h | y0 * h ∈ Sol}
        one_mem' := by
          change y0 * 1 ∈ Sol
          rwa [mul_one]
        mul_mem' := fun {a b} ha hb => by
          have h := solm _ ha _ hy0 _ hb
          change y0 * (a * b) ∈ Sol
          rwa [show y0 * (a * b) = y0 * a * y0⁻¹ * (y0 * b) by group]
        inv_mem' := fun {a} ha => by
          have h := solm _ hy0 _ ha _ hy0
          change y0 * a⁻¹ ∈ Sol
          rwa [show y0 * a⁻¹ = y0 * (y0 * a)⁻¹ * y0 by group] }
    have lift0 : ∀ x, ∃ g : J.K x, (g : J.K x ⧸ Z x) = y0 x := fun x =>
      QuotientGroup.mk'_surjective (Z x) (y0 x)
    choose g hg using lift0
    -- Exact lifting on small sets, in terms of the shifted group.
    have fwd : ∀ U : Finset J.X, U.card ≤ k1 → ∀ u ∈ J.cohFixpoint (k0 + k1) U,
        ∃ h ∈ Hb, ∀ v : U, (u v : J.K v.1 ⧸ Z v.1) = y0 v.1 * h v.1 := by
      intro U hU u hu
      have mem : J.mapLocal (fun x => QuotientGroup.mk' (Z x)) U u ∈
          J.mapLocal (fun x => QuotientGroup.mk' (Z x)) U '' J.cohFixpoint (k0 + k1) U :=
        ⟨u, hu, rfl⟩
      rw [hX U hU] at mem
      obtain ⟨(y : ∀ x, J.K x ⧸ Z x), (hy : y ∈ Sol), eq⟩ := mem
      refine ⟨y0⁻¹ * y, ?_, fun v => ?_⟩
      · change y0 * (y0⁻¹ * y) ∈ Sol
        rwa [mul_inv_cancel_left]
      · change _ = y0 v.1 * ((y0 v.1)⁻¹ * y v.1)
        rw [mul_inv_cancel_left]
        exact (congrFun eq v).symm
    have bwd : ∀ U : Finset J.X, U.card ≤ k1 → ∀ h ∈ Hb,
        ∃ u ∈ J.cohFixpoint (k0 + k1) U, ∀ v : U,
          (u v : J.K v.1 ⧸ Z v.1) = y0 v.1 * h v.1 := by
      intro U hU h hh
      have mem : Qi.proj U (y0 * h : ∀ x, J.K x ⧸ Z x) ∈ Qi.proj U '' Qi.Sol :=
        ⟨_, hh, rfl⟩
      rw [← hX U hU] at mem
      obtain ⟨u, hu, eq⟩ := mem
      exact ⟨u, hu, fun v => congrFun eq v⟩
    let Hq : ∀ x, Subgroup (J.K x) := fun x =>
      (Hb.map (Pi.evalMonoidHom (fun x => J.K x ⧸ Z x) x)).comap (QuotientGroup.mk' (Z x))
    have hmem : ∀ U : Finset J.X, U.card ≤ k0 + k1 → ∀ u ∈ J.cohFixpoint (k0 + k1) U,
        ∀ v : U, (g v.1)⁻¹ * u v ∈ Hq v.1 := by
      intro U hU u hu v
      have sub : ({v.1} : Finset J.X) ⊆ U := Finset.singleton_subset_iff.mpr v.2
      have hv := hS.restrict_mem U {v.1} sub hU u hu
      obtain ⟨h, hh, eq⟩ := fwd {v.1} (by simpa using hk1) _ hv
      refine ⟨h, hh, ?_⟩
      have q : (u v : J.K v.1 ⧸ Z v.1) = y0 v.1 * h v.1 :=
        eq ⟨v.1, Finset.mem_singleton_self _⟩
      change h v.1 = (((g v.1)⁻¹ * u v : J.K v.1) : J.K v.1 ⧸ Z v.1)
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg, q, inv_mul_cancel_left]
    let J' := J.shift g Hq J.C J.scope (J.cohFixpoint (k0 + k1))
    have hS' : J'.IsCohFamily (k0 + k1) (J.shiftFamily g Hq (J.cohFixpoint (k0 + k1))) :=
      Instance.shiftFamily_isCohFamily hS hmem
    have hne' : (J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) ∅).Nonempty :=
      Instance.shiftFamily_nonempty hmem hacc
    have hmal : ∀ U : Finset J.X, U.card ≤ k0 + k1 →
        ∀ a ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U,
        ∀ b ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U,
        ∀ c ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U,
          a * b⁻¹ * c ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U :=
      Instance.shiftFamily_maltsev fun U hU a ha b hb c hc =>
        MaltsevClosure.cohFixpoint_maltsev hJ _ U hU ha hb hc
    have har' : J'.Arity r := har
    have hcos' : J'.IsCoset := by
      intro c
      have hcard : (J.scope c).card ≤ k0 + k1 := (har c).trans (by omega)
      refine MaltsevClosure.exists_coset_of_maltsev
        (J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) (J.scope c)) ?_ (hmal _ hcard)
      obtain ⟨t, ht⟩ := hne'
      obtain ⟨s, hs, _⟩ := hS'.exists_extension (J.scope c) ∅ (Finset.empty_subset _) hcard t ht
      exact ⟨s, hs⟩
    have hover' : J'.Over
        (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) :=
      fun x => closed _ (hover x) (Hq x)
    suffices sol : J'.Sol.Nonempty by
      obtain ⟨y, hy⟩ := sol
      exact ⟨_, Instance.sol_of_shift_sol hS.toIsConsistentFamily
        (fun c => (har c).trans (by omega)) (fun c => ⟨c, rfl⟩) hy⟩
    by_cases htop : ∀ x, Hq x = ⊤
    · -- The group of quotient solutions is onto every domain: retract through the slots.
      let top : ∀ x, J'.K x ≃* J.K x := fun x =>
        (MulEquiv.subgroupCongr (htop x)).trans Subgroup.topEquiv
      let F : ∀ x, SlotFrame (phaseAClass G) T Q (J'.K x) := fun x =>
        frame hisoA (M (m x)) (ok (m x)) ((top x).trans (e x))
      have hmap : ∀ x, ((F x).Z).map (top x : J'.K x →* J.K x) = Z x := by
        intro x
        have : (F x).Z = (Z x).comap (top x).toMonoidHom := rfl
        rw [this]
        exact Subgroup.map_comap_eq_self_of_surjective (top x).surjective _
      let ψ : ∀ x, J'.K x ⧸ (F x).Z ≃* J.K x ⧸ Z x := fun x =>
        QuotientGroup.congr (F x).Z (Z x) (top x) (hmap x)
      have ψmk : ∀ x (t : J'.K x), ψ x (t : J'.K x ⧸ (F x).Z) = ((t.1 : J.K x) : J.K x ⧸ Z x) :=
        fun _ _ => rfl
      let Ψ : (∀ x, J'.K x ⧸ (F x).Z) →* (∀ x, J.K x ⧸ Z x) :=
        MonoidHom.pi fun x => (ψ x).toMonoidHom.comp
          (Pi.evalMonoidHom (fun x => J'.K x ⧸ (F x).Z) x)
      let Hb' : Subgroup (∀ x, J'.K x ⧸ (F x).Z) := Hb.comap Ψ
      have back : ∀ h ∈ Hb, (fun x => (ψ x).symm (h x)) ∈ Hb' := by
        intro h hh
        change Ψ (fun x => (ψ x).symm (h x)) ∈ Hb
        have : Ψ (fun x => (ψ x).symm (h x)) = h :=
          funext fun x => (ψ x).apply_symm_apply (h x)
        rwa [this]
      have honto : ∀ x c, ∃ h ∈ Hb', h x = c := by
        intro x c
        obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (Z x) (ψ x c)
        have : t ∈ Hq x := by
          rw [htop x]
          trivial
        obtain ⟨h, hh, eq⟩ := this
        refine ⟨_, back h hh, ?_⟩
        have eq' : h x = ψ x c := eq.trans ht
        rw [eq', (ψ x).symm_apply_apply]
      have nq' : ∀ s s' : Slot J' (fun x => (F x).toSlotBase),
          ∀ f : (F s.1).Kt s.2 →* (F s'.1).Kt s'.2,
          Function.Surjective f → ¬ socle ((F s.1).Kt s.2) ≤ f.ker := by
        intro s s' f hf hker
        exact nq (m s.1) (m s'.1) s.2 s'.2 (QuotientGroup.lift _ f hker)
          (QuotientGroup.lift_surjective_of_surjective _ f hf hker)
      have himg : ∀ U : Finset J'.X, U.card ≤ k1 →
          ∀ s ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U,
          ∃ h ∈ Hb', ∀ v : U, h v.1 = (s v : J'.K v.1 ⧸ (F v.1).Z) := by
        intro U hU s hs
        obtain ⟨h, hh, eq⟩ := fwd U hU _ hs
        refine ⟨_, back h hh, fun v => ?_⟩
        apply (ψ v.1).injective
        rw [(ψ v.1).apply_symm_apply]
        refine (mul_left_cancel (a := y0 v.1) ?_).trans (ψmk v.1 (s v)).symm
        rw [← eq v]
        change ((g v.1 * (s v).1 : J.K v.1) : J.K v.1 ⧸ Z v.1) = _
        rw [QuotientGroup.mk_mul, hg]
      have hlift : ∀ U : Finset J'.X, U.card ≤ k1 → ∀ h ∈ Hb',
          ∃ s ∈ J.shiftFamily g Hq (J.cohFixpoint (k0 + k1)) U, ∀ v : U,
            (s v : J'.K v.1 ⧸ (F v.1).Z) = h v.1 := by
        intro U hU h hh
        obtain ⟨u, hu, eq⟩ := bwd U hU (Ψ h) hh
        have hU' : U.card ≤ k0 + k1 := hU.trans (by omega)
        obtain ⟨s, hs⟩ := Instance.exists_unshift hmem hU' hu
        refine ⟨s, ?_, fun v => ?_⟩
        · change J.unshift g Hq U s ∈ J.cohFixpoint (k0 + k1) U
          rw [hs]
          exact hu
        · apply (ψ v.1).injective
          refine (ψmk v.1 (s v)).trans (mul_left_cancel (a := y0 v.1) ?_)
          change _ = y0 v.1 * (Ψ h) v.1
          rw [← eq v, ← hs]
          change _ = ((g v.1 * (s v).1 : J.K v.1) : J.K v.1 ⧸ Z v.1)
          rw [QuotientGroup.mk_mul, hg]
      have hk : k1 ≤ k0 + k1 := by omega
      exact sol_of_slot_frames J' F Hb' honto nq' hT hQ r k1 hcos' har' hA _
        (PinningAux.cohFamily_mono J' hk hS') hne'
        (fun U hU => hmal U (hU.trans hk)) himg hlift
    · -- Some domain shrinks: induction.
      obtain ⟨x0, hx0⟩ := not_forall.mp htop
      have lt : (∑ x, Nat.card (J'.K x)) < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ _, ?_⟩
        · exact Subgroup.card_le_card_group (Hq x)
        · refine lt_of_le_of_ne (Subgroup.card_le_card_group (Hq x0)) fun h => ?_
          exact hx0 (Subgroup.eq_top_of_card_eq (Hq x0) h)
      exact IH _ lt J' rfl hcos' hover' har'
        (PinningAux.accepts_of_family J' hS' hne')

/-- The slot data with no slot and `A` trivial. -/
def noSlots (Y : Type) [Group Y] : SlotData Y where
  count := 0
  kernel := Fin.elim0
  kernel_normal j := j.elim0
  aux := ⊥
  aux_normal := inferInstance

/-- A Phase-A member of the family carries the data with no slot. -/
theorem noSlots_ok {ι : Type} (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (i : ι) (hi : IsPhaseA (G i)) : ModelOK (phaseAClass G) T Q (noSlots (G i)) ⊥ where
  Z_comm a ha b _ := by rw [Subgroup.mem_bot.mp ha, one_mul, mul_one]
  Z_le := bot_le
  kernel_injective j := j.elim0
  phaseB j := j.elim0
  monolithic j := j.elim0
  nonabelian j := j.elim0
  phaseA := phaseA_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) hi
  solvable := by
    have : (noSlots (G i)).total ⊓ (noSlots (G i)).aux = ⊥ := inf_bot_eq _
    rw [this]
    infer_instance
  central j := j.elim0
  covered := by
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun iso => ?_⟩
    have top : (⨅ j : Fin (noSlots (G i)).count,
        ((Q ((fun j : Fin (noSlots (G i)).count => (j.elim0 : τ)) j)).map
          (iso j).toMonoidHom).comap
          (QuotientGroup.mk' ((noSlots (G i)).kernel j)) : Subgroup (G i)) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun j => j.elim0)
    exact ⟨i, hi, ⟨(MulEquiv.subgroupCongr top).trans Subgroup.topEquiv⟩⟩

end CentralCoverAux

open CentralCoverAux in
/-- Theorem 4.10, central-cover lifting over Phase-B groups. -/
theorem thm_4_10_proved {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal]
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (hquot : ∃ i, Nonempty (K ⧸ Z ≃* G i))
    (hproper : ∀ H : Subgroup K, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (S : ∀ i, IsPhaseB (G i) → SlotData (G i)) (SK : SlotData K)
    (hZK : Z ≤ SK.total ⊓ SK.aux)
    (hS : ∀ i (h : IsPhaseB (G i)), (S i h).Admissible (phaseAClass G))
    (hSK : SK.Admissible (phaseAClass G))
    (hnq : ∀ i (h : IsPhaseB (G i)) i' (h' : IsPhaseB (G i')), (S i h).NonQuotient (S i' h'))
    (hnqK : ∀ i (h : IsPhaseB (G i)), (S i h).NonQuotient SK ∧ SK.NonQuotient (S i h))
    (hnqKK : SK.NonQuotient SK)
    (hcentral : ∀ j, ⁅SK.monolithLift j, Z⁆ = ⊥)
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (hcover : ∀ i (h : IsPhaseB (G i)), (S i h).Covered (phaseAClass G) T Q)
    (hcoverK : SK.Covered (phaseAClass G) T Q)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k := by
  classical
  have quotA : ∀ (Y : Type) [Group Y] (D : SlotData Y), D.Admissible (phaseAClass G) →
      IsPhaseA (Y ⧸ D.aux) := by
    intro Y _ D h
    obtain ⟨i, hi, ⟨f⟩⟩ := h.quotient_aux
    exact phaseA_of_surjective f.symm.toMonoidHom f.symm.surjective hi
  let data : ∀ i, SlotData (G i) := fun i =>
    if h : IsPhaseB (G i) then S i h else noSlots (G i)
  have dataB : ∀ i (h : IsPhaseB (G i)), data i = S i h := fun i h => by simp [data, h]
  have dataA : ∀ i, ¬ IsPhaseB (G i) → data i = noSlots (G i) := fun i h => by simp [data, h]
  let M : ι ⊕ Unit → Model := Sum.elim
    (fun i => ⟨G i, inferInstance, inferInstance, data i, ⊥, inferInstance⟩)
    (fun _ => ⟨K, inferInstance, inferInstance, SK, Z, inferInstance⟩)
  have okG : ∀ i, ModelOK (phaseAClass G) T Q (data i) ⊥ := by
    intro i
    by_cases h : IsPhaseB (G i)
    · rw [dataB i h]
      have adm := hS i h
      exact
        { Z_comm := fun a ha b _ => by rw [Subgroup.mem_bot.mp ha, one_mul, mul_one]
          Z_le := bot_le
          kernel_injective := adm.kernel_injective
          phaseB := adm.phaseB
          monolithic := adm.monolithic
          nonabelian := adm.nonabelian
          phaseA := quotA _ _ adm
          solvable := adm.solvable_total_aux
          central := fun j => Subgroup.commutator_bot_right _
          covered := hcover i h }
    · rw [dataA i h]
      exact noSlots_ok G i (not_not.mp h)
  have ok : ∀ m, ModelOK (phaseAClass G) T Q (M m).S (M m).Z := by
    rintro (i | _)
    · exact okG i
    · exact
        { Z_comm := hZ
          Z_le := hZK
          kernel_injective := hSK.kernel_injective
          phaseB := hSK.phaseB
          monolithic := hSK.monolithic
          nonabelian := hSK.nonabelian
          phaseA := quotA _ _ hSK
          solvable := hSK.solvable_total_aux
          central := hcentral
          covered := hcoverK }
  -- No slot quotient of a model is a quotient of a slot quotient taken modulo its monolith.
  have fromG : ∀ i (D : SlotData (G i)), data i = D → 0 < D.count → IsPhaseB (G i) := by
    intro i D hD pos
    by_contra h
    rw [dataA i h] at hD
    subst hD
    exact absurd pos (lt_irrefl 0)
  have nqGG : ∀ i i', (data i).NonQuotient (data i') := by
    intro i i' j j'
    have h := fromG i (data i) rfl (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
    have h' := fromG i' (data i') rfl (Nat.lt_of_le_of_lt (Nat.zero_le _) j'.2)
    have all : (data i).NonQuotient (data i') := by
      rw [dataB i h, dataB i' h']
      exact hnq i h i' h'
    exact all j j'
  have nqGK : ∀ i, (data i).NonQuotient SK ∧ SK.NonQuotient (data i) := by
    intro i
    by_cases h : IsPhaseB (G i)
    · rw [dataB i h]
      exact hnqK i h
    · rw [dataA i h]
      exact ⟨fun j => j.elim0, fun _ j' => j'.elim0⟩
  have nq : ∀ m m', (M m).S.NonQuotient (M m').S := by
    rintro (i | _) (i' | _)
    · exact nqGG i i'
    · exact (nqGK i).1
    · exact (nqGK i').2
    · exact hnqKK
  have hq : ∀ m, familyClass G ((M m).Y ⧸ (M m).Z) := by
    rintro (i | _)
    · exact ⟨i, ⟨QuotientGroup.quotientBot⟩⟩
    · exact hquot
  exact solves_adjoin_cover G hsub hsolve K hproper hT hQ M ok (fun _ => ⟨MulEquiv.refl _⟩)
    ⟨MulEquiv.refl _⟩ hq nq r hr

end CosetCSP
