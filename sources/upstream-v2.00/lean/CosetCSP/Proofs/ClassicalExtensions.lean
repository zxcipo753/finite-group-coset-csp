/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.ChiefFactors
import CosetCSP.Proofs.CentralCover
import CosetCSP.Proofs.NonCentral
import CosetCSP.Proofs.SemisimpleLift
import CosetCSP.Proofs.OrthogonalCore
import CosetCSP.Proofs.Unique

/-!
# Theorem 8.2(2): `p`-group extensions of semilinear groups of small dimension

Given Schreier's conjecture. Let `Γ` be a group of semilinear permutations of dimension at most
`19` in characteristic `p`, all of whose subquotients satisfy factor-commutativity modulo `O_p`.
Then every extension of `Γ` by a `p`-group is solved. Every Phase-B section of `Γ` has exactly one
heavy chief factor at the top of its Phase-A residual, and so carries slot data with one slot.
-/

open scoped commutatorElement

namespace CosetCSP

namespace OneSlotAux

open SpreadAux ChiefAux FactorAux RadicalAux ClassInductionAux

/-- A smallest subgroup mapping onto the target has a solvable kernel. -/
theorem exists_cover {H K : Type} [Group H] [Group K] [Finite H] (π : H →* K)
    (hπ : Function.Surjective π) : ∃ M : Subgroup H, Function.Surjective (π.comp M.subtype) ∧
      Group.IsSolvable (π.comp M.subtype).ker := by
  obtain ⟨M, hM, hmin⟩ := wellFounded_lt.has_min {M : Subgroup H | M.map π = ⊤}
    ⟨⊤, Subgroup.map_top_of_surjective π hπ⟩
  have hM' : M.map π = ⊤ := hM
  have hs : Function.Surjective (π.comp M.subtype) := by
    intro y
    obtain ⟨x, hx, e⟩ : y ∈ M.map π := hM' ▸ Subgroup.mem_top y
    exact ⟨⟨x, hx⟩, e⟩
  have hfrat : (π.comp M.subtype).ker ≤ frattini M := by
    refine le_iInf fun X => le_iInf fun hX => ?_
    by_contra hk
    have htop : X ⊔ (π.comp M.subtype).ker = ⊤ :=
      hX.2 _ (lt_of_le_of_ne le_sup_left fun h => hk (h ▸ le_sup_right))
    have h1 : (X.map M.subtype).map π = ⊤ := by
      have h2 := congrArg (Subgroup.map (π.comp M.subtype)) htop
      rw [Subgroup.map_sup, Subgroup.map_top_of_surjective _ hs] at h2
      have h3 : (π.comp M.subtype).ker.map (π.comp M.subtype) = ⊥ := by
        rw [Subgroup.map_eq_bot_iff]
      rw [h3, sup_bot_eq] at h2
      rw [Subgroup.map_map]
      exact h2
    have h4 : X.map M.subtype < M := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le X) fun h => hX.1 ?_
      refine Subgroup.map_injective M.subtype_injective ?_
      rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hmin _ h1 h4
  refine ⟨M, hs, ?_⟩
  have : Group.IsNilpotent (frattini M) := frattini_nilpotent
  exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hfrat)
    (Subgroup.inclusion_injective hfrat)

/-- The Phase-A residual: the smallest normal subgroup with Phase-A quotient. -/
theorem exists_residual (K : Type) [Group K] [Finite K] :
    ∃ (A : Subgroup K) (_ : A.Normal), IsPhaseA (K ⧸ A) ∧
      ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → A ≤ N := by
  have htop : IsPhaseA (K ⧸ (⊤ : Subgroup K)) := by
    have : Subsingleton (K ⧸ (⊤ : Subgroup K)) := QuotientGroup.subsingleton_quotient_top
    exact NonCentralAux.phaseA_of_subsingleton _
  obtain ⟨A, ⟨hAn, hA⟩, hmin⟩ := Set.exists_min_image
    {N : Subgroup K | ∃ _ : N.Normal, IsPhaseA (K ⧸ N)} (fun N => Nat.card N) (Set.toFinite _)
    ⟨⊤, inferInstance, htop⟩
  refine ⟨A, hAn, hA, fun N hN hNA => ?_⟩
  let W : Bool → Subgroup K := fun b => bif b then A else N
  have : ∀ b, (W b).Normal := fun b => by
    cases b
    · exact hN
    · exact hAn
  have hW : ∀ b, IsPhaseA (K ⧸ W b) := fun b => by
    cases b
    · exact hNA
    · exact hA
  have hle : A ⊓ N ≤ (Pi.monoidHom fun b => QuotientGroup.mk' (W b)).ker := fun x hx =>
    MonoidHom.mem_ker.mpr (funext fun b => by
      cases b
      · exact (QuotientGroup.eq_one_iff x).mpr hx.2
      · exact (QuotientGroup.eq_one_iff x).mpr hx.1)
  let g : K ⧸ (A ⊓ N) →* ∀ b, K ⧸ W b := QuotientGroup.lift (A ⊓ N) _ hle
  have hg : Function.Injective g := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (A ⊓ N) x
    have h1 := fun b => congrFun (MonoidHom.mem_ker.mp hx) b
    exact (QuotientGroup.eq_one_iff y).mpr
      ⟨(QuotientGroup.eq_one_iff y).mp (h1 true), (QuotientGroup.eq_one_iff y).mp (h1 false)⟩
  have hAN : IsPhaseA (K ⧸ (A ⊓ N)) := by
    have h1 : IsPhaseA g.range := lem_4_9_subdirect_proved _ hW g.range
    exact phaseA_of_surjective (MonoidHom.ofInjective hg).symm.toMonoidHom
      (MonoidHom.ofInjective hg).symm.surjective h1
  have hcard := hmin (A ⊓ N) ⟨inferInstance, hAN⟩
  have h := Subgroup.eq_of_le_of_card_ge inf_le_left hcard
  exact h ▸ inf_le_right

theorem residual_perfect {K : Type} [Group K] [Finite K] (A : Subgroup K) [A.Normal]
    (hA : IsPhaseA (K ⧸ A)) (hres : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → A ≤ N) :
    ⁅A, A⁆ = A := by
  set A' : Subgroup K := (derivedLimit A).map A.subtype with hA'
  have hn : A'.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let c : A ≃* A := MulAut.conjNormal g
    exact ⟨c y, PGroupAux.derivedLimit_map_le c.toMonoidHom ⟨y, hy, rfl⟩,
      MulAut.conjNormal_apply g y⟩
  have hle : A' ≤ A := Subgroup.map_subtype_le _
  let f : K ⧸ A' →* K ⧸ A := QuotientGroup.map A' A (MonoidHom.id K) hle
  have hf : Function.Surjective f := QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective A).comp Function.surjective_id) _
  have hker : Group.IsSolvable f.ker := by
    have h1 : Group.IsSolvable (A.map (QuotientGroup.mk' A')) := by
      obtain ⟨n, hn⟩ := exists_derivedLimit_eq A
      let q := (QuotientGroup.mk' A').subgroupMap A
      have hq : Function.Surjective q := (QuotientGroup.mk' A').subgroupMap_surjective A
      refine ⟨⟨n, ?_⟩⟩
      rw [← map_derivedSeries_eq hq, Subgroup.map_eq_bot_iff, ← hn]
      intro x hx
      exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩)
    have h2 : f.ker ≤ A.map (QuotientGroup.mk' A') := by
      intro x hx
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A' x
      exact ⟨y, (QuotientGroup.eq_one_iff y).mp hx, rfl⟩
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion h2)
      (Subgroup.inclusion_injective h2)
  have h3 : A ≤ A' := hres A' (PGroupAux.phaseA_of_solvableKernel f hf hker hA)
  have e : A' = A := le_antisymm hle h3
  have h4 : ⁅A', A'⁆ = A' := LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
  rwa [e] at h4

/-- Factor-commutativity modulo `O_p` for a faithful representation of admissible dimension. -/
theorem fc_of_faithful (p : ℕ) [Fact p.Prime] {k V X : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Group X] [Finite X] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k X V) (hρ : Function.Injective ρ)
    (hd : Module.finrank k V ≤ 15 ∨ (p = 2 ∧ Module.finrank k V ≤ 24)) :
    FactorCommutativity X (pCore p X) := by
  have hp : p.Prime := Fact.out
  intro E hE E' hE' hne
  let i : Factors X := ⟨E, hE⟩
  let j : Factors X := ⟨E', hE'⟩
  have hP := pair_lifts X i j fun e => hne (congrArg Subtype.val e)
  change (⁅lift i, lift j⁆ : Subgroup X) ≤ pCore p X
  refine lifts_commutator_le_pCore p i j ?_
  rintro ⟨g, hg⟩
  obtain ⟨a, q, hq, hoq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  refine ⟨a, Subtype.ext (hρ ?_)⟩
  change ρ (g ^ p ^ a) = ρ 1
  have hord : (orderOf (g ^ p ^ a)).Coprime p := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hoq ▸ dvd_mul_right _ _), hoq,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
    exact (hp.coprime_iff_not_dvd.mpr hq).symm
  rw [map_one]
  exact LinearFCAux.core_all _ p hp hd k X (lift i) (lift j) hP V rfl ρ _ (pow_mem hg _) hord

/-- Factor-commutativity in all subquotients of a semilinear group of admissible dimension. -/
theorem fc_semilinear (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p]
    (d : ℕ) (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) {H : Type} [Group H] [Finite H]
    (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
  by_contra h
  obtain ⟨M, hM, j, j', hjj, hviol⟩ := ImmunityAux.exists_cover_of_violation p N h
  have htop : ⁅(⊤ : Subgroup (⊤ : Subgroup M)), (⊤ : Subgroup (⊤ : Subgroup M))⁆ = ⊤ :=
    PermBoundAux.perfect_type hM
  obtain ⟨ρ, -, hρ, -⟩ := ResidualAux.semilinear_data d (φ.comp M.subtype)
    (hφ.comp M.subtype_injective) (fun x => hsl _) (⊤ : Subgroup M) htop
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let ε : M →* (⊤ : Subgroup M) := Subgroup.topEquiv.symm.toMonoidHom
  have hε : Function.Injective ε := Subgroup.topEquiv.symm.injective
  have hfc := fc_of_faithful p (ρ.comp ε) (fun a b e => hε (hρ e))
    (by rw [Module.finrank_fin_fun]; exact hd)
  exact hviol (hfc _ j.2 _ j'.2 fun e => hjj (Subtype.ext e))

/-- The simple factors of a minimal normal subgroup are permuted transitively. -/
theorem transitive {Q : Type} [Group Q] [Finite Q] (T : Subgroup Q) [T.Normal]
    (hT : IsMinimalNormal T) (hna : ¬ ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (π : Q →* Equiv.Perm (Factors T))
    (hπ : ∀ q i, (lift i).map (MulAut.conjNormal q : MulAut T).toMonoidHom = lift (π q i))
    (i j : Factors T) : ∃ q, π q i = j := by
  obtain ⟨-, hr, hs⟩ := minimal_data T hT hna
  obtain ⟨hsimp, hgen, hcomm⟩ := factors_data hr hs
  by_contra h
  push Not at h
  set M : Subgroup T := ⨆ l : {l : Factors T // ∃ q, π q i = l}, lift l.1 with hM
  have hn : (M.map T.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 : M.map (MulAut.conjNormal g : MulAut T).toMonoidHom ≤ M := by
      conv_lhs => rw [hM]
      rw [Subgroup.map_iSup]
      refine iSup_le fun ⟨l, q, hq⟩ => ?_
      rw [hπ]
      refine le_iSup (fun l : {l : Factors T // ∃ q, π q i = l} => lift l.1)
        ⟨π g l, g * q, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hq]
    exact ⟨_, h1 ⟨y, hy, rfl⟩, MulAut.conjNormal_apply g y⟩
  have hi : lift i ≤ M :=
    le_iSup (fun l : {l : Factors T // ∃ q, π q i = l} => lift l.1)
      ⟨i, 1, by rw [map_one, Equiv.Perm.one_apply]⟩
  have hne : M.map T.subtype ≠ ⊥ := fun e => by
    rw [Subgroup.map_eq_bot_iff_of_injective _ T.subtype_injective] at e
    exact lift_ne_bot i (le_bot_iff.mp (e ▸ hi))
  have htop : M = ⊤ := by
    refine Subgroup.map_injective T.subtype_injective ?_
    rw [(hT.2.2 _ hn (Subgroup.map_subtype_le _)).resolve_left hne, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  refine (hsimp j).2 fun a ha b _ => ?_
  have h1 : M ≤ Subgroup.centralizer ({a} : Set T) := by
    refine iSup_le fun ⟨l, q, hq⟩ x hx => Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ rfl
    exact hcomm j l (fun e => h q (hq.trans e.symm)) _ ha x hx
  exact Subgroup.mem_centralizer_iff.mp (h1 (htop ▸ Subgroup.mem_top b)) a rfl

/-- Residual commutativity in a section: the top chief factor `A` of the Phase-A residual commutes
with its centralizer modulo `O_p`. -/
theorem residual_section (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19 ∨ (p = 2 ∧ d ≤ 24)) {H K : Type} [Group H]
    [Finite H] [Group K] [Finite K] (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (L : Subgroup H), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (ψ : H →* K) (hψ : Function.Surjective ψ) (hψk : Group.IsSolvable ψ.ker)
    (A N : Subgroup K) [A.Normal] [N.Normal] (hA : ⁅A, A⁆ = A)
    (hmin : IsMinimalNormal (A.map (QuotientGroup.mk' N)))
    (hna : ¬ ∀ a ∈ A.map (QuotientGroup.mk' N), ∀ b ∈ A.map (QuotientGroup.mk' N),
      a * b = b * a)
    (hC : Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) = ⊥)
    (hB : ¬ IsPhaseA (K ⧸ N)) (hsol : Group.IsSolvable (A ⊓ N : Subgroup K)) :
    ⁅A, N⁆ ≤ pCore p K := by
  obtain ⟨T, hT⟩ : ∃ T : Subgroup (K ⧸ N), T = A.map (QuotientGroup.mk' N) := ⟨_, rfl⟩
  rw [← hT] at hmin hna hC
  have hTn : T.Normal := hmin.1
  obtain ⟨L, hL⟩ : ∃ L : Subgroup H, L = (derivedLimit (A.comap ψ)).map (A.comap ψ).subtype :=
    ⟨_, rfl⟩
  have hLn : L.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hL] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    let c : A.comap ψ ≃* A.comap ψ := MulAut.conjNormal g
    exact ⟨c y, PGroupAux.derivedLimit_map_le c.toMonoidHom ⟨y, hy, rfl⟩,
      MulAut.conjNormal_apply g y⟩
  have hLp : ⁅L, L⁆ = L := by
    rw [hL]
    exact LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
  have hLt : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ := PermBoundAux.perfect_type hLp
  have hψL : L.map ψ = A := by
    rw [hL, PGroupAux.map_derivedLimit_comap ψ hψ (A.comap ψ) A rfl,
      derivedLimit_of_perfect (PermBoundAux.perfect_type hA), ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have hmem : ∀ l : L, QuotientGroup.mk' N (ψ l) ∈ T := fun l =>
    hT ▸ ⟨ψ l, hψL ▸ Subgroup.mem_map_of_mem ψ l.2, rfl⟩
  let f : L →* T := (((QuotientGroup.mk' N).comp ψ).comp L.subtype).codRestrict T hmem
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨a, ha, rfl⟩ := hT.le ht
    obtain ⟨l, hl, rfl⟩ := hψL.ge ha
    exact ⟨⟨l, hl⟩, rfl⟩
  have hcomap : Group.IsSolvable ((A ⊓ N).comap ψ) := PGroupAux.isSolvable_comap ψ hψk _ hsol
  have hAN : ∀ x : H, x ∈ L → ψ x ∈ N → x ∈ (A ⊓ N).comap ψ := fun x hx h =>
    ⟨hψL ▸ Subgroup.mem_map_of_mem ψ hx, h⟩
  have hfk : Group.IsSolvable f.ker := by
    have hin : ∀ x : f.ker, ((x : L) : H) ∈ (A ⊓ N).comap ψ := fun x =>
      hAN _ x.1.2 ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2))
    exact Group.isSolvable_of_isSolvable_injective
      (f := (L.subtype.comp f.ker.subtype).codRestrict _ hin) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨-, hr, hs⟩ := minimal_data T hmin hna
  obtain ⟨hsimp, -, -⟩ := factors_data hr hs
  have hradL : solvRadical L = f.ker := by
    refine le_antisymm ?_ (le_solvRadical _ inferInstance hfk)
    have h1 := solvRadical_map_le f hf
    rw [hr] at h1
    intro x hx
    exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp (h1 ⟨x, hx, rfl⟩))
  -- the structure of `L / O_solv(L)`
  let e1 : L ⧸ solvRadical L ≃* T := (QuotientGroup.quotientMulEquivOfEq hradL).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  have hTinj : Function.Injective (rad T) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hr]
  let e2 : T ≃* T ⧸ solvRadical T :=
    MulEquiv.ofBijective (rad T) ⟨hTinj, QuotientGroup.mk'_surjective _⟩
  let c : K ⧸ N →* MulAut T := MulAut.conjNormal
  obtain ⟨σ, hσ⟩ := ResidualAux.factor_action (MulAut.conjNormal (H := T))
  have htrans := transitive T hmin hna σ hσ
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hmin.2.1
  have htopT : socle (T ⧸ solvRadical T) = ⊤ := by
    rw [← PGroupAux.socle_map_equiv e2, hs]
    exact Subgroup.map_top_of_surjective _ e2.surjective
  have hne : Nonempty (Factors T) := by
    obtain ⟨M, hM, -⟩ := PhaseAAux.exists_minimalNormal_le (⊤ : Subgroup (T ⧸ solvRadical T))
      inferInstance (by
        have : Nontrivial (T ⧸ solvRadical T) := e2.symm.toEquiv.nontrivial
        exact top_ne_bot)
    by_contra h
    have h1 : socle (T ⧸ solvRadical T) ≤ ⊥ :=
      (SocleStructureAux.socle_le_iSup_factors (PhaseAAux.solvRadical_quotient_eq_bot T)).trans
        (iSup_le fun E => absurd ⟨⟨E.1, E.2⟩⟩ h)
    have h2 : M ≤ socle (T ⧸ solvRadical T) :=
      le_iSup (fun N : {N : Subgroup (T ⧸ solvRadical T) // IsMinimalNormal N} => N.1) ⟨M, hM⟩
    exact hM.2.1 (le_bot_iff.mp (h2.trans h1))
  obtain ⟨i0⟩ := hne
  have hiso : ∀ i : Factors T, Nonempty (lift i ≃* lift i0) := by
    intro i
    obtain ⟨q, hq⟩ := htrans i i0
    exact ⟨((c q).subgroupMap (lift i)).trans
      (MulEquiv.subgroupCongr ((hσ q i).trans (congrArg lift hq)))⟩
  have hfac : ∀ E : socleFactors (T ⧸ solvRadical T), Nonempty (E.1 ≃* lift i0) := by
    intro E
    let i : Factors T := ⟨E.1, E.2⟩
    let g : lift i ≃* i.1 := ((lift i).equivMapOfInjective (rad T) hTinj).trans
      (MulEquiv.subgroupCongr (map_lift i))
    exact ⟨g.symm.trans (hiso i).some⟩
  have hsimple : IsSimpleGroup (lift i0) := (hsimp i0).1
  obtain ⟨esoc⟩ := (text_socle_decomposition_proved _
    (PhaseAAux.solvRadical_quotient_eq_bot T)).2
  let e3 : L ⧸ solvRadical L ≃* (Fin (Nat.card (Factors T)) → lift i0) :=
    e1.trans <| e2.trans <| Subgroup.topEquiv.symm.trans <|
      (MulEquiv.subgroupCongr htopT.symm).trans <| esoc.trans <|
      (MulEquiv.piCongrRight fun E => (hfac E).some).trans
        (MulEquiv.arrowCongr (Finite.equivFin (Factors T)) (MulEquiv.refl _))
  have hR : L ⊓ N.comap ψ ≤ solvRadical H := by
    have hle : L ⊓ N.comap ψ ≤ (A ⊓ N).comap ψ := fun x hx => hAN x hx.1 hx.2
    refine le_solvRadical _ inferInstance ?_
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
  have hcomm : ⁅L, N.comap ψ⁆ ≤ pCore p H := by
    by_cases hS : IsPhaseB (lift i0)
    · exact ResidualAux.residual_phaseB hOut p d (by omega) φ hφ hsl L hLt hS e3 _ hR
    have hSA : IsPhaseA (lift i0) := not_not.mp hS
    have hnsT : ¬ Group.IsSolvable σ.range := by
      intro hsolv
      refine hB ?_
      let E : Factors T → Subgroup (K ⧸ N) := fun i => (lift i).map T.subtype
      let g : ∀ i : Factors T, lift i ≃* E i := fun i =>
        (lift i).equivMapOfInjective T.subtype T.subtype_injective
      obtain ⟨-, hgen, -⟩ := factors_data hr hs
      refine phaseA_of_factors hOut E (fun i => ?_) (fun i hab => ?_) (fun i => ?_)
        (fun q hq => ?_) σ (fun q i => ?_) hsolv
      · have := (hsimp i).1
        exact (g i).symm.isSimpleGroup
      · refine (hsimp i).2 fun a ha b hb => ?_
        have h1 := congrArg (g i).symm (hab (g i ⟨a, ha⟩) (g i ⟨b, hb⟩))
        rw [map_mul, map_mul, (g i).symm_apply_apply, (g i).symm_apply_apply] at h1
        exact congrArg Subtype.val h1
      · exact phaseA_of_surjective ((hiso i).some.symm.trans (g i)).toMonoidHom
          ((hiso i).some.symm.trans (g i)).surjective hSA
      · have h1 : q ∈ Subgroup.centralizer (T : Set (K ⧸ N)) := by
          refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
          have h2 : T ≤ Subgroup.centralizer ({q} : Set (K ⧸ N)) := by
            have e : T = ⨆ i, E i := by
              rw [← Subgroup.map_iSup, hgen, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
            conv_lhs => rw [e]
            refine iSup_le fun i y hy => Subgroup.mem_centralizer_iff.mpr ?_
            rintro _ rfl
            exact hq i y hy
          exact (Subgroup.mem_centralizer_iff.mp (h2 hx) q rfl).symm
        rwa [hC, Subgroup.mem_bot] at h1
      · change ((lift i).map T.subtype).map (MulAut.conj q).toMonoidHom =
          (lift (σ q i)).map T.subtype
        rw [← hσ, Subgroup.map_map, Subgroup.map_map]
        congr 1
    have h5 : 5 ≤ Nat.card (Factors T) := by
      by_contra h
      have h4 : Nat.card (Factors T) ≤ 4 := by omega
      have : Group.IsSolvable (Equiv.Perm (Factors T)) := Equiv.Perm.isSolvable h4
      exact hnsT inferInstance
    -- the factors of `L` correspond to the factors of `T`
    choose β hβ using fun i : Factors T => ImmunityAux.factor_of_surjective f hf i
    have hβinj : Function.Injective β := fun a b e => by
      have h1 : lift a = lift b := by rw [← hβ a, ← hβ b, e]
      exact Subtype.ext (by rw [← map_lift a, ← map_lift b, h1])
    have hcard : Nat.card (Factors L) = Nat.card (Factors T) := by
      let g : L ⧸ solvRadical L ≃* T ⧸ solvRadical T := e1.trans e2
      refine Nat.card_congr (Equiv.ofBijective (fun i : Factors L =>
        (⟨i.1.map g.toMonoidHom, PGroupAux.socleFactors_map g i.2⟩ : Factors T)) ⟨?_, ?_⟩)
      · intro a b e
        exact Subtype.ext (Subgroup.map_injective (f := g.toMonoidHom) g.injective
          (congrArg Subtype.val e))
      · intro y
        have h1 := PGroupAux.socleFactors_map g.symm y.2
        refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
        change (y.1.map g.symm.toMonoidHom).map g.toMonoidHom = y.1
        rw [Subgroup.map_map]
        have : g.toMonoidHom.comp g.symm.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x => g.apply_symm_apply x
        rw [this, Subgroup.map_id]
    have hβsurj : Function.Surjective β := by
      have : Finite (Factors L) := inferInstance
      exact (hβinj.bijective_of_nat_card_le hcard.le).2
    have hequi : ∀ (h : H) (i : Factors T),
        (lift (β i)).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
          lift (β (σ (QuotientGroup.mk' N (ψ h)) i)) := by
      intro h i
      obtain ⟨τ, hτ⟩ := ResidualAux.factor_action (MulAut.conjNormal (H := L))
      obtain ⟨i', hi'⟩ := hβsurj (τ h (β i))
      have hff : f.comp (MulAut.conjNormal h : MulAut L).toMonoidHom =
          (c (QuotientGroup.mk' N (ψ h))).toMonoidHom.comp f := by
        refine MonoidHom.ext fun l => Subtype.ext ?_
        change QuotientGroup.mk' N (ψ ((MulAut.conjNormal h : MulAut L) l : H)) =
          QuotientGroup.mk' N (ψ h) * QuotientGroup.mk' N (ψ l) *
            (QuotientGroup.mk' N (ψ h))⁻¹
        rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      have h1 : lift i' = lift (σ (QuotientGroup.mk' N (ψ h)) i) := by
        rw [← hβ i', hi', ← hτ, Subgroup.map_map, hff, ← Subgroup.map_map, hβ]
        exact hσ _ i
      have h2 : i' = σ (QuotientGroup.mk' N (ψ h)) i :=
        Subtype.ext (by rw [← map_lift i', h1, map_lift])
      rw [hτ, ← hi', h2]
    have hπsurj : Function.Surjective ((QuotientGroup.mk' N).comp ψ) :=
      (QuotientGroup.mk'_surjective N).comp hψ
    refine ResidualAux.residual_transitive p d hd φ hφ hsl L hLt (hfc L hLt (hcard ▸ h5)) e3 h5
      ?_ ?_
      (N.comap ψ) hR
    · intro E hE E' hE'
      obtain ⟨a, ha⟩ := hβsurj ⟨E, hE⟩
      obtain ⟨b, hb⟩ := hβsurj ⟨E', hE'⟩
      obtain ⟨q, hq⟩ := htrans a b
      obtain ⟨h, rfl⟩ := hπsurj q
      refine ⟨h, ?_⟩
      change (lift (⟨E, hE⟩ : Factors L)).map _ = lift (⟨E', hE'⟩ : Factors L)
      rw [← ha, ← hb, hequi, ← hq]
      rfl
    · rintro ⟨n, hn⟩
      refine hnsT ⟨⟨n, ?_⟩⟩
      have hsur : Function.Surjective (σ.rangeRestrict.comp ((QuotientGroup.mk' N).comp ψ)) :=
        σ.rangeRestrict_surjective.comp hπsurj
      rw [← map_derivedSeries_eq hsur, Subgroup.map_eq_bot_iff]
      intro h hh
      refine MonoidHom.mem_ker.mpr (Subtype.ext (Equiv.ext fun i => ?_))
      change σ (QuotientGroup.mk' N (ψ h)) i = i
      have h1 := hn h hh (β i).1 (β i).2
      change (lift (β i)).map _ = lift (β i) at h1
      rw [hequi] at h1
      exact hβinj (Subtype.ext (by rw [← map_lift (β _), h1, map_lift]))
  have e : ⁅A, N⁆ = (⁅L, N.comap ψ⁆).map ψ := by
    rw [Subgroup.map_commutator, hψL, Subgroup.map_comap_eq_self_of_surjective hψ]
  rw [e]
  exact (Subgroup.map_mono hcomm).trans (ImmunityAux.pCore_map_le p ψ hψ)

/-- A finite group has a supplement of its socle meeting it in a solvable group. -/
theorem exists_supplement (X : Type) [Group X] [Finite X] :
    ∃ Q : Subgroup X, socle X ⊔ Q = ⊤ ∧ Group.IsSolvable (socle X ⊓ Q : Subgroup X) := by
  obtain ⟨Q, hQ, hmin⟩ := wellFounded_lt.has_min {Q : Subgroup X | socle X ⊔ Q = ⊤}
    ⟨⊤, sup_top_eq _⟩
  have hQ' : socle X ⊔ Q = ⊤ := hQ
  refine ⟨Q, hQ', ?_⟩
  set I : Subgroup Q := (socle X).subgroupOf Q with hI
  have hfrat : I ≤ frattini Q := by
    refine le_iInf fun M => le_iInf fun hM => ?_
    by_contra hk
    have htop : M ⊔ I = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun h => hk (h ▸ le_sup_right))
    have h1 : socle X ⊔ M.map Q.subtype = ⊤ := by
      refine eq_top_iff.mpr (hQ' ▸ sup_le le_sup_left ?_)
      have h2 := congrArg (Subgroup.map Q.subtype) htop
      rw [Subgroup.map_sup, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
      refine h2.ge.trans (sup_le le_sup_right (le_sup_of_le_left ?_))
      rw [hI, Subgroup.subgroupOf_map_subtype]
      exact inf_le_left
    have h4 : M.map Q.subtype < Q := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le M) fun h => hM.1 ?_
      refine Subgroup.map_injective Q.subtype_injective ?_
      rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hmin _ h1 h4
  have : Group.IsNilpotent (frattini Q) := frattini_nilpotent
  have hIs : Group.IsSolvable I := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hfrat) (Subgroup.inclusion_injective hfrat)
  let g : (socle X ⊓ Q : Subgroup X) →* I :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Group.isSolvable_of_isSolvable_injective (f := g) fun a b e =>
    Subtype.ext (congrArg (fun z : I => ((z : Q) : X)) e)

/-- Residual commutativity in `K`: a top chief factor `A / (A ∩ N)` of a perfect normal subgroup
`A` which has trivial centralizer in the Phase-B quotient `K / N` satisfies `[A, N] ≤ O_p(K)`. -/
def ResidualCommutes (p : ℕ) (K : Type) [Group K] : Prop :=
  ∀ (A N : Subgroup K) [A.Normal] [N.Normal], ⁅A, A⁆ = A →
    IsMinimalNormal (A.map (QuotientGroup.mk' N)) →
    (¬ ∀ a ∈ A.map (QuotientGroup.mk' N), ∀ b ∈ A.map (QuotientGroup.mk' N), a * b = b * a) →
    Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) = ⊥ →
    ¬ IsPhaseA (K ⧸ N) → Group.IsSolvable (A ⊓ N : Subgroup K) → ⁅A, N⁆ ≤ pCore p K

/-- The slot data, with one slot, of a Phase-B group without ten independent perfect subgroups
and with residual commutativity. -/
theorem one_slot (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {K : Type} [Group K]
    [Finite K] (h10 : ¬ Spread K 10) (hcom : ResidualCommutes p K)
    (hK : IsPhaseB K) (FA : GroupClass)
    (hFA1 : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → FA (K ⧸ N))
    (hFA2 : ∀ U : Subgroup K, IsPhaseA U → FA U) {τ : Type} (T : τ → Type)
    [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hmodel : ∀ (N : Subgroup K) [N.Normal], ∃ t, Nonempty (T t ≃* K ⧸ N))
    (hQ : ∀ t, Group.IsSolvable (socle (T t) ⊓ Q t : Subgroup (T t))) :
    ∃ S : SlotData K, S.Hypothesis3 p FA ∧ S.Covered FA T Q ∧ S.aux ≠ ⊥ ∧
      ∀ Z : Subgroup K, Z.Normal → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) → Z ≤ S.total := by
  obtain ⟨A, hAn, hAq, hres⟩ := exists_residual K
  have hAp := residual_perfect A hAq hres
  have hAne : A ≠ ⊥ := fun h => hK (phaseA_of_surjective
    ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).toMonoidHom
    ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).surjective hAq)
  obtain ⟨D, hDn, hDA, hDne, hDmax⟩ := exists_below A hAne
  obtain ⟨N, hNn, hint, hmin, hna, hcen, hB, -⟩ := chief hOut A D hDA hDne hDmax hAp hres
  have hDs := solvable_below hOut A D hDA hDne hDmax hAp hres h10
  have hANs : Group.IsSolvable (A ⊓ N : Subgroup K) := by
    rw [hint]
    exact hDs
  have hcomm := hcom A N hAp hmin hna hcen hB hANs
  obtain ⟨M, hM⟩ : ∃ M : Subgroup (K ⧸ N), M = A.map (QuotientGroup.mk' N) := ⟨_, rfl⟩
  rw [← hM] at hmin hna hcen
  have hMn : M.Normal := hmin.1
  have huniq : ∀ W : Subgroup (K ⧸ N), IsMinimalNormal W → W = M := by
    intro W hW
    have : W.Normal := hW.1
    rcases hW.2.2 (W ⊓ M) inferInstance inf_le_left with h | h
    · refine absurd ((Subgroup.eq_bot_iff_forall W).mpr fun w hw => ?_) hW.2.1
      have h1 : w ∈ Subgroup.centralizer (M : Set (K ⧸ N)) := by
        refine Subgroup.mem_centralizer_iff.mpr fun m hm => ?_
        have h2 : ⁅m, w⁆ ∈ M ⊓ W :=
          Subgroup.commutator_le_inf M W (Subgroup.commutator_mem_commutator hm hw)
        rw [inf_comm, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
        exact h2
      rwa [hcen, Subgroup.mem_bot] at h1
    · have h1 : W ≤ M := h ▸ inf_le_right
      exact (hmin.2.2 W hW.1 h1).resolve_left hW.2.1
  have hsoc : socle (K ⧸ N) = M :=
    le_antisymm (iSup_le fun W => (huniq W.1 W.2).le)
      (le_iSup (fun W : {W : Subgroup (K ⧸ N) // IsMinimalNormal W} => W.1) ⟨M, hmin⟩)
  let S : SlotData K :=
    { count := 1
      kernel := fun _ => N
      kernel_normal := fun _ => hNn
      aux := A
      aux_normal := hAn }
  have htot : S.total = N := iInf_const
  have hlift : ∀ j : Fin S.count, S.monolithLift j = A := by
    intro j
    have h1 : (⨅ (j' : Fin 1) (_ : j' ≠ j), N) = ⊤ :=
      iInf_eq_top.mpr fun j' => iInf_eq_top.mpr fun h => absurd (Subsingleton.elim j' j) h
    have h2 : ((socle (K ⧸ N)).comap (QuotientGroup.mk' N) ⊓ A ⊓
        ⨅ (j' : Fin 1) (_ : j' ≠ j), N : Subgroup K) = A := by
      rw [h1, inf_top_eq, inf_eq_right, hsoc, hM]
      exact Subgroup.le_comap_map _ _
    change (derivedLimit ((socle (K ⧸ N)).comap (QuotientGroup.mk' N) ⊓ A ⊓
        ⨅ (j' : Fin 1) (_ : j' ≠ j), N : Subgroup K)).map (Subgroup.subtype _) = A
    rw [h2, derivedLimit_of_perfect (PermBoundAux.perfect_type hAp), ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have htotal : S.liftTotal = A := by
    refine le_antisymm (iSup_le fun j => (hlift j).le) ?_
    exact (hlift ⟨0, Nat.one_pos⟩).ge.trans (le_iSup (fun j => S.monolithLift j) _)
  have hsocne : socle (K ⧸ N) ≠ ⊥ := hsoc ▸ hmin.2.1
  have hphase : IsPhaseA ((K ⧸ N) ⧸ socle (K ⧸ N)) := by
    have hle : A ≤ (socle (K ⧸ N)).comap (QuotientGroup.mk' N) := by
      rw [hsoc, hM]
      exact Subgroup.le_comap_map _ _
    let g := QuotientGroup.map A (socle (K ⧸ N)) (QuotientGroup.mk' N) hle
    have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
      ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)) _
    exact phaseA_of_surjective g hg hAq
  have hH3 : S.Hypothesis3 p FA :=
    { count_pos := Nat.one_pos
      kernel_injective := fun a b _ => Subsingleton.elim (α := Fin 1) a b
      phaseB := fun _ => hB
      monolithic := fun _ => ⟨M, hmin, huniq⟩
      nonabelian := fun _ h => hna (by
        change ∀ a ∈ socle (K ⧸ N), ∀ b ∈ socle (K ⧸ N), a * b = b * a at h
        rwa [hsoc] at h)
      nonQuotient := fun _ _ g hg => by
        have h1 : Nat.card (K ⧸ N) ≤ Nat.card ((K ⧸ N) ⧸ socle (K ⧸ N)) :=
          Nat.card_le_card_of_surjective g hg
        have h2 : Nat.card ((K ⧸ N) ⧸ socle (K ⧸ N)) < Nat.card (K ⧸ N) := by
          have : Nontrivial (socle (K ⧸ N)) := (Subgroup.nontrivial_iff_ne_bot _).mpr hsocne
          rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (socle (K ⧸ N))]
          exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
        exact absurd h1 (not_le.mpr h2)
      phaseA_aux := hAq
      quotient_aux := hFA1 A hAq
      phaseA_slot := fun _ => hphase
      phaseA_liftTotal := by
        let g := QuotientGroup.map A S.liftTotal (MonoidHom.id K) htotal.ge
        have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
          ((QuotientGroup.mk'_surjective S.liftTotal).comp Function.surjective_id) _
        exact phaseA_of_surjective g hg hAq
      solvable_total_aux := by
        have : S.total ⊓ S.aux = A ⊓ N := by
          rw [htot, inf_comm]
        rw [this]
        exact hANs
      lift_lift := fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) h
      lift_total := fun j => by
        rw [hlift, htot]
        exact hcomm }
  refine ⟨S, hH3, ?_, hAne, fun Z hZ hab => ?_⟩
  · obtain ⟨t, ⟨iso0⟩⟩ := hmodel N
    refine ⟨fun _ => t, fun _ => ⟨iso0⟩, fun iso => ?_⟩
    obtain ⟨R, hR⟩ : ∃ R : Subgroup K, R = ⨅ _ : Fin 1,
        ((Q t).map (iso ⟨0, Nat.one_pos⟩).toMonoidHom).comap (QuotientGroup.mk' N) := ⟨_, rfl⟩
    have e : (⨅ j : Fin 1, ((Q t).map (iso j).toMonoidHom).comap (QuotientGroup.mk' N)) = R := by
      rw [hR]
      exact iInf_congr fun j => by rw [Subsingleton.elim j ⟨0, Nat.one_pos⟩]
    change FA (⨅ j : Fin 1, ((Q t).map (iso j).toMonoidHom).comap (QuotientGroup.mk' N) :
      Subgroup K)
    rw [e]
    refine hFA2 R ?_
    have hRQ : ∀ x ∈ R, QuotientGroup.mk' N x ∈ (Q t).map (iso ⟨0, Nat.one_pos⟩).toMonoidHom := by
      intro x hx
      rw [hR, iInf_const] at hx
      exact hx
    have hsolv : Group.IsSolvable (A.subgroupOf R) := by
      let m : A →* K ⧸ N := (QuotientGroup.mk' N).comp A.subtype
      have hmk : Group.IsSolvable m.ker := by
        have hin : ∀ x : m.ker, ((x : A) : K) ∈ A ⊓ N := fun x =>
          ⟨x.1.2, (QuotientGroup.eq_one_iff _).mp x.2⟩
        have := hANs
        exact Group.isSolvable_of_isSolvable_injective
          (f := (A.subtype.comp m.ker.subtype).codRestrict _ hin) fun a b e =>
            Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
      set V : Subgroup (K ⧸ N) :=
        (socle (T t) ⊓ Q t).map (iso ⟨0, Nat.one_pos⟩).toMonoidHom with hV
      have hVs : Group.IsSolvable V := by
        have := hQ t
        exact Group.isSolvable_of_surjective
          (f := (iso ⟨0, Nat.one_pos⟩).toMonoidHom.subgroupMap (socle (T t) ⊓ Q t))
          ((iso ⟨0, Nat.one_pos⟩).toMonoidHom.subgroupMap_surjective _)
      have hVm := PGroupAux.isSolvable_comap m hmk V hVs
      have hin : ∀ x : A.subgroupOf R, (⟨(x.1 : K), x.2⟩ : A) ∈ V.comap m := by
        intro x
        obtain ⟨y, hy, ey⟩ := hRQ x.1.1 x.1.2
        refine ⟨y, ⟨?_, hy⟩, ey⟩
        have h1 : QuotientGroup.mk' N (x.1 : K) ∈ socle (K ⧸ N) := by
          rw [hsoc, hM]
          exact ⟨_, x.2, rfl⟩
        rw [← PGroupAux.socle_map_equiv (iso ⟨0, Nat.one_pos⟩)] at h1
        obtain ⟨z, hz, ez⟩ := h1
        have : z = y := (iso ⟨0, Nat.one_pos⟩).injective (ez.trans ey.symm)
        exact this ▸ hz
      let w : A.subgroupOf R →* V.comap m :=
        { toFun := fun x => ⟨⟨(x.1 : K), x.2⟩, hin x⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact Group.isSolvable_of_isSolvable_injective (f := w) fun a b e =>
        Subtype.ext (Subtype.ext
          (congrArg (fun z : V.comap m => ((z : A) : K)) e))
    refine lem_4_9_extension_proved R (A.subgroupOf R) hsolv ?_
    let g : R ⧸ A.subgroupOf R →* K ⧸ A :=
      QuotientGroup.map (A.subgroupOf R) A R.subtype le_rfl
    have hg : Function.Injective g := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf R) x
      exact (QuotientGroup.eq_one_iff y).mpr ((QuotientGroup.eq_one_iff (y : K)).mp hx)
    have h1 : IsPhaseA g.range := lem_4_9_subgroup_proved _ hAq g.range
    exact phaseA_of_surjective (MonoidHom.ofInjective hg).symm.toMonoidHom
      (MonoidHom.ofInjective hg).symm.surjective h1
  · rw [htot]
    have := hZ
    intro z hz
    refine (QuotientGroup.eq_one_iff z).mp ?_
    set Zm : Subgroup (K ⧸ N) := Z.map (QuotientGroup.mk' N) with hZm
    have hZn : Zm.Normal := Subgroup.Normal.map hZ _ (QuotientGroup.mk'_surjective N)
    have hbot : Zm = ⊥ := by
      by_contra h
      obtain ⟨W, hW, hWZ⟩ := PhaseAAux.exists_minimalNormal_le Zm hZn h
      have hMZ : M ≤ Zm := huniq W hW ▸ hWZ
      refine hna fun a ha b hb => ?_
      obtain ⟨x, hx, rfl⟩ := hMZ ha
      obtain ⟨y, hy, rfl⟩ := hMZ hb
      rw [← map_mul, ← map_mul, hab x hx y hy]
    exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem _ hz)

/-- Adjoining all Phase-B sections of `Γ` to a solved family of Phase-A groups which contains the
Phase-A sections. -/
theorem sections_solved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ]
    [Finite Γ] (h10 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ¬ Spread (H ⧸ N) 10)
    (hcom : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ResidualCommutes p (H ⧸ N))
    (hfc : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal],
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t') (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (hQs : ∀ t, Group.IsSolvable (socle (T t) ⊓ Q t : Subgroup (T t)))
    (hmodel : ∀ s : Sec Γ (⊤ : Subgroup Γ), ∃ t, Nonempty (T t ≃* s.Grp))
    {ι : Type} [Finite ι] (A : ι → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (hAsub : ∀ (i : ι) (H : Subgroup (A i)), ∃ j, Nonempty (H ≃* A j))
    (hAA : ∀ i, IsPhaseA (A i))
    (hAsol : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass A) r' k₀)
    (hAsec : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      ∃ i, Nonempty (H ⧸ N ≃* A i)) :
    ∃ (κ : Type) (_ : Finite κ) (G : κ → Type) (_ : ∀ j, Group (G j)) (_ : ∀ j, Finite (G j)),
      (∀ (j : κ) (H : Subgroup (G j)), ∃ j', Nonempty (H ≃* G j')) ∧
      (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀) ∧
      (∀ i, ∃ j, Nonempty (A i ≃* G j)) ∧
      (∀ j, IsPhaseA (G j) → ∃ i, Nonempty (G j ≃* A i)) ∧
      (∀ H : Subgroup Γ, ∃ j, Nonempty (H ≃* G j)) ∧
      (∀ j, IsPhaseB (G j) → HasStructuredSlots (G j) p (familyClass A) T Q) := by
  classical
  let V := PGroupAux.Join A (fun s : Sec Γ (⊤ : Subgroup Γ) => s.Grp)
  let Z₀ : Set (ι ⊕ Sec Γ (⊤ : Subgroup Γ)) := Set.range Sum.inl
  let XB : Set (ι ⊕ Sec Γ (⊤ : Subgroup Γ)) := {i | ∃ s, i = .inr s ∧ IsPhaseB s.Grp}
  have hZ₀ : ∀ (M : Type) [Group M], familyClass A M → PGroupAux.fam V Z₀ M := by
    rintro M _ ⟨j, ⟨e⟩⟩
    exact (PGroupAux.fam_iff V _ _).mpr ⟨.inl j, ⟨j, rfl⟩, ⟨e⟩⟩
  -- a Phase-A section belongs to the base family
  have hAmem : ∀ (s : Sec Γ (⊤ : Subgroup Γ)) (M : Type) [Group M], IsPhaseA M →
      Nonempty (M ≃* s.Grp) → familyClass A M := by
    rintro s M _ hM ⟨e⟩
    have hs : IsPhaseA s.Grp := phaseA_of_surjective e.toMonoidHom e.surjective hM
    obtain ⟨i, ⟨g⟩⟩ := hAsec s.H s.N hs
    exact ⟨i, ⟨e.trans g⟩⟩
  have hbase : PGroupAux.SubClosed V Z₀ := by
    rintro _ ⟨j, rfl⟩ H
    obtain ⟨j', ⟨e⟩⟩ := hAsub j (show Subgroup (A j) from H)
    exact (PGroupAux.fam_iff V _ _).mpr ⟨.inl j', ⟨j', rfl⟩, ⟨e⟩⟩
  have hbaseSol : Solved (PGroupAux.fam V Z₀) := by
    intro r' hr'
    obtain ⟨k, hk⟩ := hAsol r' hr'
    refine ⟨k, cohSolves_mono (fun M _ hM => ?_) hk⟩
    obtain ⟨_, ⟨j, rfl⟩, ⟨e⟩⟩ := (PGroupAux.fam_iff V _ _).mp hM
    exact ⟨j, ⟨e⟩⟩
  have hXsub : ∀ i ∈ XB, ∀ H : Subgroup (V i), PGroupAux.fam V (Z₀ ∪ XB) H := by
    rintro _ ⟨s, rfl, -⟩ H
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup s (show Subgroup s.Grp from H)
    by_cases hu : IsPhaseA u.Grp
    · exact PGroupAux.fam_mono V Set.subset_union_left _ (hZ₀ _ (hAmem u _
        (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hu) ⟨e⟩))
    · exact (PGroupAux.fam_iff V _ _).mpr ⟨.inr u, Or.inr ⟨u, rfl, hu⟩, ⟨e⟩⟩
  have htop : ∀ s : Sec Γ (⊤ : Subgroup Γ), ∀ (N : Subgroup s.Grp) [N.Normal],
      ∃ u : Sec Γ (⊤ : Subgroup Γ), Nonempty (s.Grp ⧸ N ≃* u.Grp) := by
    intro s N _
    refine exists_sec_quotient s N fun x _ => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective s.N x
    exact ⟨y, trivial, rfl⟩
  -- the slot data of a Phase-B section
  have hslots : ∀ s : Sec Γ (⊤ : Subgroup Γ), IsPhaseB s.Grp → ∀ FA : GroupClass,
      (∀ (M : Type) [Group M], familyClass A M → FA M) →
      ∃ S : SlotData s.Grp, S.Hypothesis3 p FA ∧ S.Covered FA T Q ∧ S.aux ≠ ⊥ ∧
        ∀ Z : Subgroup s.Grp, Z.Normal → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) → Z ≤ S.total := by
    intro s hs FA hFA
    refine one_slot hOut p (h10 s.H s.N) (hcom s.H s.N) hs FA (fun N _ hN => ?_)
      (fun U hU => ?_) T Q (fun N _ => ?_) hQs
    · obtain ⟨u, e⟩ := htop s N
      exact hFA _ (hAmem u _ hN e)
    · obtain ⟨u, e⟩ := exists_sec_subgroup s U
      exact hFA _ (hAmem u _ hU e)
    · obtain ⟨u, ⟨e⟩⟩ := htop s N
      obtain ⟨t, ⟨g⟩⟩ := hmodel u
      exact ⟨t, ⟨g.trans e.symm⟩⟩
  have hall : Solved (PGroupAux.fam V (Z₀ ∪ XB)) := by
    refine PGroupAux.solved_adjoin_all V Z₀ XB hbase hbaseSol hXsub ?_
    rintro Y h0 hYX hclosed hsol _ ⟨s, rfl, hs⟩ hproper hsmall r' hr'
    change ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => PGroupAux.fam V Y K ∨ Nonempty (K ≃* s.Grp)) r' k
    have hquot : ∀ (N : Subgroup s.Grp) [N.Normal], N ≠ ⊥ →
        PGroupAux.fam V Y (s.Grp ⧸ N) := by
      intro N _ hN
      obtain ⟨u, ⟨e⟩⟩ := htop s N
      by_cases hu : IsPhaseA u.Grp
      · exact PGroupAux.fam_mono V h0 _ (hZ₀ _ (hAmem u _
          (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hu) ⟨e⟩))
      have hlt : Nat.card u.Grp < Nat.card s.Grp := by
        rw [← Nat.card_congr e.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      exact familyClass_iso _ _ _ (hsmall (.inr u) ⟨u, rfl, hu⟩ hlt) ⟨e.symm⟩
    have hproper' : ∀ H : Subgroup s.Grp, H ≠ ⊤ → PGroupAux.fam V Y H := hproper
    have : Nontrivial s.Grp := by
      rcases subsingleton_or_nontrivial s.Grp with h | h
      · exact absurd (NonCentralAux.phaseA_of_subsingleton s.Grp) hs
      · exact h
    by_cases hm : ∃ M : Subgroup s.Grp, IsMinimalNormal M ∧
        (∀ N : Subgroup s.Grp, IsMinimalNormal N → N = M) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y = y * x
    swap
    · exact solves_adjoin_of (fun 𝒦 hiso => solves_adjoin_monolith 𝒦 hiso)
        (PGroupAux.fam V Y) (fun K K' _ _ => familyClass_iso _ K K') hsol s.Grp
        (fun M hM huniq hab => hm ⟨M, hM, huniq, hab⟩) hquot hproper' r' hr'
    obtain ⟨M, hM, huniq, hab⟩ := hm
    have : M.Normal := hM.1
    have hMs : Group.IsSolvable M := by
      have : IsMulCommutative M := ⟨⟨fun x y => Subtype.ext (hab x x.2 y y.2)⟩⟩
      infer_instance
    obtain ⟨q, Z, hq, hZ, hZM, -, hpow⟩ := SolvableOverHSS.exists_minimal_le M hMs hM.2.1
    have hZe : Z = M := (hM.2.2 Z hZ.1 hZM).resolve_left hZ.2.1
    subst hZe
    have : Fact q.Prime := ⟨hq⟩
    let Gf : Y → Type := fun y => V y.1
    have hphase : ∀ (X : Type) [Group X], familyClass A X → phaseAClass Gf X := by
      rintro X _ ⟨i, ⟨e⟩⟩
      refine ⟨⟨.inl i, h0 ⟨i, rfl⟩⟩, hAA i, ⟨e⟩⟩
    have hslotY : ∀ y : Y, IsPhaseB (Gf y) → ∃ S : SlotData (Gf y),
        S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q := by
      rintro ⟨i | u, hy⟩ hB
      · exact absurd (hAA i) hB
      · have key : ∃ S : SlotData u.Grp,
            S.Hypothesis3 p (phaseAClass Gf) ∧ S.Covered (phaseAClass Gf) T Q := by
          obtain ⟨S, h3, hc, -⟩ := hslots u hB (phaseAClass Gf) hphase
          exact ⟨S, h3, hc⟩
        exact key
    let S : ∀ y, IsPhaseB (Gf y) → SlotData (Gf y) := fun y h => (hslotY y h).choose
    have hS : ∀ y (h : IsPhaseB (Gf y)), (S y h).Hypothesis3 p (phaseAClass Gf) ∧
        (S y h).Covered (phaseAClass Gf) T Q := fun y h => (hslotY y h).choose_spec
    obtain ⟨SK, hSK, hcovK, haux, htotal⟩ := hslots s hs (phaseAClass Gf) hphase
    have hZK : Z ≤ SK.total ⊓ SK.aux := by
      refine le_inf (htotal Z inferInstance hab) ?_
      obtain ⟨W, hW, hWa⟩ := PhaseAAux.exists_minimalNormal_le SK.aux inferInstance haux
      exact huniq W hW ▸ hWa
    have hsubY : ∀ (y : Y) (H : Subgroup (Gf y)), ∃ y', Nonempty (H ≃* Gf y') :=
      fun y H => hclosed y.1 y.2 H
    have hquotZ : ∃ y, Nonempty (s.Grp ⧸ Z ≃* Gf y) := hquot Z hM.2.1
    have hfcK : ∀ (H : Subgroup s.Grp) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
        FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
      intro H N _ _
      obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup s H
      have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
      obtain ⟨v, ⟨g⟩⟩ := htop u (N.map e.toMonoidHom)
      let f : H ⧸ N ≃* v.Grp := (QuotientGroup.congr N (N.map e.toMonoidHom) e rfl).trans g
      exact ImmunityAux.factorCommutativity_of_equiv p f.symm (hfc v.H v.N)
    by_cases hc : ∀ j, ⁅SK.monolithLift j, Z⁆ = ⊥
    · exact thm_4_10_proved Gf hsubY hsol s.Grp Z hab hquotZ hproper' S SK hZK
        (fun y h => PGroupAux.admissible_of (hS y h).1) (PGroupAux.admissible_of hSK)
        (fun y h y' h' => PGroupAux.nonQuotient_of (hS y h).1 (hS y' h').1)
        (fun y h => ⟨PGroupAux.nonQuotient_of (hS y h).1 hSK,
          PGroupAux.nonQuotient_of hSK (hS y h).1⟩)
        (PGroupAux.nonQuotient_of hSK hSK) hc T Q hT hQ (fun y h => (hS y h).2) hcovK r' hr'
    have hqp : q = p := by
      by_contra hqp
      refine hc fun j => ?_
      have h1 : ⁅SK.monolithLift j, Z⁆ ≤ pCore p s.Grp :=
        (Subgroup.commutator_mono le_rfl (htotal Z inferInstance hab)).trans (hSK.lift_total j)
      have h2 : ⁅SK.monolithLift j, Z⁆ ≤ Z := Subgroup.commutator_le_right _ _
      refine eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr ?_
      obtain ⟨a, ha⟩ := BlockAux.pCore_isPGroup p (G := s.Grp) ⟨x, h1 hx⟩
      have h3 : x ^ p ^ a = 1 := congrArg Subtype.val ha
      have h4 : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one (hpow x (h2 hx))
      have h5 : orderOf x ∣ p ^ a := orderOf_dvd_of_pow_eq_one h3
      have h6 : Nat.Coprime q (p ^ a) :=
        Nat.Coprime.pow_right a ((Nat.coprime_primes hq Fact.out).mpr hqp)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h6 h4 h5)
    subst hqp
    exact noncentral_step_proved q Gf hsubY hsol s.Grp Z hM hab hpow hquotZ hproper' T Q hT hQ S
      SK hS hSK hcovK hZK hfcK (not_forall.mp hc) r' hr'
  have hunion : PGroupAux.SubClosed V (Z₀ ∪ XB) := by
    rintro i (hi | hi) H
    · exact PGroupAux.fam_mono V Set.subset_union_left _ (hbase i hi H)
    · exact hXsub i hi H
  refine ⟨↥(Z₀ ∪ XB), inferInstance, fun a => V a.1, inferInstance, inferInstance,
    fun a H => hunion a.1 a.2 H, hall, fun i => ⟨⟨.inl i, Or.inl ⟨i, rfl⟩⟩, ⟨MulEquiv.refl _⟩⟩,
    ?_, fun H => ?_, ?_⟩
  · rintro ⟨a, ha⟩ hA
    rcases ha with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
    · exact ⟨i, ⟨MulEquiv.refl _⟩⟩
    · exact absurd hA hs
  · let u : Sec Γ (⊤ : Subgroup Γ) := ⟨H, ⊥, inferInstance, bot_le⟩
    let e : H ≃* u.Grp := QuotientGroup.quotientBot.symm
    by_cases hu : IsPhaseA u.Grp
    · obtain ⟨i, ⟨g⟩⟩ := hAsec H ⊥ hu
      exact ⟨⟨.inl i, Or.inl ⟨i, rfl⟩⟩, ⟨e.trans g⟩⟩
    · exact ⟨⟨.inr u, Or.inr ⟨u, rfl, hu⟩⟩, ⟨e⟩⟩
  · rintro ⟨a, ha⟩ hB
    rcases ha with ⟨i, rfl⟩ | ⟨s, rfl, hs⟩
    · exact absurd (hAA i) hB
    · have key : HasStructuredSlots s.Grp p (familyClass A) T Q := by
        obtain ⟨S, h3, hc, -⟩ := hslots s hs (familyClass A) fun M _ h => h
        exact ⟨S, h3, hc⟩
      exact key

/-- Every extension by a `p`-group of a group `Γ` is solved if no section of `Γ` has ten
independent perfect subgroups and all sections satisfy residual commutativity and
factor-commutativity modulo `O_p`. -/
theorem solves_pExt_of (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ]
    [Finite Γ] (h10 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ¬ Spread (H ⧸ N) 10)
    (hcom : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ResidualCommutes p (H ⧸ N))
    (hfc : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal],
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  classical
  -- one model for every isomorphism type of sections
  let sd : Setoid (Sec Γ (⊤ : Subgroup Γ)) :=
    ⟨fun s t => Nonempty (s.Grp ≃* t.Grp), ⟨fun _ => ⟨MulEquiv.refl _⟩,
      fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩⟩
  let T : Quotient sd → Type := fun t => (Quotient.out t).Grp
  let Q : ∀ t, Subgroup (T t) := fun t => (exists_supplement (T t)).choose
  have hQ : ∀ t, socle (T t) ⊔ Q t = ⊤ := fun t => (exists_supplement (T t)).choose_spec.1
  have hQs : ∀ t, Group.IsSolvable (socle (T t) ⊓ Q t : Subgroup (T t)) := fun t =>
    (exists_supplement (T t)).choose_spec.2
  have hT : ∀ t t', Nonempty (T t ≃* T t') → t = t' := fun t t' h => by
    rw [← Quotient.out_eq t, ← Quotient.out_eq t']
    exact Quotient.sound h
  have hmodel : ∀ s : Sec Γ (⊤ : Subgroup Γ), ∃ t, Nonempty (T t ≃* s.Grp) := fun s =>
    ⟨Quotient.mk sd s, Quotient.mk_out (s := sd) s⟩
  have main := fun {ι : Type} [Finite ι] (A : ι → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)] =>
    sections_solved hOut p Γ h10 hcom hfc T Q hT hQ hQs hmodel A
  -- the Phase-A sections
  let ι := {s : Sec Γ (⊤ : Subgroup Γ) // IsPhaseA s.Grp}
  let A : ι → Type := fun s => s.1.Grp
  have hAsub : ∀ (i : ι) (H : Subgroup (A i)), ∃ j, Nonempty (H ≃* A j) := by
    intro i H
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_subgroup i.1 (show Subgroup i.1.Grp from H)
    exact ⟨⟨u, phaseA_of_surjective e.toMonoidHom e.surjective
      (lem_4_9_subgroup_proved i.1.Grp i.2 _)⟩, ⟨e⟩⟩
  have hAquot : ∀ (i : ι) (N : Subgroup (A i)) [N.Normal],
      ∃ j, Nonempty (A i ⧸ N ≃* A j) := by
    intro i N _
    obtain ⟨u, ⟨e⟩⟩ := exists_sec_quotient i.1 (show Subgroup i.1.Grp from N) fun x _ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective i.1.N x
      exact ⟨y, trivial, rfl⟩
    exact ⟨⟨u, phaseA_of_surjective e.toMonoidHom e.surjective
      (lem_4_9_quotient_proved i.1.Grp i.2 _)⟩, ⟨e⟩⟩
  have hAsec : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      ∃ i, Nonempty (H ⧸ N ≃* A i) := fun H N _ h =>
    ⟨⟨⟨H, N, inferInstance, fun _ _ => trivial⟩, h⟩, ⟨MulEquiv.refl _⟩⟩
  have hAsol : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass A) r' k₀ := by
    intro r' hr'
    refine SectionsAAux.solves_sections_phaseA (fun 𝒦 hiso => solves_adjoin_monolith 𝒦 hiso)
      A hAsub hAquot (fun i => i.2) (fun K _ _ hK Z hZ => ?_) r' hr'
    obtain ⟨i, ⟨e⟩⟩ := hK
    have hKfc : FactorCommutativity K (pCore p K) :=
      ImmunityAux.factorCommutativity_of_equiv p e.symm (hfc i.1.H i.1.N)
    have : (pCore p K).Normal := BlockAux.pCore_normal' p
    have hle := SectionsAAux.nilpotent_le_centralizer (pCore p K) Z
      (BlockAux.pCore_isPGroup p).isNilpotent hZ
    exact fun E hE E' hE' hne => (hKfc E hE E' hE' hne).trans hle
  have hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup Γ, Nonempty (K ≃* H)) r' k₀ := by
    intro r' hr'
    obtain ⟨κ, _, G', _, _, -, hsol, -, -, hsub, -⟩ := main A hAsub (fun i => i.2) hAsol hAsec
    obtain ⟨k, hk⟩ := hsol r' hr'
    refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
    obtain ⟨H, ⟨e⟩⟩ := hK
    obtain ⟨j, ⟨g⟩⟩ := hsub H
    exact ⟨j, ⟨e.trans g⟩⟩
  exact thm_4_11_of @thm_4_10_proved noncentral_step_proved p Γ hsolve T Q hT hQ
    (fun A' _ _ h1 h2 h3 h4 => main A' h1 h2 h3 h4) (fun H N _ _ => hfc H N) G P hP hquot r hr

/-- A group which maps onto `K` with solvable kernel and acts faithfully by semilinear
permutations of dimension at most `19` gives `K` residual commutativity. -/
theorem residual_of_semilinear (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) {H K : Type} [Group H] [Finite H]
    [Group K] [Finite K] (φ : H →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ h, φ h ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (L : Subgroup H), ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
      5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L))
    (ψ : H →* K) (hψ : Function.Surjective ψ) (hψk : Group.IsSolvable ψ.ker) :
    ResidualCommutes p K := fun A N _ _ hA hmin hna hC hB hsol =>
  residual_section hOut p d (Or.inl hd) φ hφ hsl hfc ψ hψ hψk A N hA hmin hna hC hB hsol

/-- Factor-commutativity modulo `O_p` in every subquotient of a group of semisimilarities of a
non-degenerate alternating form in dimension `16`. -/
theorem fc_symplectic16 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p]
    (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (Γ : Subgroup (symplecticSemisimilarityGroup B)) (H : Subgroup Γ) (N : Subgroup H)
    [N.Normal] : FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
  have : Finite (symplecticSemisimilarityGroup B) := Subtype.finite
  let φ : Γ →* Equiv.Perm (Fin 16 → F) :=
    (symplecticSemisimilarityGroup B).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (symplecticSemisimilarityGroup B).subtype_injective.comp Γ.subtype_injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin 16 → F) := fun g =>
    symplecticSemisimilarity_le_semilinear B g.1.2
  by_cases hp : p = 2
  · exact fc_semilinear p 16 (Or.inr ⟨hp, by omega⟩) (φ.comp H.subtype)
      (hφ.comp H.subtype_injective) (fun h => hsl _) N
  let H' : Subgroup (symplecticSemisimilarityGroup B) := H.map Γ.subtype
  let e : H ≃* H' := H.equivMapOfInjective Γ.subtype Γ.subtype_injective
  have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have h := (thm_5_2_3_symplectic_of OrthoAux.coreAll
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2_proved p d hd L hirr hL hO hJ)
    p hp F B hB halt H' (N.map e.toMonoidHom)).1
  exact ImmunityAux.factorCommutativity_of_equiv p
    (QuotientGroup.congr N (N.map e.toMonoidHom) e rfl).symm h

/-- Factor-commutativity modulo `O_p` in every subquotient of a group of semisimilarities of a
quadratic form of minus type in dimension `16`. -/
theorem fc_orthogonal16 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Finite F] [CharP F p]
    (Q : QuadraticForm F (Fin 16 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (Γ : Subgroup (semisimilarityGroup Q)) (H : Subgroup Γ) (N : Subgroup H)
    [N.Normal] : FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  let φ : Γ →* Equiv.Perm (Fin 16 → F) := (semisimilarityGroup Q).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp Γ.subtype_injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin 16 → F) := fun g =>
    semisimilarity_le_semilinear Q g.1.2
  by_cases hp : p = 2
  · exact fc_semilinear p 16 (Or.inr ⟨hp, by omega⟩) (φ.comp H.subtype)
      (hφ.comp H.subtype_injective) (fun h => hsl _) N
  let H' : Subgroup (semisimilarityGroup Q) := H.map Γ.subtype
  let e : H ≃* H' := H.equivMapOfInjective Γ.subtype Γ.subtype_injective
  have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have h := (thm_5_2_3_orthogonal_of OrthoAux.coreAll
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2_proved p d hd L hirr hL hO hJ)
    p hp F Q hQ hminus H' (N.map e.toMonoidHom)).1
  exact ImmunityAux.factorCommutativity_of_equiv p
    (QuotientGroup.congr N (N.map e.toMonoidHom) e rfl).symm h

/-- Every extension by a `p`-group of a semilinear group of dimension at most `19`, all of whose
subquotients satisfy factor-commutativity, is solved. -/
theorem solves_pExt (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (Γ : Type) [Group Γ] [Finite Γ]
    (φ : Γ →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ g, φ g ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal],
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  refine solves_pExt_of hOut p Γ (fun H N _ h => ?_) (fun H N _ => ?_) hfc G P hP hquot r hr
  · have := semilinear p d (Or.inl hd) (φ.comp H.subtype) (hφ.comp H.subtype_injective)
      (fun g => hsl _) (of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) h)
    omega
  · obtain ⟨M, hMs, hMk⟩ := exists_cover (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    let U : Subgroup Γ := M.map H.subtype
    let eM : M ≃* U := M.equivMapOfInjective H.subtype H.subtype_injective
    let ψ : U →* H ⧸ N := ((QuotientGroup.mk' N).comp M.subtype).comp eM.symm.toMonoidHom
    have hψ : Function.Surjective ψ := hMs.comp eM.symm.surjective
    have hψk : Group.IsSolvable ψ.ker := by
      let g : ψ.ker →* ((QuotientGroup.mk' N).comp M.subtype).ker :=
        (eM.symm.toMonoidHom.comp ψ.ker.subtype).codRestrict _ fun x => x.2
      exact Group.isSolvable_of_isSolvable_injective (f := g) fun x y e =>
        Subtype.ext (eM.symm.injective (congrArg Subtype.val e))
    have hfcU : ∀ L : Subgroup U, FactorCommutativity L (pCore p L) := by
      intro L
      let L' : Subgroup Γ := L.map U.subtype
      let eL : L ≃* L' := L.equivMapOfInjective U.subtype U.subtype_injective
      let e : L' ⧸ (⊥ : Subgroup L') ≃* L := QuotientGroup.quotientBot.trans eL.symm
      exact ImmunityAux.factorCommutativity_of_equiv p e (hfc L' ⊥)
    exact residual_of_semilinear hOut p d hd (φ.comp U.subtype) (hφ.comp U.subtype_injective)
      (fun g => hsl _) (fun L _ _ => hfcU L) ψ hψ hψk

end OneSlotAux

open OneSlotAux in
/-- Theorem 8.2(2) for semilinear groups, with the wider range in characteristic `2`. -/
theorem thm_8_2_2_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 19))
    (F : Type) [Field F] [Finite F] [CharP F p] (Γ : Subgroup (semilinearGroup F (Fin d → F)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  let φ : Γ →* Equiv.Perm (Fin d → F) :=
    (semilinearGroup F (Fin d → F)).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (semilinearGroup F (Fin d → F)).subtype_injective.comp Γ.subtype_injective
  refine solves_pExt hOut p d (by omega) Γ φ hφ (fun g => g.1.2) (fun H N _ => ?_) G P hP
    hquot r hr
  exact fc_semilinear p d (by omega) (φ.comp H.subtype) (hφ.comp H.subtype_injective)
    (fun h => h.1.1.2) N

open OneSlotAux in
/-- Theorem 8.2(2) for `ΓSp(16, q)`, every `q`. -/
theorem thm_8_2_2_symplectic_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : B.Nondegenerate) (halt : B.IsAlt) (Γ : Subgroup (symplecticSemisimilarityGroup B))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  have : Finite (symplecticSemisimilarityGroup B) := Subtype.finite
  let φ : Γ →* Equiv.Perm (Fin 16 → F) :=
    (symplecticSemisimilarityGroup B).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (symplecticSemisimilarityGroup B).subtype_injective.comp Γ.subtype_injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin 16 → F) := fun g =>
    symplecticSemisimilarity_le_semilinear B g.1.2
  exact solves_pExt hOut p 16 (by omega) Γ φ hφ hsl
    (fun H N _ => fc_symplectic16 p B hB halt Γ H N) G P hP hquot r hr

open OneSlotAux in
/-- Theorem 8.2(2) for `ΓO⁻(16, q)`, every `q`. -/
theorem thm_8_2_2_orthogonal_proved (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (Γ : Subgroup (semisimilarityGroup Q))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  let φ : Γ →* Equiv.Perm (Fin 16 → F) := (semisimilarityGroup Q).subtype.comp Γ.subtype
  have hφ : Function.Injective φ :=
    (semisimilarityGroup Q).subtype_injective.comp Γ.subtype_injective
  have hsl : ∀ g, φ g ∈ semilinearGroup F (Fin 16 → F) := fun g =>
    semisimilarity_le_semilinear Q g.1.2
  exact solves_pExt hOut p 16 (by omega) Γ φ hφ hsl
    (fun H N _ => fc_orthogonal16 p Q hQ hminus Γ H N) G P hP hquot r hr

end CosetCSP
