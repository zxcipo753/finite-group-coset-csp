/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.ClassicalExtensions

/-!
# The slots of a Phase-B group without twenty-five independent perfect subgroups

Let `A` be the Phase-A residual of a finite Phase-B group `K` which has no twenty-five independent
perfect subgroups. Every maximal normal subgroup of `K` below `A` gives one slot: the kernel is the
centralizer of the chief factor, and the monolith lift is the perfect part of the intersection of
the other maximal subgroups. The intersection of all of them is solvable, and the lifts generate
`A`.

* `exists_maximal_not_ge`: a non-solvable normal subgroup below `A` escapes one of them.
* `slots_of`: the slot data, with no condition at a prime; the commutator conditions at a prime `q`
  follow from the commutation of each lift with its slot kernel modulo `O_q`.
-/

open scoped commutatorElement

namespace CosetCSP

namespace NilSectionAux

open SpreadAux ChiefAux FactorAux RadicalAux ClassInductionAux OneSlotAux

/-- `A` is a perfect normal subgroup, its image modulo `N` is a non-abelian minimal normal subgroup
with trivial centralizer, the quotient by `N` is Phase B, and `A ⊓ N` is solvable. -/
structure TopChief {K : Type} [Group K] (A N : Subgroup K) [A.Normal] [N.Normal] : Prop where
  perfect : ⁅A, A⁆ = A
  minimal : IsMinimalNormal (A.map (QuotientGroup.mk' N))
  nonabelian : ¬ ∀ a ∈ A.map (QuotientGroup.mk' N), ∀ b ∈ A.map (QuotientGroup.mk' N),
    a * b = b * a
  centralizer : Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) = ⊥
  phaseB : ¬ IsPhaseA (K ⧸ N)
  solvable : Group.IsSolvable (A ⊓ N : Subgroup K)

/-- A non-solvable normal subgroup below the Phase-A residual `A` escapes some maximal normal
subgroup below `A`. -/
theorem exists_maximal_not_ge (hOut : SchreierConjecture) {K : Type} [Group K] [Finite K]
    (h25 : ¬ Spread K 25) (A : Subgroup K) [A.Normal] (hA : ⁅A, A⁆ = A)
    (hres : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → A ≤ N)
    (E : Subgroup K) [E.Normal] (hEA : E ≤ A) (hE : ¬ Group.IsSolvable E) :
    ∃ (D : Subgroup K) (_ : D.Normal), D ≤ A ∧ D ≠ A ∧
      (∀ M : Subgroup K, M.Normal → D ≤ M → M ≤ A → M = D ∨ M = A) ∧ ¬ E ≤ D := by
  obtain ⟨E1, hE1⟩ : ∃ E1 : Subgroup K, E1 = (derivedLimit E).map E.subtype := ⟨_, rfl⟩
  have hE1n : E1.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hE1] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    let c : E ≃* E := MulAut.conjNormal g
    exact ⟨c y, PGroupAux.derivedLimit_map_le c.toMonoidHom ⟨y, hy, rfl⟩,
      MulAut.conjNormal_apply g y⟩
  have hE1p : ⁅E1, E1⁆ = E1 := by
    rw [hE1]
    exact LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
  have hE1E : E1 ≤ E := hE1 ▸ Subgroup.map_subtype_le _
  have hE1ne : E1 ≠ ⊥ := by
    intro h
    rw [hE1, Subgroup.map_eq_bot_iff_of_injective _ E.subtype_injective] at h
    obtain ⟨n, hn⟩ := exists_derivedLimit_eq E
    exact hE ⟨⟨n, hn.symm.trans h⟩⟩
  obtain ⟨Y, hYn, hYX, hYne, hYmax⟩ := exists_below E1 hE1ne
  obtain ⟨B, hBn, -, hmin, hna, hcen, -, -⟩ := chief hOut E1 Y hYX hYne hYmax hE1p
    (fun N _ h => (hE1E.trans hEA).trans (hres N h))
  obtain ⟨-, hr, hs⟩ := minimal_data _ hmin hna
  obtain ⟨hsimp, hgen, hcomm⟩ := factors_data hr hs
  set T1 : Subgroup (K ⧸ B) := E1.map (QuotientGroup.mk' B) with hT1
  have : T1.Normal := hmin.1
  let α : K →* MulAut T1 := (MulAut.conjNormal (H := T1)).comp (QuotientGroup.mk' B)
  obtain ⟨π, hπ⟩ := ResidualAux.factor_action α
  have hs24 : Nat.card (Factors T1) ≤ 24 := by
    by_contra h
    have h1 : Spread T1 25 := of_factors (by omega)
    exact h25 (map E1.subtype E1.subtype_injective
      (of_surjective ((QuotientGroup.mk' B).subgroupMap E1)
        ((QuotientGroup.mk' B).subgroupMap_surjective E1) h1))
  -- the residual fixes every factor
  have hAπ : A ≤ π.ker := by
    refine hres π.ker ?_
    have h1 : IsPhaseA π.range :=
      ResidualAux.phaseA_subgroup (SectionsAAux.phaseA_perm hOut _ hs24) _
    exact phaseA_of_surjective (QuotientGroup.quotientKerEquivRange π).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivRange π).symm.surjective h1
  have hkeep : ∀ (a : A) (i : Factors T1), (lift i).map (α a.1).toMonoidHom = lift i := by
    intro a i
    rw [hπ, MonoidHom.mem_ker.mp (hAπ a.2)]
    rfl
  let res : ∀ i : Factors T1, A →* MulAut (lift i) := fun i =>
    { toFun := fun a => ((α a.1).subgroupMap (lift i)).trans
        (MulEquiv.subgroupCongr (hkeep a i))
      map_one' := MulEquiv.ext fun x => Subtype.ext (by
        change α ((1 : A) : K) x.1 = x.1
        rw [OneMemClass.coe_one, map_one]
        rfl)
      map_mul' := fun a b => MulEquiv.ext fun x => Subtype.ext (by
        change α ((a * b : A) : K) x.1 = α a.1 (α b.1 x.1)
        rw [MulMemClass.coe_mul, map_mul]
        rfl) }
  have hfin : ∀ i : Factors T1, Finite (MulAut (lift i)) := fun i =>
    Finite.of_injective (fun f => (f : lift i → lift i)) DFunLike.coe_injective
  have hOutn : ∀ i : Factors T1, (MulAut.conj : lift i →* MulAut (lift i)).range.Normal :=
    fun i => inferInstance
  let θ : A →* ∀ i : Factors T1,
      MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range :=
    Pi.monoidHom fun i => (QuotientGroup.mk' _).comp (res i)
  have hsolOut : ∀ i : Factors T1, Group.IsSolvable
      (MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range) := fun i => by
    have := (hsimp i).1
    exact hOut (lift i)
  have hθsol : Group.IsSolvable θ.range :=
    PhaseAAux.solvable_of_separating (fun i : Factors T1 =>
      MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range)
      (fun i => (Pi.evalMonoidHom (fun i : Factors T1 =>
        MulAut (lift i) ⧸ (MulAut.conj : lift i →* MulAut (lift i)).range) i).comp
          θ.range.subtype) fun y hy => Subtype.ext (funext hy)
  have hθ : ∀ a : A, θ a = 1 := by
    intro a
    have h1 := PermBoundAux.perfect_range (PermBoundAux.perfect_type hA) θ
    exact congrArg Subtype.val
      (PermBoundAux.trivial_of_perfect_solvable h1 (⟨θ a, a, rfl⟩ : θ.range))
  -- so it acts by inner automorphisms and lies over the minimal normal subgroup
  have hAE : A ≤ E1 ⊔ B := by
    intro a ha
    have hinner : ∀ i : Factors T1, ∃ e ∈ lift i, ∀ x ∈ lift i,
        (α a).toMonoidHom x = e * x * e⁻¹ := by
      intro i
      have h1 := congrFun (hθ ⟨a, ha⟩) i
      obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff (res i ⟨a, ha⟩)).mp h1
      refine ⟨e.1, e.2, fun x hx => ?_⟩
      exact (congrArg Subtype.val (DFunLike.congr_fun he ⟨x, hx⟩)).symm
    obtain ⟨t, ht⟩ := conj_of_parts (fun i : Factors T1 => lift i) hcomm hgen _ hinner
    obtain ⟨d, hd, hdt⟩ := t.2
    have h2 : QuotientGroup.mk' B (d⁻¹ * a) = 1 := by
      have h3 : QuotientGroup.mk' B (d⁻¹ * a) ∈ Subgroup.centralizer (T1 : Set (K ⧸ B)) := by
        refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
        have h4 := congrArg Subtype.val (ht ⟨x, hx⟩)
        change QuotientGroup.mk' B a * x * (QuotientGroup.mk' B a)⁻¹ =
          (t : K ⧸ B) * x * (t : K ⧸ B)⁻¹ at h4
        rw [← hdt] at h4
        rw [map_mul, map_inv]
        have h5 : (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a * x *
            (QuotientGroup.mk' B a)⁻¹ * QuotientGroup.mk' B d = x := by
          have e5 : (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a * x *
              (QuotientGroup.mk' B a)⁻¹ * QuotientGroup.mk' B d =
              (QuotientGroup.mk' B d)⁻¹ * (QuotientGroup.mk' B a * x *
              (QuotientGroup.mk' B a)⁻¹) * QuotientGroup.mk' B d := by group
          rw [e5, h4]
          group
        calc x * ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a)
            = ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a * x *
                (QuotientGroup.mk' B a)⁻¹ * QuotientGroup.mk' B d) *
                ((QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a) := by rw [h5]
          _ = (QuotientGroup.mk' B d)⁻¹ * QuotientGroup.mk' B a * x := by group
      rwa [hcen, Subgroup.mem_bot] at h3
    have h3 := Subgroup.mul_mem_sup hd ((QuotientGroup.eq_one_iff (d⁻¹ * a)).mp h2)
    rwa [mul_inv_cancel_left] at h3
  have hbot : ∀ X : Subgroup K, X ≤ B → X.map (QuotientGroup.mk' B) = ⊥ := fun X h =>
    (Subgroup.map_eq_bot_iff X).mpr (h.trans (QuotientGroup.ker_mk' B).ge)
  have hAT : A.map (QuotientGroup.mk' B) = T1 := by
    refine le_antisymm ((Subgroup.map_mono hAE).trans ?_) (Subgroup.map_mono (hE1E.trans hEA))
    rw [Subgroup.map_sup, hbot B le_rfl, sup_bot_eq]
  refine ⟨A ⊓ B, inferInstance, inf_le_left, fun h => ?_, fun M hM h1 h2 => ?_, fun h => ?_⟩
  · exact hmin.2.1 (hAT.symm.trans (hbot A (h.ge.trans inf_le_right)))
  · have : (M.map (QuotientGroup.mk' B)).Normal :=
      Subgroup.Normal.map hM _ (QuotientGroup.mk'_surjective B)
    rcases hmin.2.2 _ this ((Subgroup.map_mono h2).trans hAT.le) with h | h
    · left
      refine le_antisymm (le_inf h2 ?_) h1
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
      exact h
    · right
      refine le_antisymm h2 fun a ha => ?_
      obtain ⟨m, hm, e⟩ := h.ge (hAT.le (Subgroup.mem_map_of_mem _ ha))
      have h4 : m⁻¹ * a ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem (h2 hm)) ha, QuotientGroup.eq.mp e⟩
      have h5 := M.mul_mem hm (h1 h4)
      rwa [mul_inv_cancel_left] at h5
  · exact hmin.2.1 (hbot E1 ((hE1E.trans h).trans inf_le_right))

/-- The slot data of a Phase-B group with no twenty-five independent perfect subgroups: one slot for
each maximal normal subgroup below the Phase-A residual. The conditions at a prime `q` follow when
the perfect monolith lifts commute with their slot kernels modulo `O_q`. -/
theorem slots_of (hOut : SchreierConjecture) {K : Type} [Group K] [Finite K]
    (h25 : ¬ Spread K 25) (hK : IsPhaseB K) (FA : GroupClass)
    (hFA1 : ∀ (N : Subgroup K) [N.Normal], IsPhaseA (K ⧸ N) → FA (K ⧸ N))
    (hFA2 : ∀ U : Subgroup K, IsPhaseA U → FA U) {τ : Type} (T : τ → Type)
    [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hmodel : ∀ (N : Subgroup K) [N.Normal], ∃ t, Nonempty (T t ≃* K ⧸ N))
    (hQ : ∀ t, Group.IsSolvable (socle (T t) ⊓ Q t : Subgroup (T t))) :
    ∃ S : SlotData K, S.Admissible FA ∧ NonCentralAux.BaseOK S ∧ S.Covered FA T Q ∧
      S.aux ≠ ⊥ ∧
      (∀ Z : Subgroup K, Z.Normal → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) → Z ≤ S.total) ∧
      ∀ q : ℕ, (∀ (A N : Subgroup K) [A.Normal] [N.Normal], TopChief A N → ⁅A, N⁆ ≤ pCore q K) →
        S.Hypothesis3 q FA := by
  classical
  obtain ⟨A, hAn, hAq, hres⟩ := exists_residual K
  have hAp := residual_perfect A hAq hres
  have hAne : A ≠ ⊥ := fun h => hK (phaseA_of_surjective
    ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).toMonoidHom
    ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).surjective hAq)
  -- the maximal normal subgroups below `A`
  let Max : Subgroup K → Prop := fun D => D.Normal ∧ D ≤ A ∧ D ≠ A ∧
    ∀ M : Subgroup K, M.Normal → D ≤ M → M ≤ A → M = D ∨ M = A
  obtain ⟨n, hnd⟩ : ∃ n, n = Nat.card {D // Max D} := ⟨_, rfl⟩
  let e : Fin n ≃ {D // Max D} := (Finite.equivFinOfCardEq hnd.symm).symm
  let D : Fin n → Subgroup K := fun j => (e j).1
  have hD : ∀ j, Max (D j) := fun j => (e j).2
  have hDn : ∀ j, (D j).Normal := fun j => (hD j).1
  have hDinj : Function.Injective D := fun a b h => e.injective (Subtype.ext h)
  have hsur : ∀ Y, Max Y → ∃ j, D j = Y := fun Y hY =>
    ⟨e.symm ⟨Y, hY⟩, congrArg Subtype.val (e.apply_symm_apply ⟨Y, hY⟩)⟩
  have hmax : ∀ Y : Subgroup K, Y.Normal → Y ≤ A → Y ≠ A → ∃ j, Y ≤ D j := by
    intro Y hY hYA hYne
    obtain ⟨M, ⟨hMn, hYM, hMA, hMne⟩, hbig⟩ := Set.exists_max_image
      {M : Subgroup K | M.Normal ∧ Y ≤ M ∧ M ≤ A ∧ M ≠ A} (fun M => Nat.card M) (Set.toFinite _)
      ⟨Y, hY, le_rfl, hYA, hYne⟩
    have hM : Max M := by
      refine ⟨hMn, hMA, hMne, fun W hW h1 h2 => ?_⟩
      by_cases h : W = A
      · exact Or.inr h
      exact Or.inl (Subgroup.eq_of_le_of_card_ge h1
        (hbig W ⟨hW, hYM.trans h1, h2, h⟩)).symm
    obtain ⟨j, hj⟩ := hsur M hM
    exact ⟨j, hj ▸ hYM⟩
  have hn : 0 < n := by
    obtain ⟨j, -⟩ := hmax ⊥ inferInstance bot_le hAne.symm
    exact j.pos
  have hE : Group.IsSolvable (⨅ j, D j : Subgroup K) := by
    by_contra h
    have : (⨅ j, D j).Normal := Subgroup.normal_iInf_normal hDn
    have hle : ⨅ j, D j ≤ A := (iInf_le D ⟨0, hn⟩).trans (hD _).2.1
    obtain ⟨D', hD'n, h1, h2, h3, h4⟩ := exists_maximal_not_ge hOut h25 A hAp hres _ hle h
    obtain ⟨j, hj⟩ := hsur D' ⟨hD'n, h1, h2, h3⟩
    exact h4 (hj ▸ iInf_le D j)
  -- one chief factor for each
  have hch : ∀ j, ∃ (N : Subgroup K) (_ : N.Normal), A ⊓ N = D j ∧
      IsMinimalNormal (A.map (QuotientGroup.mk' N)) ∧
      (¬ ∀ a ∈ A.map (QuotientGroup.mk' N), ∀ b ∈ A.map (QuotientGroup.mk' N),
        a * b = b * a) ∧
      Subgroup.centralizer (A.map (QuotientGroup.mk' N) : Set (K ⧸ N)) = ⊥ ∧
      ¬ IsPhaseA (K ⧸ N) := by
    intro j
    have := hDn j
    obtain ⟨N, hNn, h1, h2, h3, h4, h5, -⟩ :=
      chief hOut A (D j) (hD j).2.1 (hD j).2.2.1 (hD j).2.2.2 hAp hres
    exact ⟨N, hNn, h1, h2, h3, h4, h5⟩
  choose N hNn hint hmin hna hcen hB using hch
  have : ∀ j, (N j).Normal := hNn
  have hDN : ∀ j, D j ≤ N j := fun j => (hint j).ge.trans inf_le_right
  have huniq : ∀ j, ∀ W : Subgroup (K ⧸ N j), IsMinimalNormal W →
      W = A.map (QuotientGroup.mk' (N j)) := by
    intro j W hW
    have : W.Normal := hW.1
    have : (A.map (QuotientGroup.mk' (N j))).Normal := (hmin j).1
    rcases hW.2.2 (W ⊓ A.map (QuotientGroup.mk' (N j))) inferInstance inf_le_left with h | h
    · refine absurd ((Subgroup.eq_bot_iff_forall W).mpr fun w hw => ?_) hW.2.1
      have h1 : w ∈ Subgroup.centralizer
          (A.map (QuotientGroup.mk' (N j)) : Set (K ⧸ N j)) := by
        refine Subgroup.mem_centralizer_iff.mpr fun m hm => ?_
        have h2 : ⁅m, w⁆ ∈ A.map (QuotientGroup.mk' (N j)) ⊓ W :=
          Subgroup.commutator_le_inf _ W (Subgroup.commutator_mem_commutator hm hw)
        rw [inf_comm, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
        exact h2
      rwa [hcen j, Subgroup.mem_bot] at h1
    · have h1 : W ≤ A.map (QuotientGroup.mk' (N j)) := h ▸ inf_le_right
      exact ((hmin j).2.2 W hW.1 h1).resolve_left hW.2.1
  have hsoc : ∀ j, socle (K ⧸ N j) = A.map (QuotientGroup.mk' (N j)) := fun j =>
    le_antisymm (iSup_le fun W => (huniq j W.1 W.2).le)
      (le_iSup (fun W : {W : Subgroup (K ⧸ N j) // IsMinimalNormal W} => W.1) ⟨_, hmin j⟩)
  -- the intersection of the other maximal subgroups is not in `D j`
  have himg : ∀ j (X : Subgroup K), X.Normal → X ≤ A → ¬ X ≤ D j →
      have := hDn j
      A.map (QuotientGroup.mk' (D j)) = X.map (QuotientGroup.mk' (D j)) := by
    intro j X hX hXA hX'
    have := hDn j
    have h1 : X ⊔ D j = A := ((hD j).2.2.2 (X ⊔ D j) inferInstance le_sup_right
      (sup_le hXA (hD j).2.1)).resolve_left fun h => hX' (le_sup_left.trans h.le)
    have h2 : (D j).map (QuotientGroup.mk' (D j)) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' (D j)).ge
    calc A.map (QuotientGroup.mk' (D j))
        = (X ⊔ D j).map (QuotientGroup.mk' (D j)) := by rw [h1]
      _ = X.map (QuotientGroup.mk' (D j)) := by rw [Subgroup.map_sup, h2, sup_bot_eq]
  have hnot : ∀ j, have := hDn j; A.map (QuotientGroup.mk' (D j)) ≠ ⊥ := by
    intro j this h
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    exact (hD j).2.2.1 (le_antisymm (hD j).2.1 h)
  have hcrt : ∀ (j : Fin n) (s : Finset (Fin n)), j ∉ s → ¬ A ⊓ (⨅ i ∈ s, D i) ≤ D j := by
    intro j s
    induction s using Finset.induction_on with
    | empty =>
      intro _ h
      refine (hD j).2.2.1 (le_antisymm (hD j).2.1 (le_trans ?_ h))
      simp
    | insert i s hi ih =>
      intro hj h
      rw [Finset.mem_insert, not_or] at hj
      have hP := ih hj.2
      set P := A ⊓ ⨅ i ∈ s, D i with hPd
      have hPn : P.Normal := by
        have : (⨅ i ∈ s, D i).Normal :=
          Subgroup.normal_iInf_normal fun i => Subgroup.normal_iInf_normal fun _ => hDn i
        rw [hPd]
        infer_instance
      have := hDn j
      have := hDn i
      have hDi : ¬ D i ≤ D j := by
        intro hle
        rcases (hD i).2.2.2 (D j) (hDn j) hle (hD j).2.1 with h1 | h1
        · exact hj.1 (hDinj h1)
        · exact (hD j).2.2.1 h1
      have h1 := himg j P hPn inf_le_left hP
      have h2 := himg j (D i) (hDn i) (hD i).2.1 hDi
      refine hnot j (le_bot_iff.mp ?_)
      have h3 : A.map (QuotientGroup.mk' (D j)) =
          (⁅P, D i⁆).map (QuotientGroup.mk' (D j)) := by
        rw [Subgroup.map_commutator, ← h1, ← h2, ← Subgroup.map_commutator, hAp]
      rw [h3]
      refine ((Subgroup.map_eq_bot_iff _).mpr ?_).le
      refine (Subgroup.commutator_le_inf P (D i)).trans (le_trans ?_
        (QuotientGroup.ker_mk' (D j)).ge)
      rw [Finset.iInf_insert] at h
      exact le_trans (le_inf (inf_le_left.trans inf_le_left)
        (le_inf inf_le_right (inf_le_left.trans inf_le_right))) h
  -- the perfect lifts
  let G : Fin n → Subgroup K := fun j => A ⊓ ⨅ (j' : Fin n) (_ : j' ≠ j), N j'
  have hGn : ∀ j, (G j).Normal := fun j => by
    have : (⨅ (j' : Fin n) (_ : j' ≠ j), N j').Normal :=
      Subgroup.normal_iInf_normal fun i => Subgroup.normal_iInf_normal fun _ => hNn i
    exact Subgroup.normal_inf_normal _ _
  have hGD : ∀ j, ¬ G j ≤ D j := by
    intro j h
    refine hcrt j (Finset.univ.erase j) (Finset.notMem_erase _ _) (le_trans ?_ h)
    refine le_inf inf_le_left (le_iInf₂ fun j' hj' => ?_)
    exact inf_le_right.trans ((iInf₂_le j'
      (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩)).trans (hDN j'))
  let L : Fin n → Subgroup K := fun j => (derivedLimit (G j)).map (G j).subtype
  have hLn : ∀ j, (L j).Normal := fun j => by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have := hGn j
    let c : G j ≃* G j := MulAut.conjNormal g
    exact ⟨c y, PGroupAux.derivedLimit_map_le c.toMonoidHom ⟨y, hy, rfl⟩,
      MulAut.conjNormal_apply g y⟩
  have hLp : ∀ j, ⁅L j, L j⁆ = L j := fun j =>
    LiftAux.map_perfect (LiftAux.derivedLimit_perfect _) _
  have hLG : ∀ j, L j ≤ G j := fun j => Subgroup.map_subtype_le _
  have hLA : ∀ j, L j ≤ A := fun j => (hLG j).trans inf_le_left
  have hLN : ∀ j j', j' ≠ j → L j ≤ N j' := fun j j' h =>
    (hLG j).trans (inf_le_right.trans (iInf₂_le j' h))
  have hLD : ∀ j, L j ⊔ D j = A := by
    intro j
    have := hLn j
    have := hDn j
    have := hGn j
    refine ((hD j).2.2.2 (L j ⊔ D j) inferInstance le_sup_right
      (sup_le (hLA j) (hD j).2.1)).resolve_left fun h => ?_
    have h1 : L j ≤ D j := le_sup_left.trans h.le
    -- otherwise `A / D j` is a solvable quotient of `G j`
    have hGq := himg j (G j) (hGn j) inf_le_left (hGD j)
    obtain ⟨m, hm⟩ := exists_derivedLimit_eq (G j)
    have hsol : Group.IsSolvable ((G j).map (QuotientGroup.mk' (D j))) := by
      let r : G j →* (G j).map (QuotientGroup.mk' (D j)) :=
        (QuotientGroup.mk' (D j)).subgroupMap (G j)
      have hr : Function.Surjective r := (QuotientGroup.mk' (D j)).subgroupMap_surjective (G j)
      refine ⟨⟨m, ?_⟩⟩
      rw [← map_derivedSeries_eq hr, ← hm, Subgroup.map_eq_bot_iff]
      intro x hx
      exact MonoidHom.mem_ker.mpr (Subtype.ext
        ((QuotientGroup.eq_one_iff (x : K)).mpr (h1 ⟨x, hx, rfl⟩)))
    rw [← hGq] at hsol
    exact hnot j (LiftAux.eq_bot_of_perfect_solvable (LiftAux.map_perfect hAp _))
  have hLM : ∀ j, (L j).map (QuotientGroup.mk' (N j)) = A.map (QuotientGroup.mk' (N j)) := by
    intro j
    have h2 : (D j).map (QuotientGroup.mk' (N j)) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr ((hDN j).trans (QuotientGroup.ker_mk' (N j)).ge)
    calc (L j).map (QuotientGroup.mk' (N j))
        = (L j ⊔ D j).map (QuotientGroup.mk' (N j)) := by
          rw [Subgroup.map_sup, h2, sup_bot_eq]
      _ = A.map (QuotientGroup.mk' (N j)) := by rw [hLD j]
  let S : SlotData K :=
    { count := n
      kernel := N
      kernel_normal := hNn
      aux := A
      aux_normal := hAn }
  have hsolv : Group.IsSolvable (S.total ⊓ S.aux : Subgroup K) := by
    have hle : (S.total ⊓ S.aux : Subgroup K) ≤ ⨅ j, D j := le_iInf fun j =>
      le_trans (le_inf inf_le_right (inf_le_left.trans (iInf_le N j))) (hint j).le
    have := hE
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
  have hle : ∀ j, A ≤ (socle (K ⧸ N j)).comap (QuotientGroup.mk' (N j)) := by
    intro j
    rw [hsoc j]
    exact Subgroup.le_comap_map _ _
  have hlift : ∀ j : Fin S.count, S.monolithLift j = L j := by
    intro j
    have h2 : ((socle (K ⧸ N j)).comap (QuotientGroup.mk' (N j)) ⊓ A ⊓
        ⨅ (j' : Fin n) (_ : j' ≠ j), N j' : Subgroup K) = G j := by
      rw [inf_eq_right.mpr (hle j)]
    change (derivedLimit ((socle (K ⧸ N j)).comap (QuotientGroup.mk' (N j)) ⊓ A ⊓
        ⨅ (j' : Fin n) (_ : j' ≠ j), N j' : Subgroup K)).map (Subgroup.subtype _) = L j
    rw [h2]
  have htotal : S.liftTotal = A := by
    have h1 : S.liftTotal ≤ A := iSup_le fun j => (hlift j).le.trans (hLA j)
    by_contra h
    obtain ⟨j, hj⟩ := hmax S.liftTotal inferInstance h1 h
    have h2 : L j ≤ D j :=
      ((hlift j).ge.trans (le_iSup (fun j => S.monolithLift j) j)).trans hj
    exact (hD j).2.2.1 ((sup_of_le_right h2).symm.trans (hLD j))
  have hphase : ∀ j, IsPhaseA ((K ⧸ N j) ⧸ socle (K ⧸ N j)) := by
    intro j
    let g := QuotientGroup.map A (socle (K ⧸ N j)) (QuotientGroup.mk' (N j)) (hle j)
    have hg : Function.Surjective g := QuotientGroup.map_surjective_of_surjective _ _ _
      ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective (N j))) _
    exact phaseA_of_surjective g hg hAq
  have hmono : ∀ j, IsMonolithic (K ⧸ N j) := fun j => ⟨_, hmin j, huniq j⟩
  have hnab : ∀ j, ¬ ∀ a ∈ socle (K ⧸ N j), ∀ b ∈ socle (K ⧸ N j), a * b = b * a :=
    fun j h => hna j (by rwa [hsoc j] at h)
  have hinj : Function.Injective N := fun a b h => hDinj (by rw [← hint a, ← hint b, h])
  have hadm : S.Admissible FA := ⟨hn, hinj, hB, hmono, hnab, hFA1 A hAq, hsolv⟩
  have hbase : NonCentralAux.BaseOK S := ⟨hinj, hB, hmono, hnab, hAq, hphase, hsolv⟩
  have htop : ∀ j, have := hLn j; TopChief (L j) (N j) := by
    intro j this
    refine ⟨hLp j, by rw [hLM j]; exact hmin j, by rw [hLM j]; exact hna j,
      by rw [hLM j]; exact hcen j, hB j, ?_⟩
    have h1 : L j ⊓ N j ≤ ⨅ i, D i := by
      refine le_iInf fun i => le_trans (le_inf (inf_le_left.trans (hLA j)) ?_) (hint i).le
      by_cases h : i = j
      · rw [h]
        exact inf_le_right
      · exact inf_le_left.trans (hLN j i h)
    have := hE
    exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion h1)
      (Subgroup.inclusion_injective h1)
  have hH3 : ∀ q : ℕ, (∀ (A N : Subgroup K) [A.Normal] [N.Normal], TopChief A N →
      ⁅A, N⁆ ≤ pCore q K) → S.Hypothesis3 q FA := by
    intro q hq
    have hcomm : ∀ j, ⁅L j, N j⁆ ≤ pCore q K := fun j => by
      have := hLn j
      exact hq (L j) (N j) (htop j)
    exact
      { count_pos := hn
        kernel_injective := hinj
        phaseB := hB
        monolithic := hmono
        nonabelian := hnab
        nonQuotient := fun a b g hg => hB b (phaseA_of_surjective g hg (hphase a))
        phaseA_aux := hAq
        quotient_aux := hFA1 A hAq
        phaseA_slot := hphase
        phaseA_liftTotal :=
          phaseA_of_surjective (QuotientGroup.quotientMulEquivOfEq htotal.symm).toMonoidHom
            (QuotientGroup.quotientMulEquivOfEq htotal.symm).surjective hAq
        solvable_total_aux := hsolv
        lift_lift := fun a b h => by
          rw [hlift a, hlift b]
          have h1 : L a ≤ N b := hLN a b (Ne.symm h)
          refine (Subgroup.commutator_mono h1 le_rfl).trans ?_
          rw [Subgroup.commutator_comm]
          exact hcomm b
        lift_total := fun j => by
          rw [hlift j]
          have h1 : S.total ≤ N j := iInf_le S.kernel j
          exact (Subgroup.commutator_mono le_rfl h1).trans (hcomm j) }
  refine ⟨S, hadm, hbase, ?_, hAne, fun Z hZ hab => ?_, hH3⟩
  · choose t iso0 using fun j => hmodel (N j)
    refine ⟨t, iso0, fun iso => ?_⟩
    obtain ⟨R, hR⟩ : ∃ R : Subgroup K, R = ⨅ j : Fin n,
        ((Q (t j)).map (iso j).toMonoidHom).comap (QuotientGroup.mk' (N j)) := ⟨_, rfl⟩
    change FA (⨅ j : Fin n,
      ((Q (t j)).map (iso j).toMonoidHom).comap (QuotientGroup.mk' (N j)) : Subgroup K)
    rw [← hR]
    refine hFA2 R ?_
    have hsolvR : Group.IsSolvable (A.subgroupOf R) := by
      let V : ∀ j : Fin n, Subgroup (K ⧸ N j) := fun j =>
        (socle (T (t j)) ⊓ Q (t j)).map (iso j).toMonoidHom
      have hVs : ∀ j, Group.IsSolvable (V j) := fun j => by
        have := hQ (t j)
        exact Group.isSolvable_of_surjective
          (f := (iso j).toMonoidHom.subgroupMap (socle (T (t j)) ⊓ Q (t j)))
          ((iso j).toMonoidHom.subgroupMap_surjective _)
      have hin : ∀ (j : Fin n) (x : A.subgroupOf R),
          QuotientGroup.mk' (N j) ((x : R) : K) ∈ V j := by
        intro j x
        have hx : ((x : R) : K) ∈ ⨅ j : Fin n,
            ((Q (t j)).map (iso j).toMonoidHom).comap (QuotientGroup.mk' (N j)) :=
          hR.le x.1.2
        obtain ⟨y, hy, ey⟩ := Subgroup.mem_iInf.mp hx j
        refine ⟨y, ⟨?_, hy⟩, ey⟩
        have h1 : QuotientGroup.mk' (N j) ((x : R) : K) ∈ socle (K ⧸ N j) := by
          rw [hsoc j]
          exact ⟨_, x.2, rfl⟩
        rw [← PGroupAux.socle_map_equiv (iso j)] at h1
        obtain ⟨z, hz, ez⟩ := h1
        have : z = y := (iso j).injective (ez.trans ey.symm)
        exact this ▸ hz
      let m : A.subgroupOf R →* ∀ j : Fin n, V j :=
        Pi.monoidHom fun j => ((QuotientGroup.mk' (N j)).comp
          (R.subtype.comp (A.subgroupOf R).subtype)).codRestrict (V j) (hin j)
      have hker : Group.IsSolvable m.ker := by
        have hk : ∀ x : m.ker, (((x : A.subgroupOf R) : R) : K) ∈ ⨅ i, D i := by
          intro x
          refine Subgroup.mem_iInf.mpr fun i => (hint i).le ⟨x.1.2, ?_⟩
          have h1 := congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp x.2) i)
          exact (QuotientGroup.eq_one_iff _).mp h1
        have := hE
        exact Group.isSolvable_of_isSolvable_injective
          (f := (R.subtype.comp ((A.subgroupOf R).subtype.comp m.ker.subtype)).codRestrict _ hk)
          fun a b e => Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val e :)))
      have hrange : Group.IsSolvable m.range := by
        have := hVs
        exact PhaseAAux.solvable_of_separating (fun j : Fin n => V j)
          (fun j => (Pi.evalMonoidHom (fun j : Fin n => V j) j).comp m.range.subtype)
          fun y hy => Subtype.ext (funext hy)
      have h1 := PGroupAux.isSolvable_comap m.rangeRestrict
        (by rwa [MonoidHom.ker_rangeRestrict]) ⊤ inferInstance
      rw [Subgroup.comap_top] at h1
      let tq : (⊤ : Subgroup (A.subgroupOf R)) ≃* A.subgroupOf R := Subgroup.topEquiv
      exact Group.isSolvable_of_surjective (f := tq.toMonoidHom) tq.surjective
    refine lem_4_9_extension_proved R (A.subgroupOf R) hsolvR ?_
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
  · refine le_iInf fun j z hz => (QuotientGroup.eq_one_iff z).mp ?_
    change QuotientGroup.mk' (N j) z = 1
    have := hZ
    set Zm : Subgroup (K ⧸ N j) := Z.map (QuotientGroup.mk' (N j)) with hZm
    have hZn : Zm.Normal := Subgroup.Normal.map hZ _ (QuotientGroup.mk'_surjective (N j))
    have hbot : Zm = ⊥ := by
      by_contra h
      obtain ⟨W, hW, hWZ⟩ := PhaseAAux.exists_minimalNormal_le Zm hZn h
      have hMZ : A.map (QuotientGroup.mk' (N j)) ≤ Zm := huniq j W hW ▸ hWZ
      refine hna j fun a ha b hb => ?_
      obtain ⟨x, hx, rfl⟩ := hMZ ha
      obtain ⟨y, hy, rfl⟩ := hMZ hb
      rw [← map_mul, ← map_mul, hab x hx y hy]
    exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem _ hz)

end NilSectionAux

end CosetCSP
