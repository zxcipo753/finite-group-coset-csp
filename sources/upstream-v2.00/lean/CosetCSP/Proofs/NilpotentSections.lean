/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.PhaseBSlots

/-!
# Groups whose factors commute modulo nilpotent normal subgroups

A finite group is solved if in all its sections the lifts of distinct factors commute modulo a
nilpotent normal subgroup, and its Phase-B sections have no twenty-five independent perfect
subgroups and commute, at the chief factors on top of the Phase-A residual, with the slot kernels
modulo a nilpotent normal subgroup. No prime is fixed: at a section with an abelian monolith of
exponent `q`, every nilpotent normal subgroup is a `q`-group.

* `solves_family_of_nilpotent_residual`: the theorem, for a finite family of groups;
  `solves_of_nilpotent_residual`: for one group.
-/

open scoped commutatorElement

namespace CosetCSP

namespace NilSectionAux

open SpreadAux ChiefAux FactorAux RadicalAux ClassInductionAux OneSlotAux

/-- Independent perfect subgroups survive a map with solvable kernel. -/
theorem spread_of_solvableKernel {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (hker : Group.IsSolvable f.ker) {m : ℕ} (h : Spread X m) : Spread Y m := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (J i).map f, fun i => ?_, fun i e => h2 i ?_, fun i j => ?_,
    fun i j hij => ?_⟩
  · rw [← Subgroup.map_commutator, h1]
  · have hle : J i ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp e
    have : Group.IsSolvable (J i) := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    exact LiftAux.eq_bot_of_perfect_solvable (h1 i)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨b * a * b⁻¹, h3 i j b hb a ha, by simp⟩
  · rw [← Subgroup.map_commutator]
    have := h4 i j hij
    exact Group.isSolvable_of_surjective (f := f.subgroupMap ⁅J i, J j⁆)
      (f.subgroupMap_surjective _)

/-- In a group whose only minimal normal subgroup has exponent `q`, a nilpotent normal subgroup is
a `q`-group. -/
theorem nilpotent_le_pCore (q : ℕ) [Fact q.Prime] {K : Type} [Group K] [Finite K]
    (Z : Subgroup K) (hZ : IsMinimalNormal Z) (hZq : ∀ z ∈ Z, z ^ q = 1)
    (huniq : ∀ W : Subgroup K, IsMinimalNormal W → W = Z) (F : Subgroup K) [F.Normal]
    (hF : Group.IsNilpotent F) : F ≤ pCore q K := by
  have hq : q.Prime := Fact.out
  refine PGroupAux.le_pCore' q F inferInstance (IsPGroup.of_card (n := _)
    (Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := F)).ne' fun {l} hl hdvd => ?_))
  by_contra hlq
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨P⟩ : Nonempty (Sylow l F) := inferInstance
  have hPn : (P : Subgroup F).Normal := by
    have h := (Group.isNilpotent_of_finite_tfae (G := F)).out 1 4
    exact h.mp hF l ⟨hl⟩ P
  have : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
  have hPm : ((P : Subgroup F).map F.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hPne : (P : Subgroup F).map F.subtype ≠ ⊥ := fun h =>
    P.ne_bot_of_dvd_card hdvd
      ((Subgroup.map_eq_bot_iff_of_injective _ F.subtype_injective).mp h)
  obtain ⟨W, hW, hWP⟩ := PhaseAAux.exists_minimalNormal_le _ hPm hPne
  rw [huniq W hW] at hWP
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Z, z ≠ 1 := by
    by_contra h
    push Not at h
    exact hZ.2.1 ((Subgroup.eq_bot_iff_forall Z).mpr h)
  obtain ⟨y, hy, ey⟩ := hWP hz
  obtain ⟨a, ha⟩ := P.isPGroup' ⟨y, hy⟩
  have h1 : z ^ l ^ a = 1 := by
    rw [← ey, ← map_pow]
    exact (congrArg (fun w : (P : Subgroup F) => F.subtype w) ha).trans (map_one _)
  have h2 : orderOf z ∣ q := orderOf_dvd_of_pow_eq_one (hZq z hz)
  have h3 : orderOf z ∣ l ^ a := orderOf_dvd_of_pow_eq_one h1
  have h4 : Nat.Coprime q (l ^ a) :=
    Nat.Coprime.pow_right a ((Nat.coprime_primes hq hl).mpr (Ne.symm hlq))
  exact hz1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h4 h2 h3))

/-- A finite family of finite groups is solved if in all sections of all members the lifts of
distinct factors commute modulo a nilpotent normal subgroup, and the Phase-B sections have no
twenty-five independent perfect subgroups and commute, at the chief factors on top of the Phase-A
residual, with the slot kernels modulo a nilpotent normal subgroup. No prime is common to the
members. -/
theorem solves_family_of_nilpotent_residual (hOut : SchreierConjecture) {κ : Type} [Finite κ]
    (Γ : κ → Type) [∀ c, Group (Γ c)] [∀ c, Finite (Γ c)]
    (hfc : ∀ (c : κ) (H : Subgroup (Γ c)) (K : Type) [Group K] [Finite K] (ψ : H →* K),
      Function.Surjective ψ →
        ∃ (F : Subgroup K) (_ : F.Normal), Group.IsNilpotent F ∧ FactorCommutativity K F)
    (h25 : ∀ (c : κ) (s : Sec (Γ c) (⊤ : Subgroup (Γ c))), IsPhaseB s.Grp → ¬ Spread s.Grp 25)
    (hres : ∀ (c : κ) (s : Sec (Γ c) (⊤ : Subgroup (Γ c))) (A N : Subgroup s.Grp) [A.Normal]
      [N.Normal], TopChief A N →
        ∃ (F : Subgroup s.Grp) (_ : F.Normal), Group.IsNilpotent F ∧ ⁅A, N⁆ ≤ F)
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass Γ) r k := by
  classical
  let Se : Type := Σ c : κ, Sec (Γ c) (⊤ : Subgroup (Γ c))
  have : Finite Se := inferInstanceAs (Finite (Σ c : κ, Sec (Γ c) (⊤ : Subgroup (Γ c))))
  -- one model for every isomorphism type of sections
  let sd : Setoid Se :=
    ⟨fun s t => Nonempty (s.2.Grp ≃* t.2.Grp), ⟨fun _ => ⟨MulEquiv.refl _⟩,
      fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩⟩
  let T : Quotient sd → Type := fun t => (Quotient.out t).2.Grp
  let Q : ∀ t, Subgroup (T t) := fun t => (exists_supplement (T t)).choose
  have hQ : ∀ t, socle (T t) ⊔ Q t = ⊤ := fun t => (exists_supplement (T t)).choose_spec.1
  have hQs : ∀ t, Group.IsSolvable (socle (T t) ⊓ Q t : Subgroup (T t)) := fun t =>
    (exists_supplement (T t)).choose_spec.2
  have hT : ∀ t t', Nonempty (T t ≃* T t') → t = t' := fun t t' h => by
    rw [← Quotient.out_eq t, ← Quotient.out_eq t']
    exact Quotient.sound h
  have hmodel : ∀ s : Se, ∃ t, Nonempty (T t ≃* s.2.Grp) := fun s =>
    ⟨Quotient.mk sd s, Quotient.mk_out (s := sd) s⟩
  have hsubS : ∀ s : Se, ∀ H : Subgroup s.2.Grp, ∃ u : Se, Nonempty (H ≃* u.2.Grp) := by
    intro s H
    obtain ⟨u, e⟩ := exists_sec_subgroup s.2 H
    exact ⟨⟨s.1, u⟩, e⟩
  have htop : ∀ s : Se, ∀ (N : Subgroup s.2.Grp) [N.Normal],
      ∃ u : Se, Nonempty (s.2.Grp ⧸ N ≃* u.2.Grp) := by
    intro s N _
    obtain ⟨u, e⟩ := exists_sec_quotient s.2 N fun x _ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective s.2.N x
      exact ⟨y, trivial, rfl⟩
    exact ⟨⟨s.1, u⟩, e⟩
  -- the Phase-A sections
  let ι := {s : Se // IsPhaseA s.2.Grp}
  let A : ι → Type := fun s => s.1.2.Grp
  have hAsub : ∀ (i : ι) (H : Subgroup (A i)), ∃ j, Nonempty (H ≃* A j) := by
    intro i H
    obtain ⟨u, ⟨e⟩⟩ := hsubS i.1 (show Subgroup i.1.2.Grp from H)
    exact ⟨⟨u, phaseA_of_surjective e.toMonoidHom e.surjective
      (lem_4_9_subgroup_proved i.1.2.Grp i.2 _)⟩, ⟨e⟩⟩
  have hAquot : ∀ (i : ι) (N : Subgroup (A i)) [N.Normal],
      ∃ j, Nonempty (A i ⧸ N ≃* A j) := by
    intro i N _
    obtain ⟨u, ⟨e⟩⟩ := htop i.1 (show Subgroup i.1.2.Grp from N)
    exact ⟨⟨u, phaseA_of_surjective e.toMonoidHom e.surjective
      (lem_4_9_quotient_proved i.1.2.Grp i.2 _)⟩, ⟨e⟩⟩
  have hAsol : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass A) r' k₀ := by
    intro r' hr'
    refine SectionsAAux.solves_sections_phaseA (fun 𝒦 hiso => solves_adjoin_monolith 𝒦 hiso)
      A hAsub hAquot (fun i => i.2) (fun K _ _ hK Z hZ => ?_) r' hr'
    obtain ⟨i, ⟨e⟩⟩ := hK
    obtain ⟨F, hFn, hFnil, hFC⟩ := hfc i.1.1 i.1.2.H K
      (e.symm.toMonoidHom.comp (QuotientGroup.mk' i.1.2.N))
      (e.symm.surjective.comp (QuotientGroup.mk'_surjective i.1.2.N))
    have hle := SectionsAAux.nilpotent_le_centralizer F Z hFnil hZ
    exact fun E hE E' hE' hne => (hFC E hE E' hE' hne).trans hle
  -- the family: the Phase-A sections and the Phase-B sections
  let V := PGroupAux.Join A (fun s : Se => s.2.Grp)
  let Z₀ : Set (ι ⊕ Se) := Set.range Sum.inl
  let XB : Set (ι ⊕ Se) := {i | ∃ s : Se, i = .inr s ∧ IsPhaseB s.2.Grp}
  have hZ₀ : ∀ (M : Type) [Group M], familyClass A M → PGroupAux.fam V Z₀ M := by
    rintro M _ ⟨j, ⟨e⟩⟩
    exact (PGroupAux.fam_iff V _ _).mpr ⟨.inl j, ⟨j, rfl⟩, ⟨e⟩⟩
  have hAmem : ∀ (s : Se) (M : Type) [Group M], IsPhaseA M →
      Nonempty (M ≃* s.2.Grp) → familyClass A M := by
    rintro s M _ hM ⟨e⟩
    exact ⟨⟨s, phaseA_of_surjective e.toMonoidHom e.surjective hM⟩, ⟨e⟩⟩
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
    obtain ⟨u, ⟨e⟩⟩ := hsubS s (show Subgroup s.2.Grp from H)
    by_cases hu : IsPhaseA u.2.Grp
    · exact PGroupAux.fam_mono V Set.subset_union_left _ (hZ₀ _ (hAmem u _
        (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hu) ⟨e⟩))
    · exact (PGroupAux.fam_iff V _ _).mpr ⟨.inr u, Or.inr ⟨u, rfl, hu⟩, ⟨e⟩⟩
  -- the slot data of a Phase-B section
  have hslots : ∀ s : Se, IsPhaseB s.2.Grp → ∀ FA : GroupClass,
      (∀ (M : Type) [Group M], familyClass A M → FA M) →
      ∃ S : SlotData s.2.Grp, S.Admissible FA ∧ NonCentralAux.BaseOK S ∧ S.Covered FA T Q ∧
        S.aux ≠ ⊥ ∧ (∀ Z : Subgroup s.2.Grp, Z.Normal → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) →
          Z ≤ S.total) ∧
        ∀ q : ℕ, (∀ (B N : Subgroup s.2.Grp) [B.Normal] [N.Normal], TopChief B N →
          ⁅B, N⁆ ≤ pCore q s.2.Grp) → S.Hypothesis3 q FA := by
    intro s hs FA hFA
    refine slots_of hOut (h25 s.1 s.2 hs) hs FA (fun N _ hN => ?_) (fun U hU => ?_) T Q
      (fun N _ => ?_) hQs
    · obtain ⟨u, e⟩ := htop s N
      exact hFA _ (hAmem u _ hN e)
    · obtain ⟨u, e⟩ := hsubS s U
      exact hFA _ (hAmem u _ hU e)
    · obtain ⟨u, ⟨e⟩⟩ := htop s N
      obtain ⟨t, ⟨g⟩⟩ := hmodel u
      exact ⟨t, ⟨g.trans e.symm⟩⟩
  have hall : Solved (PGroupAux.fam V (Z₀ ∪ XB)) := by
    refine PGroupAux.solved_adjoin_all V Z₀ XB hbase hbaseSol hXsub ?_
    rintro Y h0 hYX hclosed hsol _ ⟨s, rfl, hs⟩ hproper hsmall r' hr'
    change ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => PGroupAux.fam V Y K ∨ Nonempty (K ≃* s.2.Grp)) r' k
    have hquot : ∀ (N : Subgroup s.2.Grp) [N.Normal], N ≠ ⊥ →
        PGroupAux.fam V Y (s.2.Grp ⧸ N) := by
      intro N _ hN
      obtain ⟨u, ⟨e⟩⟩ := htop s N
      by_cases hu : IsPhaseA u.2.Grp
      · exact PGroupAux.fam_mono V h0 _ (hZ₀ _ (hAmem u _
          (phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective hu) ⟨e⟩))
      have hlt : Nat.card u.2.Grp < Nat.card s.2.Grp := by
        rw [← Nat.card_congr e.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      exact familyClass_iso _ _ _ (hsmall (.inr u) ⟨u, rfl, hu⟩ hlt) ⟨e.symm⟩
    have hproper' : ∀ H : Subgroup s.2.Grp, H ≠ ⊤ → PGroupAux.fam V Y H := hproper
    have : Nontrivial s.2.Grp := by
      rcases subsingleton_or_nontrivial s.2.Grp with h | h
      · exact absurd (NonCentralAux.phaseA_of_subsingleton s.2.Grp) hs
      · exact h
    by_cases hm : ∃ M : Subgroup s.2.Grp, IsMinimalNormal M ∧
        (∀ N : Subgroup s.2.Grp, IsMinimalNormal N → N = M) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y = y * x
    swap
    · exact solves_adjoin_of (fun 𝒦 hiso => solves_adjoin_monolith 𝒦 hiso)
        (PGroupAux.fam V Y) (fun K K' _ _ => familyClass_iso _ K K') hsol s.2.Grp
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
      refine ⟨⟨.inl i, h0 ⟨i, rfl⟩⟩, i.2, ⟨e⟩⟩
    have hslotY : ∀ y : Y, IsPhaseB (Gf y) → ∃ S : SlotData (Gf y),
        S.Admissible (phaseAClass Gf) ∧ NonCentralAux.BaseOK S ∧
          S.Covered (phaseAClass Gf) T Q := by
      rintro ⟨i | u, hy⟩ hB
      · exact absurd i.2 hB
      · have key : ∃ S : SlotData u.2.Grp, S.Admissible (phaseAClass Gf) ∧
            NonCentralAux.BaseOK S ∧ S.Covered (phaseAClass Gf) T Q := by
          obtain ⟨S, h1, h2, h3, -⟩ := hslots u hB (phaseAClass Gf) hphase
          exact ⟨S, h1, h2, h3⟩
        exact key
    let S : ∀ y, IsPhaseB (Gf y) → SlotData (Gf y) := fun y h => (hslotY y h).choose
    have hS : ∀ y (h : IsPhaseB (Gf y)), (S y h).Admissible (phaseAClass Gf) ∧
        NonCentralAux.BaseOK (S y h) ∧ (S y h).Covered (phaseAClass Gf) T Q :=
      fun y h => (hslotY y h).choose_spec
    obtain ⟨SK, hadm, hbK, hcovK, haux, htotal, hH3⟩ := hslots s hs (phaseAClass Gf) hphase
    have hZK : Z ≤ SK.total ⊓ SK.aux := by
      refine le_inf (htotal Z inferInstance hab) ?_
      obtain ⟨W, hW, hWa⟩ := PhaseAAux.exists_minimalNormal_le SK.aux inferInstance haux
      exact huniq W hW ▸ hWa
    have hsubY : ∀ (y : Y) (H : Subgroup (Gf y)), ∃ y', Nonempty (H ≃* Gf y') :=
      fun y H => hclosed y.1 y.2 H
    have hquotZ : ∃ y, Nonempty (s.2.Grp ⧸ Z ≃* Gf y) := hquot Z hM.2.1
    have hnq : ∀ {X Y : Type} [Group X] [Group Y] (S₁ : SlotData X) (S₂ : SlotData Y),
        NonCentralAux.BaseOK S₁ → NonCentralAux.BaseOK S₂ → S₁.NonQuotient S₂ :=
      fun S₁ S₂ h₁ h₂ j j' g hg => h₂.phaseB j' (phaseA_of_surjective g hg (h₁.phaseA_slot j))
    by_cases hc : ∀ j, ⁅SK.monolithLift j, Z⁆ = ⊥
    · exact thm_4_10_proved Gf hsubY hsol s.2.Grp Z hab hquotZ hproper' S SK hZK
        (fun y h => (hS y h).1) hadm
        (fun y h y' h' => hnq _ _ (hS y h).2.1 (hS y' h').2.1)
        (fun y h => ⟨hnq _ _ (hS y h).2.1 hbK, hnq _ _ hbK (hS y h).2.1⟩)
        (hnq _ _ hbK hbK) hc T Q hT hQ (fun y h => (hS y h).2.2) hcovK r' hr'
    have hSK : SK.Hypothesis3 q (phaseAClass Gf) := by
      refine hH3 q fun B N _ _ h => ?_
      obtain ⟨F, hFn, hFnil, hF⟩ := hres s.1 s.2 B N h
      have := hFn
      exact hF.trans (nilpotent_le_pCore q Z hM hpow huniq F hFnil)
    exact noncentral_step_mixed q Gf hsubY hsol s.2.Grp Z hM hab hpow hquotZ hproper' S
      (fun y h => (hS y h).2.1) SK hSK hZK (not_forall.mp hc) r' hr'
  -- every member is a section
  have hmem : ∀ c, PGroupAux.fam V (Z₀ ∪ XB) (Γ c) := by
    intro c
    let u : Se := ⟨c, ⟨⊤, ⊥, inferInstance, bot_le⟩⟩
    let eu : Γ c ≃* u.2.Grp := Subgroup.topEquiv.symm.trans QuotientGroup.quotientBot.symm
    by_cases hu : IsPhaseA u.2.Grp
    · exact PGroupAux.fam_mono V Set.subset_union_left _ (hZ₀ _ (hAmem u _
        (phaseA_of_surjective eu.symm.toMonoidHom eu.symm.surjective hu) ⟨eu⟩))
    · exact (PGroupAux.fam_iff V _ _).mpr ⟨.inr u, Or.inr ⟨u, rfl, hu⟩, ⟨eu⟩⟩
  obtain ⟨k, hk⟩ := hall r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨c, ⟨e⟩⟩ := hK
  exact familyClass_iso _ _ _ (hmem c) ⟨e.symm⟩

/-- The same for one group. -/
theorem solves_of_nilpotent_residual (hOut : SchreierConjecture) (Γ : Type) [Group Γ] [Finite Γ]
    (hfc : ∀ (H : Subgroup Γ) (K : Type) [Group K] [Finite K] (ψ : H →* K),
      Function.Surjective ψ →
        ∃ (F : Subgroup K) (_ : F.Normal), Group.IsNilpotent F ∧ FactorCommutativity K F)
    (h25 : ∀ s : Sec Γ (⊤ : Subgroup Γ), IsPhaseB s.Grp → ¬ Spread s.Grp 25)
    (hres : ∀ (s : Sec Γ (⊤ : Subgroup Γ)) (A N : Subgroup s.Grp) [A.Normal] [N.Normal],
      TopChief A N → ∃ (F : Subgroup s.Grp) (_ : F.Normal), Group.IsNilpotent F ∧ ⁅A, N⁆ ≤ F)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k, hk⟩ := solves_family_of_nilpotent_residual hOut (fun _ : Unit => Γ)
    (fun _ => hfc) (fun _ => h25) (fun _ => hres) r hr
  exact ⟨k, cohSolves_mono (fun K _ hK => ⟨(), hK⟩) hk⟩

end NilSectionAux

end CosetCSP
