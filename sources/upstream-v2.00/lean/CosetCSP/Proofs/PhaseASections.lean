/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.Immunity
import CosetCSP.Proofs.PhaseBResidual
import CosetCSP.Proofs.PhaseARadical
import CosetCSP.Proofs.CentralizerInduction
import CosetCSP.Defs.Wreath
import CosetCSP.Proofs.HallAlign
import CosetCSP.Proofs.WreathTower

/-!
# Groups all of whose sections are Phase A, and extensions of small permutation groups

* `solves_sections_phaseA`: a finite family closed under subgroups and quotients, all of whose
  members are Phase A and satisfy factor-commutativity modulo the centralizer of every minimal
  normal subgroup, is solved at every arity (from Theorems 4.2 and 4.7).
* `solves_of_commute_mod`: a finite Phase-A group with a nilpotent normal subgroup `R` such that
  in every perfect subgroup the lifts of distinct factors commute modulo `R` is solved.
* `solves_wreath_perm`: Lemma 8.1(1), a solvable group wreathed with the symmetric group of
  degree at most `24`.
* `solves_nilpotent_by_perm`: an extension of a permutation group of degree at most `24` by a
  nilpotent group; `solves_family_nilpotent_by_perm`: finitely many such groups at once.
-/

open scoped Pointwise commutatorElement

namespace CosetCSP

namespace SectionsAAux

open ClassInductionAux SectionInductionAux RadicalAux FactorAux

/-- A nilpotent normal subgroup centralizes every minimal normal subgroup. -/
theorem nilpotent_le_centralizer {K : Type*} [Group K] (B Z : Subgroup K) [B.Normal]
    (hB : Group.IsNilpotent B) (hZ : IsMinimalNormal Z) :
    B ≤ Subgroup.centralizer (Z : Set K) := by
  have := hZ.1
  rcases hZ.2.2 ⁅Z, B⁆ inferInstance (Subgroup.commutator_le_left Z B) with h | h
  · refine Subgroup.commutator_eq_bot_iff_le_centralizer.mp ?_
    rw [Subgroup.commutator_comm]
    exact h
  · exfalso
    obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries B).mp hB
    have hall : ∀ m, Z ≤ B.lowerCentralSeries m := by
      intro m
      induction m with
      | zero => exact h.ge.trans (Subgroup.commutator_le_right Z B)
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        exact h.ge.trans (Subgroup.commutator_mono ih le_rfl)
    exact hZ.2.1 (le_bot_iff.mp (hn ▸ hall n))

/-- A finite family closed under subgroups and quotients, all of whose members are Phase A and
satisfy factor-commutativity modulo the centralizer of every minimal normal subgroup, is solved at
every arity. -/
theorem solves_sections_phaseA (hadj : AdjoinsMonolith) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hA : ∀ i, IsPhaseA (G i))
    (hfc : ∀ (K : Type) [Group K] [Finite K], familyClass G K → ∀ Z : Subgroup K,
      IsMinimalNormal Z → FactorCommutativity K (Subgroup.centralizer (Z : Set K)))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  have : Fintype ι := Fintype.ofFinite ι
  refine familyClass_solved G hsub hquot
    (fun a s hsol hc ih hproper hquot' r' hr' => ?_) r hr
  have := nontrivial_of_not_isSolvable hsol
  by_cases hab : ∃ M : Subgroup (G a), IsMinimalNormal M ∧
      (∀ N : Subgroup (G a), IsMinimalNormal N → N = M) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y = y * x
  · obtain ⟨M, hM, -, hcomm⟩ := hab
    have : M.Normal := hM.1
    have hMs : Group.IsSolvable M := by
      have : IsMulCommutative M := ⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩
      infer_instance
    have toF : ∀ (K : Type) [Group K], partClass G s K →
        familyClass (fun j : {i : ι // partClass G s (G i)} => G j.1) K := by
      intro K _ hK
      obtain ⟨i, ⟨e⟩⟩ := hK.1
      exact ⟨⟨i, partClass_iso G s K (G i) hK ⟨e⟩⟩, ⟨e⟩⟩
    have ofF : ∀ (K : Type) [Group K],
        familyClass (fun j : {i : ι // partClass G s (G i)} => G j.1) K → partClass G s K := by
      rintro K _ ⟨j, ⟨e⟩⟩
      exact partClass_iso G s (G j.1) K j.2 ⟨e.symm⟩
    have hsection : ∀ (H : Subgroup (G a)) (N : Subgroup H) [N.Normal],
        ¬ Group.IsSolvable (H ⧸ N) → (M.subgroupOf H).map (QuotientGroup.mk' N) ≠ ⊥ →
        IsPhaseA (H ⧸ N) ∧
          ∃ (p : ℕ) (Z : Subgroup (H ⧸ N)), p.Prime ∧ IsMinimalNormal Z ∧
            Z ≤ (M.subgroupOf H).map (QuotientGroup.mk' N) ∧
            (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) ∧
            (⁅derivedLimit (H ⧸ N), Z⁆ = ⊥ ∨
              FactorCommutativity (H ⧸ N) (Subgroup.centralizer (Z : Set (H ⧸ N)))) := by
      intro H N _ _ hne
      have hfam : familyClass G (H ⧸ N) := by
        obtain ⟨j, ⟨e⟩⟩ := familyClass_subgroup G hsub (G a) ⟨a, ⟨MulEquiv.refl _⟩⟩ H
        have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
        obtain ⟨l, ⟨f⟩⟩ := hquot j (N.map e.toMonoidHom)
        exact ⟨l, ⟨(QuotientGroup.congr N (N.map e.toMonoidHom) e rfl).trans f⟩⟩
      have hPA : IsPhaseA (H ⧸ N) := by
        obtain ⟨l, ⟨f⟩⟩ := hfam
        exact phaseA_of_surjective f.symm.toMonoidHom f.symm.surjective (hA l)
      have : ((M.subgroupOf H).map (QuotientGroup.mk' N)).Normal :=
        Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
      have h1 : Group.IsSolvable (M.subgroupOf H) := by
        have := hMs
        let g : M.subgroupOf H →* M :=
          (H.subtype.comp (M.subgroupOf H).subtype).codRestrict M fun x => x.2
        have hg : Function.Injective g := fun x y e =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
        exact Group.isSolvable_of_isSolvable_injective hg
      have h2 : Group.IsSolvable ((M.subgroupOf H).map (QuotientGroup.mk' N)) := by
        have := h1
        exact Group.isSolvable_of_surjective
          (f := (QuotientGroup.mk' N).subgroupMap (M.subgroupOf H))
          ((QuotientGroup.mk' N).subgroupMap_surjective (M.subgroupOf H))
      obtain ⟨q, Z, hq, hZ, hZR, hab, hpow⟩ := SolvableOverHSS.exists_minimal_le _ h2 hne
      exact ⟨hPA, q, Z, hq, hZ, hZR, hab, hpow, Or.inr (hfc (H ⧸ N) hfam Z hZ)⟩
    obtain ⟨k, hk⟩ := thm_4_7_proved (fun j : {i : ι // partClass G s (G i)} => G j.1)
      (fun j H => toF H (partClass_subgroup G hsub s hc (G j.1) j.2 H))
      (fun j => hA j.1)
      (fun r'' hr'' => by
        obtain ⟨k, hk⟩ := ih r'' hr''
        exact ⟨k, cohSolves_mono (fun K _ hK => ofF K hK) hk⟩)
      (G a) M hMs (toF _ (hquot' M hM.2.1)) hsection r' hr'
    exact ⟨k, cohSolves_mono (fun K _ hK => hK.imp_left (toF K)) hk⟩
  · exact solves_adjoin_of hadj (partClass G s) (fun K K' _ _ => partClass_iso G s K K') ih
      (G a) (fun M hM huniq hcomm => hab ⟨M, hM, huniq, hcomm⟩) hquot' hproper r' hr'

/-- If in every perfect subgroup of `Γ` the lifts of distinct factors commute modulo the normal
subgroup `R`, then in every quotient `K` of a subgroup `H` they commute modulo the image of
`R ∩ H`. -/
theorem commute_mod_section {Γ K : Type} [Group Γ] [Finite Γ] [Group K] [Finite K]
    (R : Subgroup Γ)
    (hfc : ∀ M : Subgroup Γ, ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ →
      FactorCommutativity M (R.subgroupOf M))
    (H : Subgroup Γ) (ψ : H →* K) (hψ : Function.Surjective ψ) :
    FactorCommutativity K ((R.subgroupOf H).map ψ) := by
  intro E hE E' hE' hne
  set D : Subgroup K := derivedLimit K with hD
  obtain ⟨d, hd⟩ := ImmunityAux.factor_of_derived K ⟨E, hE⟩
  obtain ⟨d', hd'⟩ := ImmunityAux.factor_of_derived K ⟨E', hE'⟩
  set H' : Subgroup H := D.comap ψ with hH'
  let π : H' →* D := (ψ.comp H'.subtype).codRestrict D fun x => x.2
  have hπ : Function.Surjective π := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := hψ q
    exact ⟨⟨a, hq⟩, rfl⟩
  have hDperf : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ :=
    PermBoundAux.perfect_type (LiftAux.derivedLimit_perfect K)
  obtain ⟨M₀, hM₀, hsurj, hsolv⟩ := ImmunityAux.exists_perfect_cover π hπ hDperf
  let inc : H' →* Γ := H.subtype.comp H'.subtype
  have hinc : Function.Injective inc := H.subtype_injective.comp H'.subtype_injective
  set M : Subgroup Γ := M₀.map inc with hM
  let eM : M₀ ≃* M := M₀.equivMapOfInjective inc hinc
  let f : M →* D := (π.comp M₀.subtype).comp eM.symm.toMonoidHom
  have hf : Function.Surjective f := hsurj.comp eM.symm.surjective
  have hfsolv : Group.IsSolvable f.ker := by
    let g : f.ker →* (π.comp M₀.subtype).ker :=
      (eM.symm.toMonoidHom.comp f.ker.subtype).codRestrict _ fun x => x.2
    have hg : Function.Injective g := fun x y e =>
      Subtype.ext (eM.symm.injective (congrArg Subtype.val e))
    exact Group.isSolvable_of_isSolvable_injective hg
  have hMperf : ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ := by
    have h1 := congrArg (Subgroup.map eM.toMonoidHom) hM₀
    rwa [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eM.surjective] at h1
  obtain ⟨j, hj⟩ := ImmunityAux.factor_of_surjective f hf d
  obtain ⟨j', hj'⟩ := ImmunityAux.factor_of_surjective f hf d'
  have hjj : j ≠ j' := by
    intro h0
    apply hne
    have h1 : FactorAux.lift (⟨E, hE⟩ : Factors K) = FactorAux.lift ⟨E', hE'⟩ := by
      rw [← hd, ← hd', ← hj, ← hj', h0]
    have h3 := congrArg (Subgroup.map (FactorAux.rad K)) h1
    rwa [FactorAux.map_lift, FactorAux.map_lift] at h3
  have hle : ⁅FactorAux.lift j, FactorAux.lift j'⁆ ≤ R.subgroupOf M :=
    hfc M hMperf j.1 j.2 j'.1 j'.2 fun h0 => hjj (Subtype.ext h0)
  have hR : ((R.subgroupOf M).map f).map D.subtype ≤ (R.subgroupOf H).map ψ := by
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨((eM.symm m).1 : H'), ?_, rfl⟩
    have h1 : inc (eM.symm m).1 = (m : Γ) := congrArg Subtype.val (eM.apply_symm_apply m)
    change inc (eM.symm m).1 ∈ R
    rw [h1]
    exact hm
  have h1 := Subgroup.map_mono (f := f) hle
  rw [Subgroup.map_commutator, hj, hj'] at h1
  have h2 := Subgroup.map_mono (f := D.subtype) h1
  rw [Subgroup.map_commutator, hd, hd'] at h2
  exact h2.trans hR

/-- A finite family of finite Phase-A groups, each with a nilpotent normal subgroup `R i` such
that in every perfect subgroup the lifts of distinct factors commute modulo `R i`, is solved at
every arity. -/
theorem solves_family_of_commute_mod (hadj : AdjoinsMonolith) {ι : Type} [Finite ι]
    (Γ : ι → Type) [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)] (hA : ∀ i, IsPhaseA (Γ i))
    (R : ∀ i, Subgroup (Γ i)) [∀ i, (R i).Normal] (hR : ∀ i, Group.IsNilpotent (R i))
    (hfc : ∀ i, ∀ M : Subgroup (Γ i), ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ →
      FactorCommutativity M ((R i).subgroupOf M))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass Γ) r k := by
  obtain ⟨k, hk⟩ := solves_sections_phaseA hadj
    (fun s : Σ i, Sec (Γ i) (⊤ : Subgroup (Γ i)) => s.2.Grp)
    (fun s W => by
      obtain ⟨t, ht⟩ := exists_sec_subgroup s.2 W
      exact ⟨⟨s.1, t⟩, ht⟩)
    (fun s N _ => by
      obtain ⟨t, ht⟩ := exists_sec_quotient s.2 N (by
        have h1 : (⊤ : Subgroup (Γ s.1)).subgroupOf s.2.H = ⊤ := Subgroup.top_subgroupOf s.2.H
        rw [h1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective s.2.N)]
        exact le_top)
      exact ⟨⟨s.1, t⟩, ht⟩)
    (fun s => phaseA_of_surjective (QuotientGroup.mk' s.2.N) (QuotientGroup.mk'_surjective _)
      (ResidualAux.phaseA_subgroup (hA s.1) s.2.H))
    (fun K _ _ hK Z hZ => by
      obtain ⟨⟨i, s⟩, ⟨e⟩⟩ := hK
      let ψ : s.H →* K := e.symm.toMonoidHom.comp (QuotientGroup.mk' s.N)
      have hψ : Function.Surjective ψ :=
        e.symm.surjective.comp (QuotientGroup.mk'_surjective s.N)
      have : (((R i).subgroupOf s.H).map ψ).Normal := Subgroup.Normal.map inferInstance _ hψ
      have hnil : Group.IsNilpotent (((R i).subgroupOf s.H).map ψ) := by
        have := hR i
        let g : (R i).subgroupOf s.H →* R i :=
          (s.H.subtype.comp ((R i).subgroupOf s.H).subtype).codRestrict (R i) fun x => x.2
        have hg : Function.Injective g := fun x y e =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
        have : Group.IsNilpotent ((R i).subgroupOf s.H) :=
          Subgroup.isNilpotent_of_ker_le_center g (by
            rw [(MonoidHom.ker_eq_bot_iff g).mpr hg]
            exact bot_le)
        exact Group.nilpotent_of_surjective (ψ.subgroupMap ((R i).subgroupOf s.H))
          (ψ.subgroupMap_surjective ((R i).subgroupOf s.H))
      intro E hE E' hE' hne
      exact (commute_mod_section (R i) (hfc i) s.H ψ hψ E hE E' hE' hne).trans
        (nilpotent_le_centralizer _ Z hnil hZ))
    r hr
  refine ⟨k, cohSolves_mono (fun K _ hK => ?_) hk⟩
  obtain ⟨i, ⟨e⟩⟩ := hK
  let t : Sec (Γ i) (⊤ : Subgroup (Γ i)) := ⟨⊤, ⊥, inferInstance, bot_le⟩
  exact ⟨⟨i, t⟩, ⟨e.trans (Subgroup.topEquiv.symm.trans QuotientGroup.quotientBot.symm)⟩⟩

/-- A finite Phase-A group `Γ` with a nilpotent normal subgroup `R` such that in every perfect
subgroup the lifts of distinct factors commute modulo `R` is solved at every arity. -/
theorem solves_of_commute_mod (hadj : AdjoinsMonolith) (Γ : Type) [Group Γ] [Finite Γ]
    (hA : IsPhaseA Γ) (R : Subgroup Γ) [R.Normal] (hR : Group.IsNilpotent R)
    (hfc : ∀ M : Subgroup Γ, ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ →
      FactorCommutativity M (R.subgroupOf M))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k := by
  obtain ⟨k, hk⟩ := solves_family_of_commute_mod hadj (fun _ : Unit => Γ) (fun _ => hA)
    (fun _ => R) (fun _ => hR) (fun _ => hfc) r hr
  exact ⟨k, cohSolves_mono (fun K _ hK => ⟨(), hK⟩) hk⟩

/-! ## Permutation groups of degree at most `24` -/

/-- Every group of permutations of at most `24` points is Phase A, given Schreier's
conjecture. -/
theorem phaseA_perm (hOut : SchreierConjecture) (α : Type) [Finite α] (hα : Nat.card α ≤ 24) :
    IsPhaseA (Equiv.Perm α) :=
  ResidualAux.phaseA_of_count hOut _ fun H =>
    ResidualAux.count_perm H α hα H.subtype H.subtype_injective

/-- Lifts of distinct factors commute in every permutation image of degree at most `39`. -/
theorem lifts_commute_image {M α : Type} [Group M] [Finite M] [Finite α]
    (hα : Nat.card α ≤ 39) (f : M →* Equiv.Perm α) (i j : Factors M) (hij : i ≠ j) :
    ∀ a ∈ FactorAux.lift i, ∀ b ∈ FactorAux.lift j, f a * f b = f b * f a := by
  intro a ha b hb
  have h1 := PermBoundAux.bound39 (Nat.card α) hα M _ _ (pair_lifts M i j hij) α rfl f
  have h2 : f ⁅a, b⁆ ∈ (⊥ : Subgroup (Equiv.Perm α)) :=
    h1 ▸ Subgroup.mem_map_of_mem f (Subgroup.commutator_mem_commutator ha hb)
  rw [Subgroup.mem_bot, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
  exact h2

/-- On at most `24` points, two perfect groups whose actions commute move disjoint sets of
points. -/
theorem disjoint_support {M α : Type} [Group M] [Finite M] [Finite α] (hα : Nat.card α ≤ 24)
    (f : M →* Equiv.Perm α) (A B : Subgroup M) (hA : ⁅A, A⁆ = A) (hB : ⁅B, B⁆ = B)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, f a * f b = f b * f a) (x : α) :
    (∀ a ∈ A, f a x = x) ∨ (∀ b ∈ B, f b x = x) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨a₀, ha₀, hax⟩, ⟨b₀, hb₀, hbx⟩⟩ := hno
  have hswap : ∀ a ∈ A, ∀ b ∈ B, ∀ y, f a (f b y) = f b (f a y) := fun a ha b hb y =>
    DFunLike.congr_fun (hcomm a ha b hb) y
  let O : α → Prop := fun y => ∃ a : A, f a x = y
  have hOA : ∀ (a : A) (y : α), O y → O (f (A.subtype a) y) := by
    rintro a _ ⟨c, rfl⟩
    refine ⟨a * c, ?_⟩
    change f ((a : M) * (c : M)) x = f (a : M) (f (c : M) x)
    rw [map_mul, Equiv.Perm.mul_apply]
  have hxO : O x := ⟨1, by simp⟩
  have hAperf := PermBoundAux.perfect_type hA
  have hBperf := PermBoundAux.perfect_type hB
  have hO5 : 5 ≤ Nat.card {y // O y} := by
    by_contra h
    have h1 := PermBoundAux.perm_four (α := {y // O y}) (by omega) hAperf
      (PermBoundAux.subAct (f.comp A.subtype) O hOA) ⟨a₀, ha₀⟩
    have h2 := DFunLike.congr_fun h1 (⟨x, hxO⟩ : {y // O y})
    exact hax (congrArg Subtype.val h2)
  -- the translates of the orbit under `B`
  let T : Set (Set α) := Set.range fun b : B => (f b) '' {y | O y}
  have hcardO : ∀ t ∈ T, Nat.card t = Nat.card {y // O y} := by
    rintro _ ⟨b, rfl⟩
    exact Nat.card_image_of_injective (f (b : M)).injective _
  have hdisj : ∀ b c : B, ∀ y, y ∈ (f b) '' {y | O y} → y ∈ (f c) '' {y | O y} →
      (f b) '' {y | O y} = (f c) '' {y | O y} := by
    have key : ∀ b c : B, ∀ y, y ∈ (f b) '' {y | O y} → y ∈ (f c) '' {y | O y} →
        (f b) '' {y | O y} ⊆ (f c) '' {y | O y} := by
      rintro b c y ⟨_, ⟨a₁, rfl⟩, e1⟩ ⟨_, ⟨a₂, rfl⟩, e2⟩ _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨f (((a * a₁⁻¹ * a₂ : A)) : M) x, ⟨_, rfl⟩, ?_⟩
      have e3 : f (c : M) (f (a₂ : M) x) = f (b : M) (f (a₁ : M) x) := e2.trans e1.symm
      have hc := hswap _ (a * a₁⁻¹ : A).2 _ c.2 (f (a₂ : M) x)
      have hb := hswap _ (a * a₁⁻¹ : A).2 _ b.2 (f (a₁ : M) x)
      have s1 : f (((a * a₁⁻¹ * a₂ : A)) : M) x =
          f (((a * a₁⁻¹ : A)) : M) (f (a₂ : M) x) := by
        rw [← Equiv.Perm.mul_apply, ← map_mul]
        rfl
      have s2 : f (((a * a₁⁻¹ : A)) : M) (f (a₁ : M) x) = f (a : M) x := by
        rw [← Equiv.Perm.mul_apply, ← map_mul]
        congr 2
        simp [mul_assoc]
      rw [s1, ← hc, e3, hb, s2]
    exact fun b c y h1 h2 => Set.Subset.antisymm (key b c y h1 h2) (key c b y h2 h1)
  have hT4 : Nat.card T ≤ 4 := by
    have hmem : ∀ t : T, ∃ y, y ∈ (t : Set α) := by
      rintro ⟨_, b, rfl⟩
      exact ⟨f (b : M) x, x, ⟨1, by simp⟩, rfl⟩
    let emb : ∀ t : T, Fin (Nat.card {y // O y}) ≃ (t : Set α) := fun t =>
      (Finite.equivFinOfCardEq (hcardO t t.2)).symm
    let m : T × Fin (Nat.card {y // O y}) → α := fun z => (emb z.1 z.2).1
    have hm : Function.Injective m := by
      rintro ⟨⟨_, b, rfl⟩, i⟩ ⟨⟨_, c, rfl⟩, j⟩ h
      change (emb _ i).1 = (emb _ j).1 at h
      have h1 := hdisj b c _ (emb ⟨_, b, rfl⟩ i).2 (h ▸ (emb ⟨_, c, rfl⟩ j).2)
      have h2 : (⟨_, b, rfl⟩ : T) = ⟨_, c, rfl⟩ := Subtype.ext h1
      revert h
      generalize hs : (⟨_, b, rfl⟩ : T) = s at h2 ⊢
      generalize ht : (⟨_, c, rfl⟩ : T) = t at h2 ⊢
      subst h2
      intro h
      exact Prod.ext rfl ((emb s).injective (Subtype.ext h))
    have h1 := Nat.card_le_card_of_injective m hm
    rw [Nat.card_prod, Nat.card_fin] at h1
    have h2 : Nat.card T * 5 ≤ 24 :=
      (Nat.mul_le_mul_left _ hO5).trans (h1.trans hα)
    omega
  have hTinv : ∀ (b : B), ∀ t ∈ T, (f (B.subtype b)) '' t ∈ T := by
    rintro b _ ⟨c, rfl⟩
    refine ⟨b * c, ?_⟩
    change (f ((b : M) * (c : M))) '' {y | O y} = (f (b : M)) '' ((f (c : M)) '' {y | O y})
    rw [map_mul, Set.image_image]
    rfl
  let g : B →* Equiv.Perm T :=
    { toFun := fun b => Equiv.ofBijective (fun t => ⟨_, hTinv b t.1 t.2⟩)
        (Finite.injective_iff_bijective.mp fun s t h => Subtype.ext
          ((f (B.subtype b)).injective.image_injective (congrArg Subtype.val h)))
      map_one' := Equiv.ext fun t => Subtype.ext (by
        change (f (B.subtype 1)) '' (t : Set α) = (t : Set α)
        rw [map_one, map_one]
        exact Set.image_id _)
      map_mul' := fun b c => Equiv.ext fun t => Subtype.ext (by
        change (f (B.subtype (b * c))) '' (t : Set α) =
          (f (B.subtype b)) '' ((f (B.subtype c)) '' (t : Set α))
        rw [map_mul, map_mul, Set.image_image]
        rfl) }
  have hstab : ∀ b : B, (f (b : M)) '' {y | O y} = {y | O y} := by
    intro b
    have h1 := PermBoundAux.perm_four (α := T) hT4 hBperf g b
    have h0 : {y | O y} ∈ T := ⟨1, by
      change (f ((1 : B) : M)) '' {y | O y} = {y | O y}
      rw [OneMemClass.coe_one, map_one]
      exact Set.image_id _⟩
    have h2 := DFunLike.congr_fun h1 ⟨_, h0⟩
    exact congrArg Subtype.val h2
  have hOB : ∀ (b : B) (y : α), O y → O (f (B.subtype b) y) := fun b y hy =>
    (hstab b).le ⟨y, hy, rfl⟩
  let β : B →* Equiv.Perm {y // O y} := PermBoundAux.subAct (f.comp B.subtype) O hOB
  have hfix : ∀ b : B, β b ⟨x, hxO⟩ = ⟨x, hxO⟩ → β b = 1 := by
    intro b hb
    have hbx' : f (b : M) x = x := congrArg Subtype.val hb
    refine Equiv.ext fun y => Subtype.ext ?_
    obtain ⟨y, a, rfl⟩ := y
    change f (b : M) (f (a : M) x) = f (a : M) x
    rw [← hswap _ a.2 _ b.2, hbx']
  have hbig : 33 ≤ Nat.card β.range := by
    by_contra h
    have h1 := PermBoundAux.trivial_of_card_le (PermBoundAux.perfect_range hBperf β)
      (by omega) ⟨β ⟨b₀, hb₀⟩, _, rfl⟩
    have h2 : β ⟨b₀, hb₀⟩ = 1 := congrArg Subtype.val h1
    have h3 := DFunLike.congr_fun h2 (⟨x, hxO⟩ : {y // O y})
    exact hbx (congrArg Subtype.val h3)
  have hsmall : Nat.card β.range ≤ Nat.card {y // O y} := by
    refine Nat.card_le_card_of_injective (fun σ : β.range => σ.1 ⟨x, hxO⟩) ?_
    rintro ⟨_, b, rfl⟩ ⟨_, c, rfl⟩ h
    have h1 : β (c⁻¹ * b) = 1 := by
      refine hfix _ ?_
      rw [map_mul, Equiv.Perm.mul_apply]
      rw [show β b ⟨x, hxO⟩ = β c ⟨x, hxO⟩ from h, ← Equiv.Perm.mul_apply,
        ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact Subtype.ext h1.symm
  have h24 : Nat.card {y // O y} ≤ 24 :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hα
  omega

/-! ## Wreath products -/

/-- In `H ≀ Sym(Ω)` with `H` solvable and at most `24` points, the lifts of distinct factors of a
perfect subgroup commute. -/
theorem wreath_commute (H Ω : Type) [Group H] [Finite H] [Group.IsSolvable H] [Finite Ω]
    (hΩ : Nat.card Ω ≤ 24) (M : Subgroup (Wreath H (⊤ : Subgroup (Equiv.Perm Ω))))
    (i j : Factors M) (hij : i ≠ j) : ⁅FactorAux.lift i, FactorAux.lift j⁆ = ⊥ := by
  classical
  let f : M →* Equiv.Perm Ω :=
    (⊤ : Subgroup (Equiv.Perm Ω)).subtype.comp (SemidirectProduct.rightHom.comp M.subtype)
  have hcomm := lifts_commute_image (hΩ.trans (by norm_num)) f i j hij
  have hdis := disjoint_support hΩ f _ _ (FactorAux.lift_perfect i) (FactorAux.lift_perfect j)
    hcomm
  -- outside the points which a lift moves, its coordinates are trivial
  have hcoord : ∀ (k : Factors M) (x : Ω), (∀ a ∈ FactorAux.lift k, f a x = x) →
      ∀ a ∈ FactorAux.lift k, (a : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left x = 1 := by
    intro k x hx a ha
    have hinv : ∀ b ∈ FactorAux.lift k, (f b).symm x = x := fun b hb => by
      rw [Equiv.symm_apply_eq]
      exact (hx b hb).symm
    let c : FactorAux.lift k →* H :=
      { toFun := fun b => ((b : M) : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left x
        map_one' := rfl
        map_mul' := fun b d => by
          change (((b : M) : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))) *
            ((d : M) : Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))).left x = _
          rw [SemidirectProduct.mul_left, Pi.mul_apply]
          exact congrArg _ (congrArg _ (hinv _ b.2)) }
    have h1 := PermBoundAux.perfect_range
      (PermBoundAux.perfect_type (FactorAux.lift_perfect k)) c
    have : Group.IsSolvable c.range := inferInstance
    exact congrArg Subtype.val (PermBoundAux.trivial_of_perfect_solvable h1 ⟨c ⟨a, ha⟩, _, rfl⟩)
  refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b hb => ?_)
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have hab : f a * f b = f b * f a := hcomm a ha b hb
  -- each element leaves the coordinates of the other unchanged
  have hmove : ∀ (k l : Factors M),
      (∀ x, (∀ c ∈ FactorAux.lift k, f c x = x) ∨ (∀ d ∈ FactorAux.lift l, f d x = x)) →
      ∀ c ∈ FactorAux.lift k, ∀ d ∈ FactorAux.lift l, ∀ x,
        (d : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left ((f c).symm x) =
          (d : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left x := by
    intro k l hkl c hc d hd x
    by_cases hx : (f c).symm x = x
    · rw [hx]
    have hx1 : ¬ ∀ c ∈ FactorAux.lift k, f c x = x := fun h => hx (by
      rw [Equiv.symm_apply_eq]
      exact (h c hc).symm)
    have hx2 : ¬ ∀ c ∈ FactorAux.lift k, f c ((f c⁻¹) x) = (f c⁻¹) x := by
      intro h
      apply hx
      have h1 := h c hc
      rw [map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1.symm
    have hy : ¬ ∀ e ∈ FactorAux.lift k, f e ((f c).symm x) = (f c).symm x := by
      intro h
      apply hx
      have h1 := h c hc
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hcoord l _ ((hkl _).resolve_left hy) d hd, hcoord l _ ((hkl x).resolve_left hx1) d hd]
  refine Subtype.ext (SemidirectProduct.ext (funext fun x => ?_) (Subtype.ext ?_))
  · change ((a : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))) *
        (b : Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))).left x =
      ((b : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))) *
        (a : Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))).left x
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, Pi.mul_apply, Pi.mul_apply]
    have e1 := hmove i j hdis a ha b hb x
    have e2 := hmove j i (fun y => (hdis y).symm) b hb a ha x
    change (a : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left x *
        (b : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left ((f a).symm x) =
      (b : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left x *
        (a : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left ((f b).symm x)
    rw [e1, e2]
    rcases hdis x with h | h
    · rw [hcoord i x h a ha, one_mul, mul_one]
    · rw [hcoord j x h b hb, one_mul, mul_one]
  · exact hab

/-- `H ≀ Sym(Ω)` with `H` solvable and at most `24` points is Phase A, given Schreier's
conjecture. -/
theorem phaseA_wreath_perm (hOut : SchreierConjecture) (H Ω : Type) [Group H] [Finite H]
    [Group.IsSolvable H] [Finite Ω] (hΩ : Nat.card Ω ≤ 24)
    [Finite (Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))] :
    IsPhaseA (Wreath H (⊤ : Subgroup (Equiv.Perm Ω))) := by
  let ρ : Wreath H (⊤ : Subgroup (Equiv.Perm Ω)) →* (⊤ : Subgroup (Equiv.Perm Ω)) :=
    SemidirectProduct.rightHom
  have hρ : Function.Surjective ρ := SemidirectProduct.rightHom_surjective
  have hr : ∀ v : ρ.ker, (v.1 : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).right = 1 :=
    fun v => MonoidHom.mem_ker.mp v.2
  let φ : ρ.ker →* (Ω → H) :=
    MonoidHom.mk' (fun v => (v.1 : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))).left) fun a b => by
      change ((a.1 : Wreath H (⊤ : Subgroup (Equiv.Perm Ω))) *
        (b.1 : Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))).left = _
      rw [SemidirectProduct.mul_left, hr a, map_one]
      rfl
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (SemidirectProduct.ext h ((hr a).trans (hr b).symm))
  have : Group.IsSolvable (Ω → H) := isSolvable_pi_of_finite (fun _ : Ω => H)
  have hker : Group.IsSolvable ρ.ker := Group.isSolvable_of_isSolvable_injective hφ
  have hq : IsPhaseA (Wreath H (⊤ : Subgroup (Equiv.Perm Ω)) ⧸ ρ.ker) := by
    let e := QuotientGroup.quotientKerEquivOfSurjective ρ hρ
    exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective
      (ResidualAux.phaseA_subgroup (phaseA_perm hOut Ω hΩ) ⊤)
  exact lem_4_9_extension_proved _ ρ.ker hker hq

/-- Lemma 8.1(1): a finite solvable group wreathed with the symmetric group on at most `24`
points is solved at every arity, given Schreier's conjecture. -/
theorem solves_wreath_perm (hadj : AdjoinsMonolith) (hOut : SchreierConjecture) (H Ω : Type)
    [Group H] [Finite H] [Group.IsSolvable H] [Finite Ω] (hΩ : Nat.card Ω ≤ 24) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* Wreath H (⊤ : Subgroup (Equiv.Perm Ω)))) r k := by
  refine solves_of_commute_mod hadj _ (phaseA_wreath_perm hOut H Ω hΩ) ⊥ inferInstance
    (fun M _ => ?_) r hr
  intro E hE E' hE' hne
  have h := wreath_commute H Ω hΩ M ⟨E, hE⟩ ⟨E', hE'⟩ fun h => hne (congrArg Subtype.val h)
  exact h.le.trans bot_le

/-- A group with a nilpotent normal subgroup and a quotient permuting at most `24` points is
Phase A, given Schreier's conjecture. -/
theorem phaseA_nilpotent_by_perm (hOut : SchreierConjecture) (G Ω : Type) [Group G] [Finite G]
    [Finite Ω] (hΩ : Nat.card Ω ≤ 24) (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N)
    (f : G ⧸ N →* Equiv.Perm Ω) (hf : Function.Injective f) : IsPhaseA G := by
  have hq : IsPhaseA (G ⧸ N) := by
    have h1 := ResidualAux.phaseA_subgroup (phaseA_perm hOut Ω hΩ) f.range
    let e : G ⧸ N ≃* f.range := MonoidHom.ofInjective hf
    exact phaseA_of_surjective e.symm.toMonoidHom e.symm.surjective h1
  have := hN
  exact lem_4_9_extension_proved G N inferInstance hq

/-- In such a group the lifts of distinct factors of every subgroup commute modulo the nilpotent
normal subgroup. -/
theorem commute_nilpotent_by_perm (G Ω : Type) [Group G] [Finite G] [Finite Ω]
    (hΩ : Nat.card Ω ≤ 39) (N : Subgroup G) [N.Normal] (f : G ⧸ N →* Equiv.Perm Ω)
    (hf : Function.Injective f) (M : Subgroup G) :
    FactorCommutativity M (N.subgroupOf M) := by
  intro E hE E' hE' hne
  set g : M →* Equiv.Perm Ω := f.comp ((QuotientGroup.mk' N).comp M.subtype) with hg
  refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
  have h1 := lifts_commute_image hΩ g ⟨E, hE⟩ ⟨E', hE'⟩
    (fun h => hne (congrArg Subtype.val h)) a ha b hb
  have h2 : g ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact h1
  have h3 : QuotientGroup.mk' N (M.subtype ⁅a, b⁆) = 1 := hf (h2.trans (map_one f).symm)
  exact Subgroup.mem_subgroupOf.mpr
    ((QuotientGroup.eq_one_iff (M.subtype ⁅a, b⁆)).mp h3)

/-- A finite group with a nilpotent normal subgroup `N` whose quotient is a group of permutations
of at most `24` points is solved at every arity, given Schreier's conjecture. -/
theorem solves_nilpotent_by_perm (hadj : AdjoinsMonolith) (hOut : SchreierConjecture)
    (G Ω : Type) [Group G] [Finite G] [Finite Ω] (hΩ : Nat.card Ω ≤ 24) (N : Subgroup G)
    [N.Normal] (hN : Group.IsNilpotent N) (f : G ⧸ N →* Equiv.Perm Ω)
    (hf : Function.Injective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  solves_of_commute_mod hadj G (phaseA_nilpotent_by_perm hOut G Ω hΩ N hN f hf) N hN
    (fun M _ => commute_nilpotent_by_perm G Ω (hΩ.trans (by norm_num)) N f hf M) r hr

/-- The same for a finite family of such groups. -/
theorem solves_family_nilpotent_by_perm (hadj : AdjoinsMonolith) (hOut : SchreierConjecture)
    {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (N : ∀ i, Subgroup (G i)) [∀ i, (N i).Normal] (hN : ∀ i, Group.IsNilpotent (N i))
    (m : ι → ℕ) (hm : ∀ i, m i ≤ 24) (f : ∀ i, G i ⧸ N i →* Equiv.Perm (Fin (m i)))
    (hf : ∀ i, Function.Injective (f i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (familyClass G) r k := by
  have hc : ∀ i, Nat.card (Fin (m i)) ≤ 24 := fun i => by
    rw [Nat.card_fin]
    exact hm i
  exact solves_family_of_commute_mod hadj G
    (fun i => phaseA_nilpotent_by_perm hOut (G i) _ (hc i) (N i) (hN i) (f i) (hf i)) N hN
    (fun i M _ => commute_nilpotent_by_perm (G i) _ ((hc i).trans (by norm_num)) (N i) (f i)
      (hf i) M) r hr

end SectionsAAux

end CosetCSP
