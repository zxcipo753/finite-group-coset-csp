/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Examples
import CosetCSP.Proofs.OrthogonalGroups
import CosetCSP.Proofs.PGroupOverPhaseB
import CosetCSP.Proofs.TerminalBlocks

/-!
# Theorem 5.2(3): no obstruction in `ΓSp(16, q)` and `ΓO⁻(16, q)`

Suppose a subquotient `H / N` violates factor-commutativity. A smallest subgroup of `H` mapping
onto its derived limit is perfect, consists of isometries, and still violates it. In dimension `16`
it acts irreducibly, so Theorem 5.2(2) gives a normal extraspecial subgroup `E` of order `2 ^ 9`
with an elementary abelian subgroup `A` of order `2 ^ 5`. A common eigenvector of `A` and its
images under coset representatives of `A` in `E` form an orthogonal basis on which the form has a
constant value. This is impossible for an alternating form, and for a quadratic form it produces a
totally singular subspace of dimension `8`.
-/

namespace CosetCSP

namespace ImmunityAux

open QuadraticMap OrthoAux FactorAux PhaseAAux LiftAux
open scoped commutatorElement Matrix IsMulCommutative

/-- The statement of Theorem 5.2(2). -/
def Statement522 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d ≤ 19 →
    ∀ (L : Subgroup (Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure (ZMod p)))) [Finite L],
    (∀ W : Submodule (AlgebraicClosure (ZMod p)) (Fin d → AlgebraicClosure (ZMod p)),
      (∀ g ∈ L, ∀ w ∈ W, Matrix.mulVec
        (g : Matrix (Fin d) (Fin d) (AlgebraicClosure (ZMod p))) w ∈ W) → W = ⊥ ∨ W = ⊤) →
    commutator L = ⊤ → pCore p L = ⊥ → ¬ FactorCommutativity L ⊥ →
    p ≠ 2 ∧ d = 16 ∧ ∃ (E : Subgroup L) (_ : E.Normal),
      Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧
      commutator E = Subgroup.center E ∧ (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
      (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        Nat.card A = 2 ^ 5) ∧
      E ⊓ Subgroup.center L = (Subgroup.center E).map E.subtype ∧
      Nonempty (L ⧸ (E ⊔ Subgroup.center L) ≃* A5 × A5)

/-! ## Factors under derived limits and perfect covers -/

/-- The factors of a group are factors of its derived limit, with the same perfect lifts. -/
theorem factor_of_derived (G : Type) [Group G] [Finite G] (i : Factors G) :
    ∃ j : Factors (derivedLimit G), (FactorAux.lift j).map (derivedLimit G).subtype =
      FactorAux.lift i := by
  set D : Subgroup G := derivedLimit G with hD
  have hRD : solvRadical D = (solvRadical G).subgroupOf D := by
    refine le_antisymm ?_ ?_
    · have hn : ((solvRadical D).map D.subtype).Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        let c : D ≃* D := MulAut.conjNormal g
        have hc := solvRadical_map_le c.toMonoidHom c.surjective
        exact ⟨c y, hc ⟨y, hy, rfl⟩, MulAut.conjNormal_apply g y⟩
      have hs : Group.IsSolvable ((solvRadical D).map D.subtype) := by
        have := (text_solvRadical_proved D).1
        exact Group.isSolvable_of_surjective
          (D.subtype.subgroupMap_surjective (solvRadical D))
      intro y hy
      exact (text_solvRadical_proved G).2 _ hn hs ⟨y, hy, rfl⟩
    · have := (text_solvRadical_proved G).1
      have hs : Group.IsSolvable ((solvRadical G).subgroupOf D) := by
        let f : (solvRadical G).subgroupOf D →* solvRadical G :=
          (D.subtype.comp (Subgroup.subtype _)).codRestrict _ fun x => x.2
        have hf : Function.Injective f := fun x y e =>
          Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
        exact Group.isSolvable_of_isSolvable_injective hf
      exact (text_solvRadical_proved D).2 _ inferInstance hs
  have hle : solvRadical D ≤ (solvRadical G).comap D.subtype := hRD.le
  let ψ : D ⧸ solvRadical D →* G ⧸ solvRadical G :=
    QuotientGroup.map (solvRadical D) (solvRadical G) D.subtype hle
  have hψ : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical D) x
    refine (QuotientGroup.eq_one_iff d).mpr ?_
    rw [hRD]
    exact (QuotientGroup.eq_one_iff (d : G)).mp hx
  have hQ0 := solvRadical_quotient_eq_bot G
  have hrange : ψ.range = derivedLimit (G ⧸ solvRadical G) := by
    have h1 : ψ.range = D.map (rad G) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical D) x
        exact ⟨d, d.2, rfl⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact ⟨QuotientGroup.mk' (solvRadical D) ⟨d, hd⟩, rfl⟩
    rw [h1, hD, LiftAux.map_derivedLimit (rad G) (QuotientGroup.mk'_surjective _)]
  have hsocD : socle (G ⧸ solvRadical G) ≤ ψ.range := by
    rw [hrange]
    exact perfect_le_derivedLimit socle_perfect
  have hEle : i.1 ≤ ψ.range := i.2.1.trans hsocD
  -- minimal normal subgroups of the image lie in the socle
  have hsocle : ∀ x ∈ socle (D ⧸ solvRadical D), ψ x ∈ socle (G ⧸ solvRadical G) := by
    have : socle (D ⧸ solvRadical D) ≤ (socle (G ⧸ solvRadical G)).comap ψ := by
      refine iSup_le fun ⟨M, hM⟩ => ?_
      obtain ⟨hMn, hM0, hMmin⟩ := hM
      have hmeet : M ⊓ (socle (G ⧸ solvRadical G)).comap ψ ≠ ⊥ := by
        intro h0
        refine hM0 ((Subgroup.eq_bot_iff_forall M).mpr fun m hm => hψ ?_)
        rw [map_one]
        refine SocleStructureAux.eq_one_of_centralizes hQ0 (ψ m) fun s hs => ?_
        obtain ⟨y, rfl⟩ := hsocD hs
        have hn : ((socle (G ⧸ solvRadical G)).comap ψ).Normal := inferInstance
        have hc := Subgroup.commute_of_normal_of_disjoint M _ hMn hn (disjoint_iff.mpr h0)
          m y hm hs
        rw [← map_mul, ← map_mul, hc.eq]
      have : M.Normal := hMn
      rcases hMmin (M ⊓ (socle (G ⧸ solvRadical G)).comap ψ) inferInstance inf_le_left with
        h | h
      · exact absurd h hmeet
      · exact h.ge.trans inf_le_right
    exact fun x hx => this hx
  -- the factor, seen in the quotient of the derived limit
  set E' : Subgroup (D ⧸ solvRadical D) := i.1.comap ψ with hE'
  have hmapE : E'.map ψ = i.1 := Subgroup.map_comap_eq_self hEle
  have hE'simple : IsSimpleGroup E' := by
    have := i.2.2.2
    let e : E' ≃* i.1 :=
      (E'.equivMapOfInjective ψ hψ).trans (MulEquiv.subgroupCongr hmapE)
    exact e.isSimpleGroup
  have hE'soc : E' ≤ socle (D ⧸ solvRadical D) := by
    set W : Subgroup (D ⧸ solvRadical D) := Subgroup.normalClosure (E' : Set _) with hW
    have hE'ne : E' ≠ ⊥ := by
      intro h0
      refine factor_ne_bot i ?_
      rw [← hmapE, h0, Subgroup.map_bot]
    have hWne : W ≠ ⊥ := fun h0 =>
      hE'ne (le_bot_iff.mp (h0 ▸ Subgroup.le_normalClosure))
    obtain ⟨M, hMn, hMle, hM0, hMmin⟩ :
        ∃ M : Subgroup (D ⧸ solvRadical D), M.Normal ∧ M ≤ W ∧ M ≠ ⊥ ∧
          ∀ M' : Subgroup (D ⧸ solvRadical D), M'.Normal → M' ≤ M → M' = ⊥ ∨ M' = M := by
      have hne : {M : Subgroup (D ⧸ solvRadical D) | M.Normal ∧ M ≤ W ∧ M ≠ ⊥}.Nonempty :=
        ⟨W, Subgroup.normalClosure_normal, le_rfl, hWne⟩
      obtain ⟨M, ⟨h1, h2, h3⟩, hmin⟩ := wellFounded_lt.has_min _ hne
      refine ⟨M, h1, h2, h3, fun M' hn hle' => ?_⟩
      by_cases h0 : M' = ⊥
      · exact Or.inl h0
      · exact Or.inr (eq_of_le_of_not_lt hle' fun hlt =>
          hmin M' ⟨hn, hle'.trans h2, h0⟩ hlt)
    have hMsoc : M ≤ socle (D ⧸ solvRadical D) :=
      le_iSup (fun N : {N : Subgroup (D ⧸ solvRadical D) // IsMinimalNormal N} => N.1)
        ⟨M, hMn, hM0, hMmin⟩
    -- `M` contains a conjugate of `E'`
    have hgoal : E' ≤ M := by
      have hnormS : ∀ s ∈ socle (G ⧸ solvRadical G), ∀ x ∈ M.map ψ,
          s * x * s⁻¹ ∈ M.map ψ := by
        intro s hs x hx
        obtain ⟨y, rfl⟩ := hsocD hs
        obtain ⟨m, hm, rfl⟩ := hx
        exact ⟨y * m * y⁻¹, hMn.conj_mem m hm y, by simp⟩
      obtain ⟨F, hF, hFM⟩ : ∃ F ∈ socleFactors (G ⧸ solvRadical G), F ≤ M.map ψ := by
        obtain ⟨m, hm, hm1⟩ : ∃ m ∈ M, m ≠ 1 := (M.bot_or_exists_ne_one).resolve_left hM0
        have hψm : ψ m ∈ socle (G ⧸ solvRadical G) := hsocle m (hMsoc hm)
        have : ∃ F ∈ socleFactors (G ⧸ solvRadical G), ∃ f ∈ F, ψ m * f ≠ f * ψ m := by
          by_contra hc
          push Not at hc
          refine hm1 (hψ ?_)
          rw [map_one]
          refine SocleStructureAux.eq_one_of_centralizes hQ0 (ψ m) fun s hs => ?_
          have : socle (G ⧸ solvRadical G) ≤ Subgroup.centralizer {ψ m} := by
            rw [socle_eq_iSup]
            refine iSup_le fun l => ?_
            have hl : (FactorAux.lift l).map (rad G) = l.1 := map_lift l
            intro f hf
            refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
            rw [Set.mem_singleton_iff.mp hh]
            exact hc l.1 l.2 f hf
          exact (Subgroup.mem_centralizer_iff.mp (this hs) _ rfl).symm
        obtain ⟨F, hF, f, hf, hne⟩ := this
        refine ⟨F, hF, ?_⟩
        have hcommF : ψ m * f * (ψ m)⁻¹ * f⁻¹ ∈ F :=
          mul_mem (hF.2.1 _ hψm f hf) (inv_mem hf)
        have hcommM : ψ m * f * (ψ m)⁻¹ * f⁻¹ ∈ M.map ψ := by
          have h1 := hnormS f (hF.1 hf) (ψ m)⁻¹ (inv_mem ⟨m, hm, rfl⟩)
          have h2 : ψ m * (f * (ψ m)⁻¹ * f⁻¹) ∈ M.map ψ := mul_mem ⟨m, hm, rfl⟩ h1
          simpa [mul_assoc] using h2
        have hKn : ((M.map ψ).subgroupOf F).Normal :=
          ⟨fun x hx g => hnormS g.1 (hF.1 g.2) _ hx⟩
        have := hF.2.2
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((M.map ψ).subgroupOf F) with h | h
        · have h1 : (⟨_, hcommF⟩ : F) ∈ (M.map ψ).subgroupOf F := hcommM
          rw [h, Subgroup.mem_bot] at h1
          have h2 : ψ m * f * (ψ m)⁻¹ * f⁻¹ = 1 := congrArg Subtype.val h1
          rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
          exact absurd h2 hne
        · intro x hx
          have : (⟨x, hx⟩ : F) ∈ (M.map ψ).subgroupOf F := h ▸ Subgroup.mem_top _
          exact this
      obtain ⟨g, hg⟩ : ∃ g : D ⧸ solvRadical D,
          F = i.1.map (MulAut.conj (ψ g)).toMonoidHom := by
        by_contra hc
        push Not at hc
        have hcen : W ≤ (Subgroup.centralizer (F : Set (G ⧸ solvRadical G))).comap ψ := by
          refine (Subgroup.closure_le _).mpr fun c hcc => ?_
          obtain ⟨e, he, hec⟩ := Group.mem_conjugatesOfSet_iff.mp hcc
          obtain ⟨g, hg⟩ := isConj_iff.mp hec
          have hF' := SocleStructureAux.conj_mem_factors (ψ g) i.2
          have hcF' : ψ c ∈ i.1.map (MulAut.conj (ψ g)).toMonoidHom :=
            ⟨ψ e, he, by rw [← hg]; simp⟩
          refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
          have hne : (⟨F, hF⟩ : socleFactors (G ⧸ solvRadical G)) ≠ ⟨_, hF'⟩ :=
            fun e' => hc g (congrArg Subtype.val e')
          have h := SocleStructureAux.part_commute hQ0 hne ⟨y, hF.1 hy⟩ ⟨ψ c, hF'.1 hcF'⟩
            hy hcF'
          exact congrArg Subtype.val h.eq
        refine SocleStructureAux.factor_nonab hQ0 hF fun a ha b hb => ?_
        obtain ⟨m, hm, hmb⟩ := hFM hb
        have h := hcen (hMle hm)
        rw [Subgroup.mem_comap, hmb] at h
        exact Subgroup.mem_centralizer_iff.mp h a ha
      intro e he
      have h1 : ψ (g * e * g⁻¹) ∈ M.map ψ := hFM (hg ▸ ⟨ψ e, he, by simp⟩)
      have h2 : g * e * g⁻¹ ∈ M := (Subgroup.mem_map_iff_mem hψ).mp h1
      have := hMn.conj_mem _ h2 g⁻¹
      simpa [mul_assoc] using this
    exact hgoal.trans hMsoc
  have hE'norm : ∀ g ∈ socle (D ⧸ solvRadical D), ∀ e ∈ E', g * e * g⁻¹ ∈ E' := by
    intro g hg e he
    change ψ (g * e * g⁻¹) ∈ i.1
    rw [map_mul, map_mul, map_inv]
    exact i.2.2.1 _ (hsocle g hg) _ he
  let j : Factors D := ⟨E', hE'soc, hE'norm, hE'simple⟩
  refine ⟨j, le_antisymm ?_ ?_⟩
  · refine le_lift (map_perfect (lift_perfect j) _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : rad D x ∈ E' := lift_le_comap j hx
    exact h1
  · have hiD : FactorAux.lift i ≤ D := perfect_le_derivedLimit (lift_perfect i)
    have hsub : (FactorAux.lift i).subgroupOf D ≤ FactorAux.lift j := by
      refine le_lift (PermBoundAux.perfect_type (lift_perfect i) |> fun _ => ?_) ?_
      · refine Subgroup.map_injective D.subtype_injective ?_
        rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hiD, lift_perfect]
      · intro x hx
        change ψ (rad D x) ∈ i.1
        exact lift_le_comap i hx
    intro x hx
    exact ⟨⟨x, hiD hx⟩, hsub hx, rfl⟩

/-- Along a surjective homomorphism with solvable kernel every factor of the target comes from a
factor of the source, with matching perfect lifts. -/
theorem factor_of_surjective {M S : Type} [Group M] [Finite M] [Group S] [Finite S] (f : M →* S)
    (hf : Function.Surjective f) [Group.IsSolvable f.ker] (i : Factors S) :
    ∃ j : Factors M, (FactorAux.lift j).map f = FactorAux.lift i := by
  have hrad : solvRadical M = (solvRadical S).comap f := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mp (solvRadical_map_le f hf)) ?_
    have hs : Group.IsSolvable ((solvRadical S).comap f) := by
      have := (text_solvRadical_proved S).1
      let g : (solvRadical S).comap f →* solvRadical S :=
        (f.comp (Subgroup.subtype _)).codRestrict _ fun x => x.2
      have hle : f.ker ≤ (solvRadical S).comap f := fun x hx => by
        rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
        exact one_mem _
      refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle) g fun x hx => ?_
      have h1 : f x.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      exact ⟨⟨x.1, h1⟩, rfl⟩
    exact (text_solvRadical_proved M).2 _ inferInstance hs
  let fb : M ⧸ solvRadical M →* S ⧸ solvRadical S :=
    QuotientGroup.map (solvRadical M) (solvRadical S) f hrad.le
  have hinj : Function.Injective fb := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical M) x
    refine (QuotientGroup.eq_one_iff m).mpr ?_
    rw [hrad]
    exact (QuotientGroup.eq_one_iff (f m)).mp hx
  have hsurj : Function.Surjective fb := by
    intro y
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (solvRadical S) y
    obtain ⟨m, rfl⟩ := hf s
    exact ⟨QuotientGroup.mk' _ m, rfl⟩
  let e := MulEquiv.ofBijective fb ⟨hinj, hsurj⟩
  let j : Factors M := ⟨i.1.map e.symm.toMonoidHom, PGroupAux.socleFactors_map e.symm i.2⟩
  have hcomap : j.1.comap (rad M) = (i.1.comap (rad S)).comap f := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = e (rad M x) := by
        rw [← hyx]
        exact (e.apply_symm_apply y).symm
      change e (rad M x) ∈ i.1
      rwa [← this]
    · intro hx
      exact ⟨e (rad M x), hx, e.symm_apply_apply _⟩
  refine ⟨j, le_antisymm ?_ ?_⟩
  · refine le_lift (map_perfect (lift_perfect j) _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : x ∈ j.1.comap (rad M) := lift_le_comap j hx
    rw [hcomap] at h1
    exact h1
  · have hAB : ∀ a ∈ j.1.comap (rad M), f a ∈ i.1.comap (rad S) := fun a ha => by
      rw [hcomap] at ha
      exact ha
    let g : j.1.comap (rad M) →* i.1.comap (rad S) :=
      (f.comp (Subgroup.subtype _)).codRestrict _ fun a => hAB a a.2
    have hg : Function.Surjective g := by
      rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨⟨a, by rw [hcomap]; exact hb⟩, rfl⟩
    have h := PGroupAux.derivedLimit_map_eq g hg
    rintro _ ⟨b, hb, rfl⟩
    rw [← h] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩

section Cores

variable (p : ℕ) [Fact p.Prime]

theorem pCore_map_le {M S : Type} [Group M] [Finite M] [Group S] (f : M →* S)
    (hf : Function.Surjective f) : (pCore p M).map f ≤ pCore p S :=
  CosetCSP.le_core p _ ((BlockAux.pCore_normal' p).map f hf)
    ((BlockAux.pCore_isPGroup p).map f)

theorem pCore_subtype_le {Q : Type} [Group Q] [Finite Q] (D : Subgroup Q) [D.Normal] :
    (pCore p D).map D.subtype ≤ pCore p Q := by
  refine CosetCSP.le_core p _ ⟨fun x hx g => ?_⟩ ((BlockAux.pCore_isPGroup p).map _)
  obtain ⟨y, hy, rfl⟩ := hx
  let c : D ≃* D := MulAut.conjNormal g
  exact ⟨c y, BlockAux.map_pCore_le p c ⟨y, hy, rfl⟩, MulAut.conjNormal_apply g y⟩

/-- Factor-commutativity modulo `O_p` is invariant under isomorphisms. -/
theorem factorCommutativity_of_equiv {M S : Type} [Group M] [Finite M] [Group S] [Finite S]
    (e : M ≃* S) (h : FactorCommutativity M (pCore p M)) :
    FactorCommutativity S (pCore p S) := by
  intro E hE E' hE' hne
  have : Group.IsSolvable e.toMonoidHom.ker := by
    have h0 : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr e.injective
    rw [h0]
    infer_instance
  obtain ⟨j, hj⟩ := factor_of_surjective e.toMonoidHom e.surjective ⟨E, hE⟩
  obtain ⟨j', hj'⟩ := factor_of_surjective e.toMonoidHom e.surjective ⟨E', hE'⟩
  have hjj : j ≠ j' := by
    intro h0
    apply hne
    have h1 : FactorAux.lift (⟨E, hE⟩ : Factors S) = FactorAux.lift ⟨E', hE'⟩ := by
      rw [← hj, ← hj', h0]
    have h2 := congrArg (Subgroup.map (rad S)) h1
    rwa [map_lift, map_lift] at h2
  have h1 := Subgroup.map_mono (f := e.toMonoidHom) (h j.1 j.2 j'.1 j'.2
    fun h0 => hjj (Subtype.ext h0))
  rw [Subgroup.map_commutator] at h1
  change ⁅(FactorAux.lift j).map e.toMonoidHom, (FactorAux.lift j').map e.toMonoidHom⁆ ≤ _ at h1
  rw [hj, hj'] at h1
  exact h1.trans (pCore_map_le p _ e.surjective)

/-- A factor-commutative group is isomorphic to no group which violates factor-commutativity. -/
theorem no_violating_iso {Q : Type} [Group Q] [Finite Q]
    (h : FactorCommutativity Q (pCore p Q)) (L : Type) [Group L] [Finite L]
    (hL : ¬ FactorCommutativity L (pCore p L)) : ¬ Nonempty (Q ≃* L) :=
  fun ⟨e⟩ => hL (factorCommutativity_of_equiv p e h)

end Cores

/-- A smallest subgroup mapping onto a perfect group is perfect and has solvable kernel. -/
theorem exists_perfect_cover {H S : Type} [Group H] [Finite H] [Group S] [Finite S]
    (π : H →* S) (hπ : Function.Surjective π) (hS : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤) :
    ∃ M : Subgroup H, ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ ∧
      Function.Surjective (π.comp M.subtype) ∧ Group.IsSolvable (π.comp M.subtype).ker := by
  have hne : {M : Subgroup H | M.map π = ⊤}.Nonempty :=
    ⟨⊤, Subgroup.map_top_of_surjective π hπ⟩
  obtain ⟨M, hM, hmin⟩ := wellFounded_lt.has_min _ hne
  have hsurj : Function.Surjective (π.comp M.subtype) := by
    intro s
    have : s ∈ M.map π := hM ▸ Subgroup.mem_top s
    obtain ⟨m, hm, rfl⟩ := this
    exact ⟨⟨m, hm⟩, rfl⟩
  have hperf : ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ := by
    have h1 : (derivedLimit M).map (π.comp M.subtype) = ⊤ := by
      rw [PGroupAux.derivedLimit_map_eq _ hsurj]
      exact top_le_iff.mp (perfect_le_derivedLimit hS)
    have h2 : (derivedLimit M).map M.subtype ∈ {M : Subgroup H | M.map π = ⊤} := by
      change ((derivedLimit M).map M.subtype).map π = ⊤
      rw [Subgroup.map_map]
      exact h1
    have h3 : derivedLimit M = ⊤ := by
      have hle : (derivedLimit M).map M.subtype ≤ M := Subgroup.map_subtype_le _
      have heq : (derivedLimit M).map M.subtype = M :=
        eq_of_le_of_not_lt hle (hmin _ h2)
      refine Subgroup.map_injective M.subtype_injective ?_
      rw [heq, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have := derivedLimit_perfect M
    rwa [h3] at this
  refine ⟨M, hperf, hsurj, ?_⟩
  have hfrat : (π.comp M.subtype).ker ≤ frattini M := by
    refine le_iInf fun X => le_iInf fun hX => ?_
    by_contra hnle
    have htop : X ⊔ (π.comp M.subtype).ker = ⊤ :=
      hX.2 _ (left_lt_sup.mpr hnle)
    have h1 : X.map (π.comp M.subtype) = ⊤ := by
      have := congrArg (Subgroup.map (π.comp M.subtype)) htop
      rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr le_rfl, sup_bot_eq,
        Subgroup.map_top_of_surjective _ hsurj] at this
      exact this
    have h2 : X.map M.subtype ∈ {M : Subgroup H | M.map π = ⊤} := by
      change (X.map M.subtype).map π = ⊤
      rw [Subgroup.map_map]
      exact h1
    refine hmin _ h2 (lt_of_le_of_ne (Subgroup.map_subtype_le _) fun h0 => hX.1 ?_)
    refine Subgroup.map_injective M.subtype_injective ?_
    rw [h0, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have := frattini_nilpotent (G := M)
  have : Group.IsSolvable (frattini M) := inferInstance
  exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hfrat)
    (Subgroup.inclusion_injective hfrat)

/-- In an extraspecial group of order `2 ^ 9` with an elementary abelian subgroup `A` of order
`2 ^ 5`, the centre lies in `A` and `A` is its own centralizer. -/
theorem centralizer_eq {E : Type} [Group E] [Finite E] (hcard : Nat.card E = 2 ^ 9)
    (hZ : Nat.card (Subgroup.center E) = 2) (hcomm : commutator E = Subgroup.center E)
    (hsq : ∀ x : E, x ^ 2 ∈ Subgroup.center E) (A : Subgroup E)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hAcard : Nat.card A = 2 ^ 5) :
    Subgroup.center E ≤ A ∧ Subgroup.centralizer (A : Set E) = A := by
  have hcm : ∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center E := fun x y => by
    rw [← hcomm, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  obtain ⟨zz, hzz⟩ : ∃ χ : Subgroup.center E →* ℂˣ, Function.Injective χ := by
    classical
    obtain ⟨z, hz1, huniv⟩ : ∃ z : Subgroup.center E, z ≠ 1 ∧ ∀ c, c = 1 ∨ c = z := by
      obtain ⟨x, y, hxy, h⟩ := Nat.card_eq_two_iff.mp hZ
      have hmem : ∀ c : Subgroup.center E, c = x ∨ c = y := fun c => by
        have : c ∈ ({x, y} : Set (Subgroup.center E)) := h ▸ Set.mem_univ c
        simpa using this
      rcases hmem 1 with h1 | h1
      · refine ⟨y, fun e => hxy (h1.symm.trans e.symm), fun c => ?_⟩
        rw [h1]
        exact hmem c
      · refine ⟨x, fun e => hxy (e.trans h1), fun c => ?_⟩
        rw [h1]
        exact (hmem c).symm
    have hzz : z * z = 1 := by
      rcases huniv (z * z) with h | h
      · exact h
      · exact absurd (mul_eq_left.mp h) hz1
    let χ : Subgroup.center E →* ℂˣ :=
      MonoidHom.mk' (fun c => if c = 1 then 1 else -1) fun a b => by
        have hneg : (-1 : ℂˣ) * -1 = 1 := by
          rw [neg_mul_neg, one_mul]
        rcases huniv a with rfl | rfl <;> rcases huniv b with h | h <;>
          simp [h, hz1, hzz, hneg]
    refine ⟨χ, (MonoidHom.ker_eq_bot_iff χ).mp ((Subgroup.eq_bot_iff_forall _).mpr
      fun c hc => ?_)⟩
    by_contra h1
    have : χ c = -1 := if_neg h1
    rw [MonoidHom.mem_ker.mp hc] at this
    have h2 := congrArg Units.val this
    norm_num at h2
  have hbound : ∀ A' : Subgroup E, (∀ a ∈ A', ∀ b ∈ A', a * b = b * a) →
      Subgroup.center E ≤ A' →
      Nat.card A' * Nat.card (Subgroup.centralizer (A' : Set E)) ≤ 2 ^ 10 := by
    intro A' hA' hZA
    set C := Subgroup.centralizer (A' : Set E) with hC
    have hZC : Subgroup.center E ≤ C := fun c hc a _ =>
      Subgroup.mem_center_iff.mp hc a
    have hCn : C.Normal := ⟨fun c hc g => by
      have h1 := hZC (hcm g c)
      have : g * c * g⁻¹ = (g * c * g⁻¹ * c⁻¹) * c := by group
      rw [this]
      exact mul_mem h1 hc⟩
    let comm : CommGroup (E ⧸ C) :=
      { (inferInstance : Group (E ⧸ C)) with
        mul_comm := fun x y => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective C x
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective C y
          rw [← map_mul, ← map_mul]
          refine QuotientGroup.eq.mpr ?_
          have : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
          rw [this]
          exact hZC (hcm _ _) }
    let br : ∀ a : A', E →* Subgroup.center E := fun a =>
      MonoidHom.mk' (fun x => ⟨x * a.1 * x⁻¹ * a.1⁻¹, hcm x a.1⟩) fun x y => by
        refine Subtype.ext ?_
        change x * y * a.1 * (x * y)⁻¹ * a.1⁻¹ =
          (x * a.1 * x⁻¹ * a.1⁻¹) * (y * a.1 * y⁻¹ * a.1⁻¹)
        have h1 := Subgroup.mem_center_iff.mp (hcm y a.1) x
        calc x * y * a.1 * (x * y)⁻¹ * a.1⁻¹
            = (x * (y * a.1 * y⁻¹ * a.1⁻¹)) * a.1 * x⁻¹ * a.1⁻¹ := by group
          _ = (y * a.1 * y⁻¹ * a.1⁻¹) * (x * a.1 * x⁻¹ * a.1⁻¹) := by
              rw [h1]
              group
          _ = (x * a.1 * x⁻¹ * a.1⁻¹) * (y * a.1 * y⁻¹ * a.1⁻¹) :=
              (Subgroup.mem_center_iff.mp (hcm y a.1) _).symm
    have hbrC : ∀ a : A', C ≤ (br a).ker := fun a c hc => by
      refine MonoidHom.mem_ker.mpr (Subtype.ext ?_)
      change c * a.1 * c⁻¹ * a.1⁻¹ = 1
      rw [← hc a.1 a.2]
      group
    let Φ : A' →* (E ⧸ C →* Subgroup.center E) :=
      MonoidHom.mk' (fun a => QuotientGroup.lift C (br a) (hbrC a)) fun a b => by
        refine QuotientGroup.monoidHom_ext C (MonoidHom.ext fun x => Subtype.ext ?_)
        change x * (a.1 * b.1) * x⁻¹ * (a.1 * b.1)⁻¹ =
          (x * a.1 * x⁻¹ * a.1⁻¹) * (x * b.1 * x⁻¹ * b.1⁻¹)
        have h1 := Subgroup.mem_center_iff.mp (hcm x b.1) a.1
        calc x * (a.1 * b.1) * x⁻¹ * (a.1 * b.1)⁻¹
            = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹ * b.1⁻¹) * a.1⁻¹ := by group
          _ = (x * a.1 * x⁻¹ * a.1⁻¹) * (a.1 * (x * b.1 * x⁻¹ * b.1⁻¹)) * a.1⁻¹ := by group
          _ = (x * a.1 * x⁻¹ * a.1⁻¹) * (x * b.1 * x⁻¹ * b.1⁻¹) := by
              rw [h1]
              group
    have hker : Nat.card Φ.ker ≤ 2 := by
      have hmem : ∀ a : Φ.ker, (a.1 : E) ∈ Subgroup.center E := by
        intro a
        refine Subgroup.mem_center_iff.mpr fun x => ?_
        have h1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp a.2) (QuotientGroup.mk' C x)
        have h2 : x * (a.1 : E) * x⁻¹ * (a.1 : E)⁻¹ = 1 := congrArg Subtype.val h1
        rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      refine le_trans (Nat.card_le_card_of_injective
        (fun a : Φ.ker => (⟨_, hmem a⟩ : Subgroup.center E)) fun x y e => ?_) hZ.le
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
    have hhom : Nat.card (E ⧸ C →* Subgroup.center E) ≤ Nat.card (E ⧸ C) := by
      have h1 := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (E ⧸ C) ℂ
      rw [← h1]
      have : Finite (E ⧸ C →* ℂˣ) := Nat.finite_of_card_ne_zero (by
        rw [h1]
        exact Nat.card_pos.ne')
      exact Nat.card_le_card_of_injective (fun g => zz.comp g) fun x y e =>
        MonoidHom.ext fun t => hzz (DFunLike.congr_fun e t)
    have h1 : Nat.card A' ≤ 2 * Nat.card (E ⧸ C) := by
      have h2 := Subgroup.card_mul_index Φ.ker
      rw [Subgroup.index_ker] at h2
      have : Finite (E ⧸ C →* Subgroup.center E) :=
        Finite.of_injective (fun g => (g : E ⧸ C → Subgroup.center E)) DFunLike.coe_injective
      have h3 : Nat.card Φ.range ≤ Nat.card (E ⧸ C) :=
        (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hhom
      rw [← h2]
      exact Nat.mul_le_mul hker h3
    have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    calc Nat.card A' * Nat.card C ≤ 2 * Nat.card (E ⧸ C) * Nat.card C :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ 10 := by
          rw [mul_assoc, ← h4, hcard]
          norm_num
  have hle_cen : ∀ A' : Subgroup E, (∀ a ∈ A', ∀ b ∈ A', a * b = b * a) →
      A' ≤ Subgroup.centralizer (A' : Set E) := fun A' h a ha b hb => h b hb a ha
  have hZA : Subgroup.center E ≤ A := by
    by_contra hnot
    set A' := A ⊔ Subgroup.center E with hA'
    have hab : ∀ a ∈ A', ∀ b ∈ A', a * b = b * a := by
      have h1 : A' ≤ Subgroup.centralizer (A' : Set E) := by
        have h2 : A ≤ Subgroup.centralizer (A' : Set E) := by
          intro a ha b hb
          have : A' ≤ Subgroup.centralizer ({a} : Set E) := by
            refine sup_le (fun c hc x hx => ?_) fun c hc x _ => ?_
            · rw [Set.mem_singleton_iff.mp hx]
              exact hAc a ha c hc
            · exact Subgroup.mem_center_iff.mp hc x
          exact (this hb a rfl).symm
        exact sup_le h2 fun c hc b _ => Subgroup.mem_center_iff.mp hc b
      exact fun a ha b hb => (h1 ha b hb).symm
    have h1 := hbound A' hab le_sup_right
    have hlt : A < A' := lt_of_le_of_ne le_sup_left fun h => hnot (h ▸ le_sup_right)
    have h2 : 2 ^ 6 ≤ Nat.card A' := by
      have h3 : Nat.card A ∣ Nat.card A' := Subgroup.card_dvd_of_le hlt.le
      have h4 : Nat.card A' ∣ 2 ^ 9 := hcard ▸ Subgroup.card_subgroup_dvd_card A'
      obtain ⟨m, hm, hm'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h4
      have h5 : Nat.card A ≠ Nat.card A' := fun e =>
        hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le e.ge)
      rw [hm', hAcard] at h3 h5
      have h6 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h3
      rw [hm']
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rcases h6.lt_or_eq with h | h
      · exact h
      · exact absurd (congrArg (2 ^ ·) h) h5
    have h3 := Subgroup.card_le_of_le (hle_cen A' hab)
    have : 2 ^ 6 * 2 ^ 6 ≤ 2 ^ 10 :=
      (Nat.mul_le_mul h2 (h2.trans h3)).trans h1
    norm_num at this
  refine ⟨hZA, (Subgroup.eq_of_le_of_card_ge (hle_cen A hAc) ?_).symm⟩
  have h1 := hbound A hAc hZA
  rw [hAcard] at h1 ⊢
  omega

/-- A common eigenbasis for the extraspecial group: sixteen images of a common eigenvector of `A`
are linearly independent and pairwise orthogonal. -/
theorem exists_eigenbasis {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {M : Type} [Group M]
    (τ : Representation F M (Fin 16 → F)) (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : ∀ m x y, B (τ m x) (τ m y) = B x y) {E : Type} [Group E] [Finite E] (inc : E →* M)
    (hcard : Nat.card E = 2 ^ 9) (hZ : Nat.card (Subgroup.center E) = 2)
    (hcomm : commutator E = Subgroup.center E) (hsq : ∀ x : E, x ^ 2 ∈ Subgroup.center E)
    (A : Subgroup E) (hA2 : ∀ a ∈ A, a ^ 2 = 1) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAcard : Nat.card A = 2 ^ 5) (z : E) (hz : z ∈ Subgroup.center E) (hz1 : z ≠ 1)
    (hτz : τ (inc z) = -1) :
    ∃ v : Fin 16 → F, ∃ g : Fin 16 → M, LinearIndependent F (fun q => τ (g q) v) ∧
      ∀ q q', q ≠ q' → B (τ (g q) v) (τ (g q') v) = 0 := by
  classical
  obtain ⟨hZA, hCA⟩ := centralizer_eq hcard hZ hcomm hsq A hAc hAcard
  have hcm : ∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center E := fun x y => by
    rw [← hcomm, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hcenter : ∀ c ∈ Subgroup.center E, c = 1 ∨ c = z := by
    intro c hc
    by_contra hno
    rw [not_or] at hno
    have : 3 ≤ Nat.card (Subgroup.center E) := by
      have hinj : Function.Injective (![⟨1, one_mem _⟩, ⟨z, hz⟩, ⟨c, hc⟩] :
          Fin 3 → Subgroup.center E) := by
        intro i j hij
        have h := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact absurd h (by simpa using hz1)
          | exact absurd h.symm (by simpa using hz1)
          | exact absurd h (by simpa using Ne.symm hno.1)
          | exact absurd h.symm (by simpa using Ne.symm hno.1)
          | exact absurd h (by simpa using Ne.symm hno.2)
          | exact absurd h.symm (by simpa using Ne.symm hno.2)
      simpa using Nat.card_le_card_of_injective _ hinj
    omega
  have : Nontrivial (Fin 16 → F) := inferInstance
  let act : A → Module.End F (Fin 16 → F) := fun a => τ (inc a.1)
  have hactmul : ∀ a b : A, act (a * b) = act a * act b := fun a b => by
    change τ (inc ((a.1 : E) * b.1)) = τ (inc a.1) * τ (inc b.1)
    rw [map_mul, map_mul]
  obtain ⟨W, -, hW0, hWinv, hWmin⟩ := TensorBoundAux.exists_minimal (Set.range act) ⊤
    top_ne_bot fun _ _ _ _ => trivial
  have hscalar : ∀ a : A, ∃ c : F, c * c = 1 ∧ ∀ w ∈ W, act a w = c • w := by
    intro a
    have hinvol : ∀ w, act a (act a w) = w := by
      intro w
      have h1 : act a * act a = 1 := by
        rw [← hactmul]
        change τ (inc ((a.1 : E) * a.1)) = 1
        rw [← pow_two, hA2 a.1 a.2, map_one, map_one]
      exact LinearMap.congr_fun h1 w
    by_cases hneg : ∀ w ∈ W, act a w = -w
    · exact ⟨-1, by ring, fun w hw => by rw [hneg w hw, neg_one_smul]⟩
    push Not at hneg
    obtain ⟨w, hw, hne⟩ := hneg
    let P : Submodule F (Fin 16 → F) := W ⊓ LinearMap.eqLocus (act a) LinearMap.id
    have hPinv : TensorBoundAux.Invariant (Set.range act) P := by
      rintro _ ⟨b, rfl⟩ x ⟨hx, hxa⟩
      refine ⟨hWinv _ ⟨b, rfl⟩ x hx, ?_⟩
      have hab : act a * act b = act b * act a := by
        rw [← hactmul, ← hactmul]
        exact congrArg act (Subtype.ext (hAc a.1 a.2 b.1 b.2))
      change act a (act b x) = act b x
      rw [← Module.End.mul_apply, hab, Module.End.mul_apply]
      exact congrArg (act b) hxa
    have hP0 : P ≠ ⊥ := by
      refine (Submodule.ne_bot_iff P).mpr ⟨act a w + w, ⟨add_mem (hWinv _ ⟨a, rfl⟩ w hw) hw,
        ?_⟩, fun h => hne (eq_neg_of_add_eq_zero_left h)⟩
      change act a (act a w + w) = act a w + w
      rw [map_add, hinvol, add_comm]
    rcases hWmin P inf_le_left hPinv with h | h
    · exact absurd h hP0
    · refine ⟨1, by ring, fun x hx => ?_⟩
      have : x ∈ P := h.symm ▸ hx
      rw [one_smul]
      exact this.2
  choose χ hχsq hχ using hscalar
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
  have hχmul : ∀ a b : A, χ (a * b) = χ a * χ b := by
    intro a b
    refine smul_left_injective F hv0 ?_
    change χ (a * b) • v = (χ a * χ b) • v
    rw [← hχ (a * b) v hvW, hactmul, Module.End.mul_apply, hχ b v hvW, map_smul,
      hχ a v hvW, smul_smul, mul_comm]
  have hχ1 : χ 1 = 1 := by
    refine smul_left_injective F hv0 ?_
    change χ 1 • v = (1 : F) • v
    rw [← hχ 1 v hvW, one_smul]
    change τ (inc 1) v = v
    rw [map_one, map_one]
    rfl
  have hzA : z ∈ A := hZA hz
  have hχz : χ ⟨z, hzA⟩ = -1 := by
    refine smul_left_injective F hv0 ?_
    change χ ⟨z, hzA⟩ • v = (-1 : F) • v
    rw [← hχ ⟨z, hzA⟩ v hvW, neg_one_smul]
    change τ (inc z) v = -v
    rw [hτz]
    rfl
  have hAn : A.Normal := ⟨fun a ha g => by
    have : g * a * g⁻¹ = (g * a * g⁻¹ * a⁻¹) * a := by group
    rw [this]
    exact mul_mem (hZA (hcm g a)) ha⟩
  have hindex : Nat.card (E ⧸ A) = 16 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hcard, hAcard] at h
    omega
  have : Fintype (E ⧸ A) := Fintype.ofFinite _
  let num : Fin 16 ≃ E ⧸ A :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hindex)).symm
  let r : Fin 16 → E := fun q => (num q).out
  have hconj : ∀ (q : Fin 16) (a : A), (r q)⁻¹ * a.1 * r q ∈ A := fun q a => by
    have := hAn.conj_mem a.1 a.2 (r q)⁻¹
    rwa [inv_inv] at this
  let θ : Fin 16 → (A →* F) := fun q =>
    { toFun := fun a => χ ⟨_, hconj q a⟩
      map_one' := by
        refine (congrArg χ (Subtype.ext ?_)).trans hχ1
        change (r q)⁻¹ * 1 * r q = 1
        group
      map_mul' := fun a b => by
        refine (congrArg χ (Subtype.ext ?_)).trans (hχmul _ _)
        change (r q)⁻¹ * (a.1 * b.1) * r q =
          ((r q)⁻¹ * a.1 * r q) * ((r q)⁻¹ * b.1 * r q)
        group }
  set b : Fin 16 → (Fin 16 → F) := fun q => τ (inc (r q)) v with hb
  have heigen : ∀ (q : Fin 16) (a : A), τ (inc a.1) (b q) = θ q a • b q := by
    intro q a
    have h1 : inc a.1 * inc (r q) = inc (r q) * inc ((r q)⁻¹ * a.1 * r q) := by
      rw [← map_mul, ← map_mul]
      congr 1
      group
    change τ (inc a.1) (τ (inc (r q)) v) = χ ⟨_, hconj q a⟩ • τ (inc (r q)) v
    rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, ← map_smul]
    exact congrArg _ (hχ ⟨_, hconj q a⟩ v hvW)
  have hθsq : ∀ q a, θ q a * θ q a = 1 := fun q a => hχsq _
  have hθinj : Function.Injective θ := by
    intro q q' h
    set hh := (r q)⁻¹ * r q' with hhh
    have hcent : hh ∈ Subgroup.centralizer (A : Set E) := by
      intro c hcA
      set a : A := ⟨r q * c * (r q)⁻¹, hAn.conj_mem c hcA (r q)⟩ with ha
      have h1 := DFunLike.congr_fun h a
      have e1 : θ q a = χ ⟨c, hcA⟩ := by
        refine congrArg χ (Subtype.ext ?_)
        change (r q)⁻¹ * (r q * c * (r q)⁻¹) * r q = c
        group
      have hmem : hh⁻¹ * c * hh ∈ A := by
        have := hAn.conj_mem c hcA hh⁻¹
        rwa [inv_inv] at this
      have e2 : θ q' a = χ ⟨_, hmem⟩ := by
        refine congrArg χ (Subtype.ext ?_)
        change (r q')⁻¹ * (r q * c * (r q)⁻¹) * r q' = hh⁻¹ * c * hh
        rw [hhh]
        group
      set d := hh⁻¹ * c * hh * c⁻¹ with hd
      have hdZ : d ∈ Subgroup.center E := by
        have := hcm hh⁻¹ c
        rwa [inv_inv] at this
      rcases hcenter d hdZ with h0 | h0
      · rw [hd, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h0
        exact h0
      · exfalso
        have e3 : (⟨_, hmem⟩ : A) = ⟨z, hzA⟩ * ⟨c, hcA⟩ := Subtype.ext (by
          change hh⁻¹ * c * hh = z * c
          rw [← h0, hd]
          group)
        rw [e1, e2, e3, hχmul, hχz, neg_one_mul] at h1
        have hne : χ ⟨c, hcA⟩ ≠ 0 := fun h0' => by
          have := hχsq ⟨c, hcA⟩
          rw [h0', mul_zero] at this
          exact zero_ne_one this
        have : (2 : F) * χ ⟨c, hcA⟩ = 0 := by
          rw [two_mul]
          nth_rewrite 2 [h1]
          exact add_neg_cancel _
        exact (mul_eq_zero.mp this).elim h2 hne
    rw [hCA] at hcent
    have h1 : (QuotientGroup.mk (r q) : E ⧸ A) = QuotientGroup.mk (r q') :=
      QuotientGroup.eq.mpr hcent
    have h3 : num q = num q' := by
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
    exact num.injective h3
  have hbne : ∀ q, b q ≠ 0 := by
    intro q h0
    apply hv0
    have h1 : τ (inc (r q))⁻¹ (b q) = v := by
      change (τ (inc (r q))⁻¹ * τ (inc (r q))) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [← h1, h0, map_zero]
  have hli : LinearIndependent F b := by
    refine Fintype.linearIndependent_iff.mpr fun c hc q => ?_
    have hchar : LinearIndependent F (fun q => (θ q : A → F)) :=
      (linearIndependent_monoidHom A F).comp θ hθinj
    have h1 : c q • b q = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff F _).mp fun φ => ?_
      have h3 : ∑ q, (c q * φ (b q)) • (θ q : A → F) = 0 := by
        funext a
        have h4 := congrArg (fun x => φ (τ (inc a.1) x)) hc
        simp only [map_sum, map_smul, heigen, map_zero, smul_eq_mul] at h4
        rw [Finset.sum_apply, Pi.zero_apply, ← h4]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [map_smul, smul_eq_mul]
      exact Fintype.linearIndependent_iff.mp hchar _ h3 q
    exact (smul_eq_zero.mp h1).resolve_right (hbne q)
  refine ⟨v, fun q => inc (r q), hli, fun q q' hqq => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, θ q a ≠ θ q' a := by
    by_contra hc
    push Not at hc
    exact hqq (hθinj (MonoidHom.ext hc))
  have hprod : θ q a * θ q' a = -1 := by
    have h1 := mul_self_eq_one_iff.mp (hθsq q a)
    have h3 := mul_self_eq_one_iff.mp (hθsq q' a)
    rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
    · exact absurd (h1.trans h3.symm) ha
    · rw [h1, h3, one_mul]
    · rw [h1, h3, mul_one]
    · exact absurd (h1.trans h3.symm) ha
  have h1 := hB (inc a.1) (b q) (b q')
  rw [heigen, heigen, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm (θ q' a), hprod, neg_one_mul] at h1
  have : (2 : F) * B (b q) (b q') = 0 := by linear_combination (-1 : F) * h1
  exact (mul_eq_zero.mp this).resolve_left h2

/-- A perfect group of isometries in dimension `16` which violates factor-commutativity has an
orthogonal basis of images of one vector. -/
theorem exists_basis_of_violation (hcore : CoreAll) (h522 : Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) {F : Type} [Field F] [Finite F] [CharP F p] {M : Type} [Group M] [Finite M]
    (hM : ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤) (τ : Representation F M (Fin 16 → F))
    (hτ : ∀ m, τ m = 1 → m = 1) (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : ∀ m x y, B (τ m x) (τ m y) = B x y) (j j' : Factors M) (hjj : j ≠ j')
    (hviol : ¬ ⁅FactorAux.lift j, FactorAux.lift j'⁆ ≤ pCore p M) :
    ∃ v : Fin 16 → F, ∃ g : Fin 16 → M, LinearIndependent F (fun q => τ (g q) v) ∧
      ∀ q q', q ≠ q' → B (τ (g q) v) (τ (g q') v) = 0 := by
  classical
  let k := AlgebraicClosure (ZMod p)
  let zalg : Algebra (ZMod p) F := ZMod.algebra F p
  have : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsAlgebraic.of_finite _ _
  set e : F →+* k := (IsAlgClosed.lift (R := ZMod p) (S := F) (M := k)).toRingHom with he
  let mat : M → Matrix (Fin 16) (Fin 16) F := fun m => LinearMap.toMatrix' (τ m)
  have hmat1 : mat 1 = 1 := by
    change LinearMap.toMatrix' (τ 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix'_id
  have hmatmul : ∀ a b, mat (a * b) = mat a * mat b := fun a b => by
    change LinearMap.toMatrix' (τ (a * b)) = _
    rw [map_mul]
    exact LinearMap.toMatrix'_mul _ _
  let ρm : M →* Matrix (Fin 16) (Fin 16) k :=
    { toFun := fun m => (mat m).map e
      map_one' := by rw [hmat1, Matrix.map_one e e.map_zero e.map_one]
      map_mul' := fun a b => by rw [hmatmul, Matrix.map_mul] }
  let ρ : M →* Matrix.GeneralLinearGroup (Fin 16) k := ρm.toHomUnits
  let rep : Representation k M (Fin 16 → k) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 16) (Fin 16) k ≃ₐ[k]
      Module.End k (Fin 16 → k)).toAlgHom.toRingHom.toMonoidHom.comp ρm
  have hrep : ∀ m w, rep m w = (mat m).map e *ᵥ w := fun _ _ => rfl
  have hfaith : ∀ m, (mat m).map e = 1 → m = 1 := by
    intro m hm
    have h1 : mat m = 1 := by
      refine Matrix.map_injective e.injective ?_
      change (mat m).map e = (1 : Matrix (Fin 16) (Fin 16) F).map e
      rw [hm, Matrix.map_one e e.map_zero e.map_one]
    refine hτ m (LinearMap.toMatrix'.injective ?_)
    exact h1.trans LinearMap.toMatrix'_id.symm
  have hrepfaith : ∀ m, rep m = 1 → m = 1 := by
    intro m hm
    refine hfaith m (Matrix.toLinAlgEquiv'.injective ?_)
    rw [map_one]
    exact hm
  have hρinj : Function.Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro m hm
    exact hfaith m (congrArg Units.val (MonoidHom.mem_ker.mp hm))
  have : CharP k p := inferInstance
  have hirr : ∀ W : Submodule k (Fin 16 → k), Inv rep W → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_contra hno
    rw [not_or] at hno
    have hWlt : Module.finrank k W < 16 := by
      have := Submodule.finrank_lt hno.2
      rwa [Module.finrank_fin_fun] at this
    have hWpos : 0 < Module.finrank k W :=
      Nat.pos_of_ne_zero fun h => hno.1 (Submodule.finrank_eq_zero.mp h)
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hsum
    have hpair := CosetCSP.pair_lifts M j j' hjj
    have hkill : ∀ n ∈ ⁅FactorAux.lift j, FactorAux.lift j'⁆, (orderOf n).Coprime p →
        n = 1 := by
      intro n hn hco
      have h1 := hcore p Fact.out k M _ _ hpair W (by omega) (subRep rep W hW) n hn hco
      have h3 := hcore p Fact.out k M _ _ hpair ((Fin 16 → k) ⧸ W) (by omega)
        (quotRep rep W hW) n hn hco
      have hfix : ∀ w ∈ W, rep n w = w := fun w hw =>
        congrArg Subtype.val (LinearMap.congr_fun h1 ⟨w, hw⟩)
      have hmod : ∀ x, rep n x - x ∈ W := fun x => by
        have := LinearMap.congr_fun h3 (Submodule.Quotient.mk x)
        rwa [quotRep_mk, Module.End.one_apply, Submodule.Quotient.eq] at this
      have hpow : ∀ (m : ℕ) (x : Fin 16 → k),
          rep (n ^ m) x = x + (m : k) • (rep n x - x) := by
        intro m x
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, map_smul,
            hfix _ (hmod x), Nat.cast_succ, add_smul, one_smul]
          abel
      have hnp : n ^ p = 1 := by
        refine hrepfaith _ (LinearMap.ext fun x => ?_)
        rw [hpow, CharP.cast_eq_zero, zero_smul, add_zero]
        rfl
      have h4 : orderOf n ∣ p := orderOf_dvd_of_pow_eq_one hnp
      exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hco h4)
    have hpg : IsPGroup p (⁅FactorAux.lift j, FactorAux.lift j'⁆ : Subgroup M) := by
      rintro ⟨n, hn⟩
      obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos n).ne' p
        (Fact.out : p.Prime).ne_one
      refine ⟨a, Subtype.ext (hkill _ (pow_mem hn _) ?_)⟩
      change (orderOf (n ^ p ^ a)).Coprime p
      have hpa : p ^ a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      rw [orderOf_pow_of_dvd hpa (hnm ▸ dvd_mul_right _ _), hnm,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpa)]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm
    apply hviol
    have hle : ⁅FactorAux.lift j, FactorAux.lift j'⁆ ≤ socleLift M :=
      Subgroup.commutator_le.mpr fun a ha b hb => by
        have h1 := lift_le_socleLift j ha
        have h3 := lift_le_socleLift j' hb
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem h1 h3) (inv_mem h1)) (inv_mem h3)
    have hn : ((⁅FactorAux.lift j, FactorAux.lift j'⁆).subgroupOf (socleLift M)).Normal := by
      refine ⟨fun x hx g => ?_⟩
      have h1 : (⁅FactorAux.lift j, FactorAux.lift j'⁆).map
          (MulAut.conj (g : M)).toMonoidHom ≤ ⁅FactorAux.lift j, FactorAux.lift j'⁆ := by
        rw [Subgroup.map_commutator, conj_lift, conj_lift, act_of_mem_socleLift g.2,
          act_of_mem_socleLift g.2]
      exact h1 ⟨x.1, hx, rfl⟩
    have h1 := CosetCSP.le_core p _ hn
      (hpg.of_injective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
        (Subgroup.subgroupOfEquivOfLe hle).injective)
    have h3 := (Subgroup.map_mono (f := (socleLift M).subtype) h1).trans
      (pCore_subtype_le p (socleLift M))
    rwa [Subgroup.map_subgroupOf_eq_of_le hle] at h3
  set L : Subgroup (Matrix.GeneralLinearGroup (Fin 16) k) := ρ.range with hL
  let eM : M ≃* L := MonoidHom.ofInjective hρinj
  have : Finite L := Finite.of_equiv M eM.toEquiv
  have hLirr : ∀ W : Submodule k (Fin 16 → k),
      (∀ g ∈ L, ∀ w ∈ W, Matrix.mulVec (g : Matrix (Fin 16) (Fin 16) k) w ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => hirr W fun m w hw => hW (ρ m) ⟨m, rfl⟩ w hw
  have hLperf : commutator L = ⊤ := by
    have h1 := PermBoundAux.perfect_range hM ρ
    rwa [commutator_def]
  have hker : ∀ f : L →* M, Function.Injective f → Group.IsSolvable f.ker := fun f hf => by
    rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
    infer_instance
  have hLcore : pCore p L = ⊥ := by
    set P : Subgroup M := (pCore p L).comap eM.toMonoidHom with hP
    have hPn : P.Normal := (BlockAux.pCore_normal' p).comap _
    have hPp : IsPGroup p P :=
      (BlockAux.pCore_isPGroup p).comap_of_injective _ eM.injective
    have hN : ∀ n ∈ P, ∃ a : ℕ, rep n ^ p ^ a = 1 := by
      intro n hn
      obtain ⟨a, ha⟩ := hPp ⟨n, hn⟩
      refine ⟨a, ?_⟩
      have h1 : n ^ p ^ a = 1 := congrArg Subtype.val ha
      rw [← map_pow, h1, map_one]
    obtain ⟨v, hv, hfix⟩ := exists_fixed p rep P hN
    let Fx : Submodule k (Fin 16 → k) :=
      { carrier := {w | ∀ n ∈ P, rep n w = w}
        add_mem' := fun hx hy n hn => by rw [map_add, hx n hn, hy n hn]
        zero_mem' := fun n _ => map_zero _
        smul_mem' := fun c x hx n hn => by rw [map_smul, hx n hn] }
    have hFx : Inv rep Fx := by
      intro g w hw n hn
      have hc : g⁻¹ * n * g ∈ P := by
        have := hPn.conj_mem n hn g⁻¹
        rwa [inv_inv] at this
      have h1 := congrArg (rep g) (hw _ hc)
      rw [← Module.End.mul_apply, ← map_mul] at h1
      rw [← Module.End.mul_apply, ← map_mul]
      rwa [show g * (g⁻¹ * n * g) = n * g by group] at h1
    have htop : Fx = ⊤ := (hirr Fx hFx).resolve_left fun h => hv (by
      have : v ∈ Fx := hfix
      rwa [h, Submodule.mem_bot] at this)
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    have hxP : eM.symm x ∈ P := by
      change eM (eM.symm x) ∈ pCore p L
      rwa [eM.apply_symm_apply]
    have h1 : eM.symm x = 1 := by
      refine hrepfaith _ (LinearMap.ext fun w => ?_)
      have : w ∈ Fx := htop ▸ Submodule.mem_top
      exact this _ hxP
    rw [← eM.apply_symm_apply x, h1, map_one]
  have hLFC : ¬ FactorCommutativity L ⊥ := by
    intro hfc
    have := hker eM.symm.toMonoidHom eM.symm.injective
    obtain ⟨l, hl⟩ := factor_of_surjective eM.symm.toMonoidHom eM.symm.surjective j
    obtain ⟨l', hl'⟩ := factor_of_surjective eM.symm.toMonoidHom eM.symm.surjective j'
    have hll : l ≠ l' := by
      intro h0
      apply hjj
      have h1 : FactorAux.lift j = FactorAux.lift j' := by rw [← hl, ← hl', h0]
      have h3 := congrArg (Subgroup.map (rad M)) h1
      rw [map_lift, map_lift] at h3
      exact Subtype.ext h3
    have h1 := Subgroup.map_mono (f := eM.symm.toMonoidHom)
      (hfc l.1 l.2 l'.1 l'.2 fun h0 => hll (Subtype.ext h0))
    rw [Subgroup.map_commutator, Subgroup.map_bot] at h1
    change ⁅(FactorAux.lift l).map eM.symm.toMonoidHom,
      (FactorAux.lift l').map eM.symm.toMonoidHom⁆ ≤ _ at h1
    rw [hl, hl'] at h1
    exact hviol (h1.trans bot_le)
  obtain ⟨-, -, E, hEn, hcard, hZ, hcomm, hsq, ⟨A, hA2, hAc, hAcard⟩, -, -⟩ :=
    h522 p 16 (by norm_num) L hLirr hLperf hLcore hLFC
  let inc : E →* M := eM.symm.toMonoidHom.comp E.subtype
  have hincinj : Function.Injective inc := eM.symm.injective.comp E.subtype_injective
  have hincn : ∀ (m : M) (x : E), ∃ y : E, inc y = m * inc x * m⁻¹ := by
    intro m x
    refine ⟨⟨eM m * x.1 * (eM m)⁻¹, hEn.conj_mem x.1 x.2 (eM m)⟩, ?_⟩
    change eM.symm (eM m * x.1 * (eM m)⁻¹) = m * eM.symm x.1 * m⁻¹
    rw [map_mul, map_mul, map_inv, eM.symm_apply_apply]
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Subgroup.center E, z ≠ 1 := by
    refine (Subgroup.center E).bot_or_exists_ne_one.resolve_left fun h => ?_
    rw [h, Subgroup.card_bot] at hZ
    omega
  have hzsq : z * z = 1 := by
    have h1 : (⟨z, hz⟩ : Subgroup.center E) ^ 2 = 1 := by
      rw [← hZ]
      exact pow_card_eq_one'
    have := congrArg Subtype.val h1
    rwa [pow_two] at this
  have hzM : ∀ m : M, m * inc z * m⁻¹ = inc z := by
    intro m
    choose c hc using hincn m
    have hcinj : Function.Injective c := by
      intro x y h
      have h1 : m * inc x * m⁻¹ = m * inc y * m⁻¹ := by rw [← hc, ← hc, h]
      exact hincinj (mul_left_cancel (mul_right_cancel h1))
    have hcsurj := Finite.injective_iff_surjective.mp hcinj
    have hcz : c z ∈ Subgroup.center E := by
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      obtain ⟨x, rfl⟩ := hcsurj y
      refine hincinj ?_
      have h1 : x * z = z * x := Subgroup.mem_center_iff.mp hz x
      rw [map_mul, map_mul, hc, hc]
      have : inc x * inc z = inc z * inc x := by rw [← map_mul, ← map_mul, h1]
      calc m * inc x * m⁻¹ * (m * inc z * m⁻¹) = m * (inc x * inc z) * m⁻¹ := by group
        _ = m * (inc z * inc x) * m⁻¹ := by rw [this]
        _ = m * inc z * m⁻¹ * (m * inc x * m⁻¹) := by group
    have hc1 : c z ≠ 1 := by
      intro h
      apply hz1
      refine hincinj ?_
      have h1 : m * inc z * m⁻¹ = 1 := by rw [← hc, h, map_one]
      rw [map_one]
      exact conj_eq_one_iff.mp h1
    have : (⟨c z, hcz⟩ : Subgroup.center E) = ⟨z, hz⟩ := by
      obtain ⟨x, y, hxy, h⟩ := Nat.card_eq_two_iff.mp hZ
      have hmem : ∀ w : Subgroup.center E, w = x ∨ w = y := fun w => by
        have : w ∈ ({x, y} : Set (Subgroup.center E)) := h ▸ Set.mem_univ w
        simpa using this
      have n1 : (⟨c z, hcz⟩ : Subgroup.center E) ≠ 1 := fun e0 =>
        hc1 (congrArg Subtype.val e0)
      have n2 : (⟨z, hz⟩ : Subgroup.center E) ≠ 1 := fun e0 => hz1 (congrArg Subtype.val e0)
      rcases hmem 1 with h1 | h1 <;> rcases hmem ⟨c z, hcz⟩ with h3 | h3 <;>
        rcases hmem ⟨z, hz⟩ with h4 | h4
      all_goals first
        | exact h3.trans h4.symm
        | exact absurd (h3.trans h1.symm) n1
        | exact absurd (h4.trans h1.symm) n2
    rw [← hc]
    exact congrArg inc (congrArg Subtype.val this)
  have hrepz : rep (inc z) = -1 := by
    have hinvol : ∀ w, rep (inc z) (rep (inc z) w) = w := fun w => by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, hzsq, map_one, map_one]
      rfl
    let Eg : Submodule k (Fin 16 → k) := LinearMap.eqLocus (rep (inc z)) (-LinearMap.id)
    have hEg : Inv rep Eg := by
      intro g w hw
      have hw' : rep (inc z) w = -w := hw
      change rep (inc z) (rep g w) = -(rep g w)
      have h1 : inc z * g = g * inc z := by
        have h3 := hzM g
        rw [mul_inv_eq_iff_eq_mul] at h3
        exact h3.symm
      rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, hw', map_neg]
    have hne : Eg ≠ ⊥ := by
      have hnot : ¬ ∀ w, rep (inc z) w = w := fun h => hz1 (hincinj (by
        rw [map_one]
        exact hrepfaith _ (LinearMap.ext h)))
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      refine (Submodule.ne_bot_iff Eg).mpr ⟨rep (inc z) w - w, ?_, sub_ne_zero.mpr hw⟩
      change rep (inc z) (rep (inc z) w - w) = -(rep (inc z) w - w)
      rw [map_sub, hinvol, neg_sub]
    have htop : Eg = ⊤ := (hirr Eg hEg).resolve_left hne
    refine LinearMap.ext fun w => ?_
    have : w ∈ Eg := htop ▸ Submodule.mem_top
    exact this
  have hτz : τ (inc z) = -1 := by
    have h1 : (mat (inc z)).map e = -1 := by
      refine Matrix.toLinAlgEquiv'.injective ?_
      rw [map_neg, map_one]
      exact hrepz
    have h3 : mat (inc z) = -1 := by
      refine Matrix.map_injective e.injective ?_
      change (mat (inc z)).map e = (-1 : Matrix (Fin 16) (Fin 16) F).map e
      rw [h1, Matrix.map_neg e (map_neg e), Matrix.map_one e e.map_zero e.map_one]
    refine LinearMap.toMatrix'.injective ?_
    rw [map_neg]
    exact h3.trans (congrArg Neg.neg LinearMap.toMatrix'_id.symm)
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq F p])
  exact exists_eigenbasis h2 τ B hB inc hcard hZ hcomm hsq A hA2 hAc hAcard z hz hz1 hτz

/-- From a violation in a subquotient to a perfect subgroup which violates
factor-commutativity. -/
theorem exists_cover_of_violation (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [Finite H]
    (N : Subgroup H) [N.Normal] (h : ¬ FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N))) :
    ∃ M : Subgroup H, ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⊤ ∧ ∃ j j' : Factors M, j ≠ j' ∧
      ¬ ⁅FactorAux.lift j, FactorAux.lift j'⁆ ≤ pCore p M := by
  unfold FactorCommutativity at h
  push Not at h
  obtain ⟨E, hE, E', hE', hne, hviol⟩ := h
  set Q := H ⧸ N
  set D : Subgroup Q := derivedLimit Q with hD
  obtain ⟨d, hd⟩ := factor_of_derived Q ⟨E, hE⟩
  obtain ⟨d', hd'⟩ := factor_of_derived Q ⟨E', hE'⟩
  set H' : Subgroup H := D.comap (QuotientGroup.mk' N) with hH'
  let π : H' →* D := ((QuotientGroup.mk' N).comp H'.subtype).codRestrict D fun x => x.2
  have hπ : Function.Surjective π := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨⟨a, hq⟩, rfl⟩
  have hDperf : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ :=
    PermBoundAux.perfect_type (derivedLimit_perfect Q)
  obtain ⟨M₀, hM₀, hsurj, hsolv⟩ := exists_perfect_cover π hπ hDperf
  set M : Subgroup H := M₀.map H'.subtype with hM
  let eM : M₀ ≃* M := M₀.equivMapOfInjective H'.subtype H'.subtype_injective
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
  obtain ⟨j, hj⟩ := factor_of_surjective f hf d
  obtain ⟨j', hj'⟩ := factor_of_surjective f hf d'
  have hjj : j ≠ j' := by
    intro h0
    apply hne
    have h1 : FactorAux.lift (⟨E, hE⟩ : Factors Q) = FactorAux.lift ⟨E', hE'⟩ := by
      rw [← hd, ← hd', ← hj, ← hj', h0]
    have h3 := congrArg (Subgroup.map (rad Q)) h1
    rwa [map_lift, map_lift] at h3
  refine ⟨M, hMperf, j, j', hjj, fun hle => hviol ?_⟩
  have h1 := (Subgroup.map_mono (f := f) hle).trans (pCore_map_le p f hf)
  rw [Subgroup.map_commutator, hj, hj'] at h1
  have h3 := (Subgroup.map_mono (f := D.subtype) h1).trans (pCore_subtype_le p D)
  rw [Subgroup.map_commutator, hd, hd'] at h3
  exact h3

/-- A perfect group of semisimilarities of a non-degenerate bilinear form in dimension `16` over
a finite field consists of isometries. -/
theorem sp_isometry_of_perfect {F : Type} [Field F] [Finite F]
    (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) {D : Type} [Group D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (φ : D →* symplecticSemisimilarityGroup B)
    (d : D) :
    (∀ x y, (φ d).1 (x + y) = (φ d).1 x + (φ d).1 y) ∧
      (∀ (a : F) x, (φ d).1 (a • x) = a • (φ d).1 x) ∧
      ∀ x y, B ((φ d).1 x) ((φ d).1 y) = B x y := by
  have hdata : ∀ e : D, ∃ (σ : F ≃+* F) (μ : Fˣ),
      (∀ (a : F) (v : Fin 16 → F), (φ e).1 (a • v) = σ a • (φ e).1 v) ∧
        ∀ u v : Fin 16 → F, B ((φ e).1 u) ((φ e).1 v) = μ * σ (B u v) := fun e => (φ e).2.2
  choose σ μ hs hq using hdata
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Fin 16 → F)
  obtain ⟨w₁, hv₁⟩ : ∃ w₁, B v₀ w₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv₀ (hB.1 v₀ hc)
  have happ : ∀ (a b : D) (v : Fin 16 → F), (φ (a * b)).1 v = (φ a).1 ((φ b).1 v) := by
    intro a b v
    rw [map_mul]
    rfl
  have hne : ∀ e : D, (φ e).1 v₀ ≠ 0 := by
    intro e h0
    have h00 : (φ e).1 0 = 0 := by
      have := (φ e).2.1 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    exact hv₀ ((φ e).1.injective (h0.trans h00.symm))
  have hσmul : ∀ a b, σ (a * b) = σ a * σ b := by
    intro a b
    refine RingEquiv.ext fun c => ?_
    have h1 := hs (a * b) c v₀
    rw [happ, happ, hs b, hs a] at h1
    refine smul_left_injective F (hne (a * b)) ?_
    change σ (a * b) c • (φ (a * b)).1 v₀ = σ a (σ b c) • (φ (a * b)).1 v₀
    rw [happ]
    exact h1.symm
  have hσ : ∀ e, σ e = 1 := fun e =>
    PermBoundAux.hom_trivial_of_commute hD (MonoidHom.mk' σ hσmul)
      (fun _ _ => OrthoAux.ringAut_commute _ _) e
  have hq' : ∀ e u v, B ((φ e).1 u) ((φ e).1 v) = μ e * B u v := by
    intro e u v
    rw [hq, hσ]
    rfl
  have hμmul : ∀ a b, μ (a * b) = μ a * μ b := by
    intro a b
    refine Units.ext (mul_right_cancel₀ hv₁ ?_)
    rw [← hq', happ, happ, hq', hq', Units.val_mul, mul_assoc]
  have hμ : ∀ e, μ e = 1 := fun e =>
    PermBoundAux.hom_comm_trivial hD (MonoidHom.mk' μ hμmul) e
  refine ⟨(φ d).2.1, fun a v => ?_, fun u v => ?_⟩
  · rw [hs d, hσ]
    rfl
  · rw [hq', hμ, Units.val_one, one_mul]

end ImmunityAux

open ImmunityAux OrthoAux in
/-- Factor-commutativity in every subquotient of `ΓO⁻(16, q)`, from Theorem 5.2(2). -/
theorem immunity_orthogonal (hcore : CoreAll) (h522 : Statement522) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (Q : QuadraticForm F (Fin 16 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (H : Subgroup (semisimilarityGroup Q)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
  classical
  by_contra hno
  obtain ⟨M, hM, j, j', hjj, hviol⟩ := exists_cover_of_violation p N hno
  let φ : M →* semisimilarityGroup Q := H.subtype.comp M.subtype
  have hiso := mem_isometry_of_perfect 16 Q hQ hM φ
  let τ : Representation F M (Fin 16 → F) :=
    { toFun := fun m =>
        { toFun := (φ m).1
          map_add' := (hiso m).1
          map_smul' := (hiso m).2.1 }
      map_one' := LinearMap.ext fun x => by
        change (φ 1).1 x = x
        rw [map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun x => by
        change (φ (a * b)).1 x = (φ a).1 ((φ b).1 x)
        rw [map_mul]
        rfl }
  have hτ : ∀ m, τ m = 1 → m = 1 := by
    intro m hm
    have h1 : (φ m : Equiv.Perm (Fin 16 → F)) = 1 :=
      Equiv.ext fun x => LinearMap.congr_fun hm x
    have h2 : φ m = 1 := Subtype.ext h1
    exact (H.subtype_injective.comp M.subtype_injective) (h2.trans (map_one _).symm
      |>.trans rfl)
  have hpres : Preserves τ Q := fun m x => (hiso m).2.2 x
  set B : LinearMap.BilinForm F (Fin 16 → F) := QuadraticMap.polarBilin Q with hBdef
  obtain ⟨v, g, hli, horth⟩ := exists_basis_of_violation hcore h522 p hp hM τ hτ B
    (fun m x y => polar_preserved hpres m x y) j j' hjj hviol
  let bb := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbb : ∀ q, bb q = τ (g q) v := fun q =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) q
  set cc : F := B v v with hcc
  have hdiag : ∀ q, B (bb q) (bb q) = cc := fun q => by
    rw [hbb]
    exact polar_preserved hpres (g q) v v
  have hoff : ∀ q q', q ≠ q' → B (bb q) (bb q') = 0 := fun q q' h => by
    rw [hbb, hbb]
    exact horth q q' h
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq F p])
  obtain ⟨a, c, hac⟩ : ∃ a c : F, a ^ 2 + c ^ 2 = -1 := by
    obtain ⟨x, y, h⟩ := ZMod.sq_add_sq p (-1)
    let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
    refine ⟨f x, f y, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, h, map_neg, map_one]
  let at16 : Fin 4 → Fin 4 → Fin 16 := fun i m => finProdFinEquiv (i, m)
  have hat : ∀ i m i' m', at16 i m = at16 i' m' ↔ i = i' ∧ m = m' := fun i m i' m' => by
    constructor
    · intro h
      exact Prod.ext_iff.mp (finProdFinEquiv.injective h)
    · rintro ⟨rfl, rfl⟩
      rfl
  let w : Fin 4 × Fin 2 → (Fin 16 → F) := fun ij =>
    if ij.2 = 0 then a • bb (at16 ij.1 0) + c • bb (at16 ij.1 1) + bb (at16 ij.1 2)
    else (-c) • bb (at16 ij.1 0) + a • bb (at16 ij.1 1) + bb (at16 ij.1 3)
  have hpair : ∀ s t, B (w s) (w t) = 0 := by
    rintro ⟨i, m⟩ ⟨i', m'⟩
    by_cases hi : i = i'
    · subst hi
      have hd : ∀ x y : Fin 4, B (bb (at16 i x)) (bb (at16 i y)) = if x = y then cc else 0 := by
        intro x y
        split
        · next h => rw [h]; exact hdiag _
        · next h => exact hoff _ _ fun e => h ((hat _ _ _ _).mp e).2
      fin_cases m <;> fin_cases m' <;>
        simp [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hd] <;>
        first | ring1 | linear_combination cc * hac | linear_combination (-cc) * hac
    · have hd : ∀ x y : Fin 4, B (bb (at16 i x)) (bb (at16 i' y)) = 0 := fun x y =>
        hoff _ _ fun e => hi ((hat _ _ _ _).mp e).1
      fin_cases m <;> fin_cases m' <;>
        simp [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hd]
  have hwli : LinearIndependent F w := by
    refine Fintype.linearIndependent_iff.mpr fun d hd => ?_
    have hcoord : ∀ (i : Fin 4) (m : Fin 2) (s : Fin 4 × Fin 2),
        bb.coord (at16 i (if m = 0 then 2 else 3)) (w s) = if s = (i, m) then 1 else 0 := by
      intro i m ⟨i', m'⟩
      have hc : ∀ (x y : Fin 4), bb.coord (at16 i x) (bb (at16 i' y)) =
          if i' = i ∧ y = x then 1 else 0 := by
        intro x y
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        exact if_congr (hat _ _ _ _) rfl rfl
      fin_cases m <;> fin_cases m' <;>
        simp [w, map_add, map_smul, hc, Prod.ext_iff, Finsupp.single_apply, hat]
    rintro ⟨i, m⟩
    have h := congrArg (bb.coord (at16 i (if m = 0 then 2 else 3))) hd
    rw [map_sum, map_zero] at h
    simp only [map_smul, hcoord, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rwa [Finset.sum_ite_eq' Finset.univ (i, m) d, if_pos (Finset.mem_univ _)] at h
  set W : Submodule F (Fin 16 → F) := Submodule.span F (Set.range w) with hW
  have hWdim : Module.finrank F W = 8 := by
    rw [hW, finrank_span_eq_card hwli]
    rfl
  have hWsing : ∀ x ∈ W, Q x = 0 := by
    intro x hx
    have h1 : ∀ y ∈ W, ∀ z ∈ W, B y z = 0 := by
      intro y hy z hz
      have h3 : W ≤ LinearMap.ker (B y) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨t, rfl⟩
        have h4 : W ≤ LinearMap.ker (B.flip (w t)) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨s, rfl⟩
          exact hpair s t
        exact h4 hy
      exact h3 hz
    have h3 : QuadraticMap.polar Q x x = 0 := h1 x hx x hx
    rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_two] at h3
    exact (mul_eq_zero.mp h3).resolve_left h2
  have := hminus W hWsing
  omega

open ImmunityAux OrthoAux in
/-- Factor-commutativity in every subquotient of `ΓSp(16, q)`, from Theorem 5.2(2). -/
theorem immunity_symplectic (hcore : CoreAll) (h522 : Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup (symplecticSemisimilarityGroup B)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) := by
  classical
  by_contra hno
  obtain ⟨M, hM, j, j', hjj, hviol⟩ := exists_cover_of_violation p N hno
  let φ : M →* symplecticSemisimilarityGroup B := H.subtype.comp M.subtype
  have hiso := sp_isometry_of_perfect B hB hM φ
  let τ : Representation F M (Fin 16 → F) :=
    { toFun := fun m =>
        { toFun := (φ m).1
          map_add' := (hiso m).1
          map_smul' := (hiso m).2.1 }
      map_one' := LinearMap.ext fun x => by
        change (φ 1).1 x = x
        rw [map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun x => by
        change (φ (a * b)).1 x = (φ a).1 ((φ b).1 x)
        rw [map_mul]
        rfl }
  have hτ : ∀ m, τ m = 1 → m = 1 := by
    intro m hm
    have h1 : (φ m : Equiv.Perm (Fin 16 → F)) = 1 :=
      Equiv.ext fun x => LinearMap.congr_fun hm x
    have h2 : φ m = 1 := Subtype.ext h1
    exact (H.subtype_injective.comp M.subtype_injective) (h2.trans (map_one _).symm
      |>.trans rfl)
  obtain ⟨v, g, hli, horth⟩ := exists_basis_of_violation hcore h522 p hp hM τ hτ B
    (fun m x y => (hiso m).2.2 x y) j j' hjj hviol
  let bb := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbb : ∀ q, bb q = τ (g q) v := fun q =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) q
  have h0 : B (bb 0) = 0 := by
    refine bb.ext fun q => ?_
    rw [hbb, hbb, LinearMap.zero_apply]
    by_cases hq : (0 : Fin 16) = q
    · rw [← hq]
      exact halt _
    · exact horth 0 q hq
  exact bb.ne_zero 0 (hB.1 _ fun y => LinearMap.congr_fun h0 y)

open ImmunityAux OrthoAux in
/-- Theorem 5.2(3) for `ΓSp(16, q)`, from Theorem 5.2(2). -/
theorem thm_5_2_3_symplectic_of (hcore : CoreAll) (h522 : Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup (symplecticSemisimilarityGroup B)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) ∧
      ∀ (L : Type) [Group L] [Finite L], ¬ FactorCommutativity L (pCore p L) →
        ¬ Nonempty (H ⧸ N ≃* L) := by
  have h := immunity_symplectic hcore h522 p hp F B hB halt H N
  exact ⟨h, fun L _ _ hL => no_violating_iso p h L hL⟩

open ImmunityAux OrthoAux in
/-- Theorem 5.2(3) for `ΓO⁻(16, q)`, from Theorem 5.2(2). -/
theorem thm_5_2_3_orthogonal_of (hcore : CoreAll) (h522 : Statement522) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (F : Type) [Field F] [Finite F] [CharP F p]
    (Q : QuadraticForm F (Fin 16 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (H : Subgroup (semisimilarityGroup Q)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) ∧
      ∀ (L : Type) [Group L] [Finite L], ¬ FactorCommutativity L (pCore p L) →
        ¬ Nonempty (H ⧸ N ≃* L) := by
  have h := immunity_orthogonal hcore h522 p hp F Q hQ hminus H N
  exact ⟨h, fun L _ _ hL => no_violating_iso p h L hL⟩

end CosetCSP
