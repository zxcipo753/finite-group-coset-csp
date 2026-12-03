/-
The induction uses Goel's cited CosetCSP v2.00 library (Apache-2.0).
Its section induction, central and nonabelian-monolith steps are reused here.
-/
import CosetAll.KernelPeeling
import CosetCSP.Proofs.SemisimpleLift
import CosetCSP.Proofs.CentralizerLift
import CosetCSP.Proofs.CentralizerInduction
import CosetCSP.Proofs.LiftGroups
import CosetCSP.Proofs.SolvableOverHSS

namespace CosetCSP.AllGroups
open SectionInductionAux RadicalAux
open scoped commutatorElement

/-- Completeness for any finite family closed under subgroups and quotients up to isomorphism. -/
theorem closedFamilies {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ i (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ i (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine familyClass_solved G hsub hquot (fun a s hsol hc ih hproper hquot' ar har => ?_) r hr
  let := nontrivial_of_not_isSolvable hsol
  let 𝒦 := partClass G s
  have hiso : ∀ (A B : Type) [Group A] [Group B], 𝒦 A → Nonempty (A ≃* B) → 𝒦 B :=
    fun A B _ _ => partClass_iso G s A B
  have hsubc : ∀ (A : Type) [Group A], 𝒦 A → ∀ T : Subgroup A, 𝒦 T :=
    fun A _ => partClass_subgroup G hsub s hc A
  by_cases hab : ∃ M : Subgroup (G a), IsMinimalNormal M ∧
      (∀ N : Subgroup (G a), IsMinimalNormal N → N = M) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y = y * x
  · obtain ⟨M, hM, huniq, hcomm⟩ := hab
    have : M.Normal := hM.1
    have hMs : Group.IsSolvable M := by
      have : IsMulCommutative M := ⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩
      infer_instance
    obtain ⟨p, Z, hp, hZ, _, hZab, hZp⟩ := SolvableOverHSS.exists_minimal_le M hMs hM.2.1
    have : Z.Normal := hZ.1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨V, hV1, hV2, hV3, ρ, c, hca, hρ, hirr, hV4⟩ :=
      exists_minimalModule (G a) p Z hZ hZab hZp
    by_cases hmoved : ∃ q, ρ q ≠ 1
    · refine solves_adjoin_shifted 𝒦 hiso hsubc ih (G a) p Z hZab hZp
        (hquot' Z hZ.2.1) hproper ρ c hca hρ ar har ?_
      intro R k₀ k hR hk hsolve D harD S hS hm he hsc _ _ hb new θ ψ hψ ho hQ hoK hnK hs
      exact noncentralInstance 𝒦 hiso ρ hirr hmoved R k₀ k hR hk hsolve D harD S hS hm
        he hsc hb new θ ψ hψ ho hQ hoK hnK hs
    · have hzcentral : Z ≤ Subgroup.center (G a) := by
        intro z hz
        apply Subgroup.mem_center_iff.mpr
        intro g
        have h1 : ρ (QuotientGroup.mk' Z g) = 1 := not_not.mp (fun h => hmoved ⟨_,h⟩)
        have h := hρ g ⟨z,hz⟩
        rw [h1, Module.End.one_apply] at h
        have eq := congrArg Subtype.val (c.injective h)
        change z = g * z * g⁻¹ at eq
        exact (mul_inv_eq_iff_eq_mul.mp eq.symm)
      have eqZ : Z = M := huniq Z hZ
      have cent : ⁅derivedLimit (G a), M⁆ = ⊥ := by
        apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
        intro g _
        exact Subgroup.mem_centralizer_iff.mpr fun z hz =>
          (Subgroup.mem_center_iff.mp (hzcentral (eqZ.symm ▸ hz)) g).symm
      exact solves_adjoin_central
        (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
        𝒦 hiso hsubc (∑ i, Nat.card (G i)) (fun A _ => partClass_finite G s A)
        (G a) M hMs cent (hquot' M hM.2.1) ar har (ih ar har)
  · exact solves_adjoin_of solves_adjoin_monolith 𝒦 hiso ih (G a)
      (fun M hm hu hc' => hab ⟨M,hm,hu,hc'⟩) hquot' hproper ar har

/-- All finite group types of order at most a given bound have representatives in this family. -/
abbrev Idx (n : ℕ) := {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H ≤ n}
abbrev Groups (n : ℕ) (i : Idx n) : Type := i.1

private theorem represented {n : ℕ} (K : Type) [Group K] [Finite K] (h : Nat.card K ≤ n) :
    familyClass (Groups n) K := by
  let e : K ↪ Fin n := (Finite.equivFin K).toEmbedding.trans (Fin.castLEEmb h)
  let f := (Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom K K)
  have hf : Function.Injective f := (Equiv.Perm.viaEmbeddingHom_injective e).comp
    MulAction.toPerm_injective
  let φ := MonoidHom.ofInjective hf
  exact ⟨⟨f.range,(Nat.card_congr φ.toEquiv).symm.trans_le h⟩,⟨φ⟩⟩

/-- A single width works for all groups of order at most n at each fixed arity. -/
theorem completenessOfOrderBound (n r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (G : Type) [Group G] => Finite G ∧ Nat.card G ≤ n) r k := by
  have sub (i : Idx n) (H : Subgroup (Groups n i)) :=
    represented H (H.card_le_card_group.trans i.2)
  have quot (i : Idx n) (N : Subgroup (Groups n i)) [N.Normal] :
      familyClass (Groups n) (Groups n i ⧸ N) := by
    refine represented _ ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans i.2)
  obtain ⟨k,hk⟩ := closedFamilies (Groups n) sub quot r hr
  exact ⟨k,ClassInductionAux.cohSolves_mono (fun K _ h => by
    have := h.1
    exact represented K h.2) hk⟩

/-- The instance size is unbounded. The width depends only on the fixed group and arity. -/
theorem allFiniteGroups (G : Type) [Group G] [Finite G] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k := by
  obtain ⟨k,hk⟩ := completenessOfOrderBound (Nat.card G) r hr
  exact ⟨k,ClassInductionAux.cohSolves_mono (fun K _ ⟨e⟩ =>
    ⟨Finite.of_equiv _ e.symm.toEquiv,(Nat.card_congr e.toEquiv).le⟩) hk⟩
/-- Soundness and completeness for the actual cohomological fixpoint. -/
theorem decides (n r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset →
      (∀ x, Nat.card (J.K x) ≤ n) → J.Arity r → (J.Accepts k ↔ J.Sol.Nonempty) := by
  obtain ⟨k, hk⟩ := completenessOfOrderBound n r hr
  refine ⟨k, hk.1, fun J hc hn ha => ⟨?_, def_2_2_sound_proved J k⟩⟩
  exact hk.2 J hc (fun x => ⟨inferInstance, hn x⟩) ha

end CosetCSP.AllGroups
