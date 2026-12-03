/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Proofs.SemilinearSlots
import CosetCSP.Proofs.LargeDimensions

/-!
# Extensions by `p`-groups of the two sixteen-dimensional families

Let `Γ` act faithfully by semilinear permutations in dimension at most `19` in characteristic `p`,
and suppose that factor-commutativity modulo `O_p` holds in every subquotient of `Γ`. Then every
extension of `Γ` by a `p`-group has the properties which the induction over sections asks for.
This applies to the groups of semisimilarities of a non-degenerate alternating form, and of a
quadratic form of minus type, in dimension `16`, in every characteristic.

* `layered_pExt_of`: the general statement.
* `layered_pExt_symplectic16`, `layered_pExt_orthogonal16`: the two families.
-/

open scoped commutatorElement

namespace CosetCSP

namespace SixteenExtAux

open SpreadAux ChiefAux FactorAux RadicalAux NilSectionAux OneSlotAux SemilinearExtAux

/-- An extension by a `p`-group of a semilinear group whose subquotients satisfy
factor-commutativity modulo `O_p`. -/
theorem layered_pExt_of (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Finite F] [CharP F p] (d : ℕ) (hd : d ≤ 19) (Γ : Type) [Group Γ] [Finite Γ]
    (φ : Γ →* Equiv.Perm (Fin d → F)) (hφ : Function.Injective φ)
    (hsl : ∀ g, φ g ∈ semilinearGroup F (Fin d → F))
    (hfc : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal],
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) : LargeAux.Layered G := by
  obtain ⟨e⟩ := hquot
  let π : G →* Γ := e.toMonoidHom.comp (QuotientGroup.mk' P)
  have hker : IsPGroup p π.ker := by
    refine hP.to_le fun x hx => (QuotientGroup.eq_one_iff x).mp (e.injective ?_)
    rw [map_one]
    exact hx
  refine ⟨fun H K _ _ ψ hψ => ?_,
    fun s _ h => no_spread_sections p π hker d φ hφ hsl (Or.inl hd) s h,
    fun s A N _ _ htop => ?_⟩
  · obtain ⟨R, hRn, hRp, U, θ, hθ⟩ := section_image p π hker H ψ hψ
    have h2 : FactorCommutativity (K ⧸ R) (pCore p (K ⧸ R)) :=
      ImmunityAux.factorCommutativity_of_equiv p
        (QuotientGroup.quotientKerEquivOfSurjective θ hθ) (hfc U θ.ker)
    have h3 := PGroupAux.factorCommutativity_of_pKernel p (QuotientGroup.mk' R)
      (QuotientGroup.mk'_surjective R) (by rwa [QuotientGroup.ker_mk']) h2
    exact ⟨pCore p K, BlockAux.pCore_normal' p, (BlockAux.pCore_isPGroup p).isNilpotent, h3⟩
  · obtain ⟨R, hRn, hRp, U, θ, hθ⟩ := section_image p π hker s.H (QuotientGroup.mk' s.N)
      (QuotientGroup.mk'_surjective s.N)
    have : (A.map (QuotientGroup.mk' R)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective R)
    have : (N.map (QuotientGroup.mk' R)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective R)
    have hQ := topChief_quotient A N R htop (PGroupAux.isSolvable_of_pGroup p hRp)
    obtain ⟨M, hMs, hMk⟩ := exists_cover θ hθ
    let φM : M →* Equiv.Perm (Fin d → F) := φ.comp (U.subtype.comp M.subtype)
    have hφM : Function.Injective φM :=
      hφ.comp (U.subtype_injective.comp M.subtype_injective)
    have hfcM : ∀ L : Subgroup M, ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊤ →
        5 ≤ Nat.card (Factors L) → FactorCommutativity L (pCore p L) := by
      intro L _ _
      let i : L →* Γ := U.subtype.comp (M.subtype.comp L.subtype)
      have hi : Function.Injective i :=
        U.subtype_injective.comp (M.subtype_injective.comp L.subtype_injective)
      exact ImmunityAux.factorCommutativity_of_equiv p
        (QuotientGroup.quotientBot.trans (MonoidHom.ofInjective hi).symm) (hfc i.range ⊥)
    have hres := residual_section hOut p d (Or.inl hd) φM hφM (fun u => hsl _)
      hfcM (θ.comp M.subtype) hMs hMk _ _ hQ.perfect hQ.minimal hQ.nonabelian hQ.centralizer
      hQ.phaseB hQ.solvable
    have hEp : IsPGroup p ((pCore p (s.Grp ⧸ R)).comap (QuotientGroup.mk' R)) :=
      (BlockAux.pCore_isPGroup p).comap_of_ker_isPGroup (QuotientGroup.mk' R)
        (by rwa [QuotientGroup.ker_mk'])
    have := BlockAux.pCore_normal' (G := s.Grp ⧸ R) p
    refine ⟨_, inferInstance, hEp.isNilpotent, Subgroup.map_le_iff_le_comap.mp ?_⟩
    rw [Subgroup.map_commutator]
    exact hres

/-- An extension by a `p`-group of a group of semisimilarities of a non-degenerate alternating
form in dimension `16`, in characteristic `p`. -/
theorem layered_pExt_symplectic16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : B.Nondegenerate) (halt : B.IsAlt) (Γ : Subgroup (symplecticSemisimilarityGroup B))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) : LargeAux.Layered G := by
  have : Finite (symplecticSemisimilarityGroup B) := Subtype.finite
  exact layered_pExt_of hOut p 16 (by norm_num) Γ
    ((symplecticSemisimilarityGroup B).subtype.comp Γ.subtype)
    ((symplecticSemisimilarityGroup B).subtype_injective.comp Γ.subtype_injective)
    (fun g => symplecticSemisimilarity_le_semilinear B g.1.2)
    (fun H N _ => fc_symplectic16 p B hB halt Γ H N) G P hP hquot

/-- An extension by a `p`-group of a group of semisimilarities of a quadratic form of minus type
in dimension `16`, in characteristic `p`. -/
theorem layered_pExt_orthogonal16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] {F : Type}
    [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (Γ : Subgroup (semisimilarityGroup Q))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) : LargeAux.Layered G := by
  have : Finite (semisimilarityGroup Q) := Subtype.finite
  exact layered_pExt_of hOut p 16 (by norm_num) Γ
    ((semisimilarityGroup Q).subtype.comp Γ.subtype)
    ((semisimilarityGroup Q).subtype_injective.comp Γ.subtype_injective)
    (fun g => semisimilarity_le_semilinear Q g.1.2)
    (fun H N _ => fc_orthogonal16 p Q hQ hminus Γ H N) G P hP hquot

end SixteenExtAux

end CosetCSP
