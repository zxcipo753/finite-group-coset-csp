/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic
import CosetCSP.Defs.Coh
import CosetCSP.Defs.Groups
import CosetCSP.Defs.Structure
import CosetCSP.Defs.Slots
import CosetCSP.Defs.Wreath
import CosetCSP.Defs.Examples
import CosetCSP.Defs.Orthogonal
import CosetCSP.Cited.PublishedTheorems
import CosetCSP.Proofs.Radical
import CosetCSP.Proofs.OuterLift
import CosetCSP.Proofs.EngineGroups
import CosetCSP.Proofs.SemisimpleLift
import CosetCSP.Proofs.SectionInduction
import CosetCSP.Proofs.WreathStep
import CosetCSP.Proofs.PhaseAClosure
import CosetCSP.Proofs.FactorCommutativity
import CosetCSP.Proofs.SocleStructure
import CosetCSP.Proofs.CommutatorHypothesis
import CosetCSP.Proofs.CentralizerLift
import CosetCSP.Proofs.CentralizerInduction
import CosetCSP.Proofs.OuterEmbedding
import CosetCSP.Proofs.SolvableOverHSS
import CosetCSP.Proofs.PhaseARadical
import CosetCSP.Proofs.WreathTower
import CosetCSP.Proofs.SharpDim25
import CosetCSP.Proofs.CentralCover
import CosetCSP.Proofs.PhaseBExamples
import CosetCSP.Proofs.NonCentral
import CosetCSP.Proofs.SharpDim16Group
import CosetCSP.Proofs.Sharp40
import CosetCSP.Proofs.PermBounds
import CosetCSP.Proofs.LinearFC
import CosetCSP.Proofs.OrthogonalCore
import CosetCSP.Proofs.OrthogonalSharp
import CosetCSP.Proofs.PhaseBResidual
import CosetCSP.Proofs.Unique
import CosetCSP.Proofs.PhaseASections
import CosetCSP.Proofs.UniqueProduct
import CosetCSP.Proofs.PhaseBLie
import CosetCSP.Proofs.PhaseBParabolic
import CosetCSP.Proofs.ClassicalExtensions
import CosetCSP.Proofs.SolvableOver
import CosetCSP.Proofs.PermutationExtensions
import CosetCSP.Proofs.SemilinearSlots
import CosetCSP.Proofs.LargeDimensions
import CosetCSP.Proofs.MixedFamilies
import CosetCSP.Proofs.SolvableOverLarge
import CosetCSP.Proofs.OrthogonalEighteen
import CosetCSP.Proofs.PermutationLarge
import CosetCSP.Proofs.SmallAutomorphisms
import CosetCSP.Proofs.SolvableTopWreaths
import CosetCSP.Proofs.NonSolvableTopWreaths

/-!
# The statements of Sections 4, 5 and 8

The statements of Sections 4, 5 and 8, of parts of Theorems 1.1 and 1.2 and of claims in the
running text. One theorem for each claim, named by the paper's
numbering. A theorem that takes the hypothesis
`FeitThompson` or `SchreierConjecture` is proved GIVEN that published theorem. Schreier's
conjecture is a consequence of the classification of the finite simple groups, so such a theorem
rests on the classification.
-/

namespace CosetCSP

/-! ## Section 2: the structural notions used from Section 4 on -/

/-- Section 2, "`O_solv(K)` its largest normal solvable subgroup": for a finite group the solvable
radical is solvable, and it contains every normal solvable subgroup. (It is normal by its
construction.) -/
theorem text_solvRadical (G : Type) [Group G] [Finite G] :
    Group.IsSolvable (solvRadical G) ∧
      ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ solvRadical G :=
  text_solvRadical_proved G

/-- Section 2, "`K^(∞)` its derived limit (the smallest normal subgroup with solvable quotient)":
for a finite group the quotient by the derived limit is solvable, and the derived limit lies in
every normal subgroup with solvable quotient. (It is normal by its construction.) -/
theorem text_derivedLimit (G : Type) [Group G] [Finite G] :
    Group.IsSolvable (G ⧸ derivedLimit G) ∧
      ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable (G ⧸ N) → derivedLimit G ≤ N :=
  text_derivedLimit_proved G

/-- A standard fact about `G^(∞)`, the last term of the derived series: in a finite group the
derived series is constant from some term on, with value the derived limit; the derived limit is
perfect; and it contains every perfect subgroup. -/
theorem text_intro_derived_perfect (G : Type) [Group G] [Finite G] :
    (∃ n : ℕ, ∀ m : ℕ, n ≤ m → derivedSeries G m = derivedLimit G) ∧
      ⁅derivedLimit G, derivedLimit G⁆ = derivedLimit G ∧
      ∀ R : Subgroup G, ⁅R, R⁆ = R → R ≤ derivedLimit G :=
  text_intro_derived_perfect_proved G

/-- Section 2, the outer-socle quotient:
`H / π_H⁻¹(Soc(H / O_solv(H))) ≅ (H / O_solv(H)) / Soc(H / O_solv(H))`. -/
theorem text_outer_quotient_iso (G : Type) [Group G] :
    Nonempty ((G ⧸ socleLift G) ≃* ((G ⧸ solvRadical G) ⧸ socle (G ⧸ solvRadical G))) :=
  text_outer_quotient_iso_proved G

/-- Section 2, "(and Phase A is subgroup-closed by definition)". -/
theorem text_phaseA_subgroup (K : Type) [Group K] (hK : IsPhaseA K) (H : Subgroup K) :
    IsPhaseA H :=
  text_phaseA_subgroup_proved K hK H

/-- Section 2, "`Soc(K / O_solv(K)) ≅ E_1^{m_1} × ⋯ × E_ℓ^{m_ℓ}`": in a finite group with trivial
solvable radical every simple direct factor of the socle is non-abelian, and the socle is isomorphic
to the direct product of its simple direct factors. -/
theorem text_socle_decomposition (G : Type) [Group G] [Finite G] (hG : solvRadical G = ⊥) :
    (∀ E ∈ socleFactors G, ¬ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
      Nonempty (socle G ≃* ∀ E : socleFactors G, (E : Subgroup G)) :=
  text_socle_decomposition_proved G hG

/-- Section 2, "`H̄_rad / Soc(H̄_rad)` embeds into `∏_i (Out(E_i) ≀ S_{m_i})`": for a finite group
`H`, with `H̄_rad = H / O_solv(H)`, there are pairwise non-isomorphic non-abelian simple groups
`E_i` and multiplicities `m_i ≥ 1` such that `Soc(H̄_rad)` is isomorphic to `∏_i E_i^{m_i}` and
`H̄_rad / Soc(H̄_rad)` embeds into the product of the wreath products `Out(E_i) ≀ S_{m_i}`, where
`Out(E_i) = Aut(E_i) / Inn(E_i)`. -/
theorem text_outer_embedding (H : Type) [Group H] [Finite H] :
    ∃ (l : ℕ) (E : Fin l → Type) (_ : ∀ i, Group (E i)) (m : Fin l → ℕ),
      (∀ i, IsSimpleGroup (E i) ∧ ¬ ∀ a b : E i, a * b = b * a) ∧
      (∀ i j, Nonempty (E i ≃* E j) → i = j) ∧
      (∀ i, 0 < m i) ∧
      Nonempty (socle (H ⧸ solvRadical H) ≃* ∀ i, Fin (m i) → E i) ∧
      ∃ f : (H ⧸ solvRadical H) ⧸ socle (H ⧸ solvRadical H) →* ∀ i,
          Wreath (MulAut (E i) ⧸ (MulAut.conj : E i →* MulAut (E i)).range)
            (⊤ : Subgroup (Equiv.Perm (Fin (m i)))),
        Function.Injective f :=
  text_outer_embedding_proved H

/-- Section 2, "having `m_max(H) ≤ 4` for every `H ≤ K` guarantees `K` is Phase A", GIVEN
Schreier's conjecture (a consequence of the classification of the finite simple groups): let `K`
be a finite group such that, for every subgroup `H`, every isomorphism type occurs at most four
times among the simple direct factors of `Soc(H / O_solv(H))`. Then `K` is Phase A. -/
theorem text_mmax_phaseA (hOut : SchreierConjecture) (K : Type) [Group K] [Finite K]
    (h : ∀ H : Subgroup K, ∀ E ∈ socleFactors (H ⧸ solvRadical H),
      Nat.card {E' : Subgroup (H ⧸ solvRadical H) |
        E' ∈ socleFactors (H ⧸ solvRadical H) ∧ Nonempty (E' ≃* E)} ≤ 4) :
    IsPhaseA K :=
  text_mmax_phaseA_proved hOut K h

/-- Section 2 and Section 4, the first printed example of a Phase-B group: the wreath product
`A_5 ≀ A_5`, for the action of `A_5` on five points, is a Phase-B group. -/
theorem text_phaseB_wreath : IsPhaseB (Wreath A5 (alternatingGroup (Fin 5))) :=
  text_phaseB_wreath_proved

/-- Section 4, the second printed example of a Phase-B group: the alternating group `A_25` is a
Phase-B group. -/
theorem text_phaseB_alt : IsPhaseB (alternatingGroup (Fin 25)) :=
  text_phaseB_alt_proved

/-- Section 4, the examples `Sp_10(2^f)`, `f ≥ 2`, of Phase-B groups, for every finite field with
more than three elements: the symplectic group in dimension `10` is a Phase-B group. -/
theorem text_phaseB_symplectic (F : Type) [Field F] [Finite F] (hF : 3 < Nat.card F) :
    IsPhaseB (Matrix.symplecticGroup (Fin 5) F) :=
  PhaseBLieAux.phaseB_symplectic F hF

/-- Section 4, the examples `2 · S_74` of Phase-B groups: every finite group which maps onto
`S_74` (in particular each double cover) is a Phase-B group. -/
theorem text_phaseB_cover (G : Type) [Group G] [Finite G] (f : G →* Equiv.Perm (Fin 74))
    (hf : Function.Surjective f) : IsPhaseB G :=
  PhaseBLieAux.phaseB_of_surjective_perm G f hf

/-- Section 4, the examples of Phase-B groups given by the point parabolics of `PΩ⁺_16(2^f)`,
`f ≥ 2`, for every finite field of characteristic `2` with more than three elements: let `Q` be the
hyperbolic quadratic form `Σ x_i y_i` in dimension `16`, and `P` a subgroup of the commutator
subgroup of its isometry group which contains every element fixing a certain singular basis vector
(so `P` may be the stabilizer of that vector or of its line). Then `P` is a Phase-B group. In
characteristic `2` the commutator subgroup is `PΩ⁺`, and Witt's theorem makes all point parabolics
conjugate; neither fact is stated here. -/
theorem text_phaseB_parabolic (F : Type) [Field F] [Finite F] [CharP F 2] (hF : 3 < Nat.card F)
    (Q : QuadraticForm F (Fin 8 ⊕ Fin 8 → F)) (hQ : ∀ x, Q x = ∑ i, x (.inl i) * x (.inr i))
    (P : Subgroup (commutator (isometryGroup Q)))
    (hP : ∀ g : commutator (isometryGroup Q),
      (g.1.1 : Equiv.Perm (Fin 8 ⊕ Fin 8 → F)) (Pi.single (.inl 6) 1) = Pi.single (.inl 6) 1 →
        g ∈ P) :
    IsPhaseB P :=
  ParabolicAux.phaseB_stabilizer Q hF P hP hQ

/-! ## Lemma 4.1 -/

/-- Lemma 4.1(1), Simple Intersection: let `φ` map a group `G` onto a non-abelian simple group `S`,
and let `N_1, …, N_t` be normal subgroups of `G` with trivial intersection. Then `φ (N_i)` is
trivial for at least one `i`. -/
theorem lem_4_1_1 {G S : Type} [Group G] [Group S] [IsSimpleGroup S]
    (hS : ¬ ∀ a b : S, a * b = b * a) (φ : G →* S) (hφ : Function.Surjective φ) {t : ℕ}
    (N : Fin t → Subgroup G) (hN : ∀ i, (N i).Normal) (hbot : ⨅ i, N i = ⊥) :
    ∃ i, (N i).map φ = ⊥ :=
  lem_4_1_1_proved hS φ hφ N hN hbot

/-- Lemma 4.1(2), Augmentation Idempotent: let `M` be a group and `W` a finite `𝔽_p[M]`-module with
no trivial composition factor, that is, with no two invariant submodules `U < U'` such that `M`
acts trivially on `U' / U`. Then an element `ω = Σ c_g (g − 1)` of the augmentation ideal acts on
`W` as the identity. -/
theorem lem_4_1_2 (M : Type) [Group M] (p : ℕ) [Fact p.Prime] (W : Type)
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] [DistribMulAction M W]
    (hW : ∀ U U' : Submodule (ZMod p) W, (∀ (g : M), ∀ u ∈ U, g • u ∈ U) →
      (∀ (g : M), ∀ u ∈ U', g • u ∈ U') → U < U' → ∃ (g : M), ∃ u ∈ U', g • u - u ∉ U) :
    ∃ c : M →₀ ZMod p, ∀ w : W, (c.sum fun g a => a • (g • w - w)) = w :=
  lem_4_1_2_proved M p W hW

/-- Lemma 4.1(3), Solvable Outer Lift, GIVEN the odd order theorem and Schreier's conjecture (a
consequence of the classification of the finite simple groups). Let `E` be a finite non-abelian
simple group and `P` a Sylow `2`-subgroup of `E`. The normalizer
`B₀(E)` of `P` in `Aut(E)`, where `P` is seen in `Aut(E)` through the inner automorphisms, is
solvable, and it maps onto `Out(E) = Aut(E) / Inn(E)`. -/
theorem lem_4_1_3 (hFT : FeitThompson) (hOut : SchreierConjecture) (E : Type) [Group E] [Finite E]
    [IsSimpleGroup E] (hE : ¬ ∀ a b : E, a * b = b * a) (P : Sylow 2 E) :
    Group.IsSolvable (Subgroup.normalizer
      (((P : Subgroup E).map (MulAut.conj : E →* MulAut E) : Subgroup (MulAut E)) :
        Set (MulAut E))) ∧
    (Subgroup.normalizer
      (((P : Subgroup E).map (MulAut.conj : E →* MulAut E) : Subgroup (MulAut E)) :
        Set (MulAut E))).map (QuotientGroup.mk' (MulAut.conj : E →* MulAut E).range) = ⊤ :=
  lem_4_1_3_proved hFT hOut E hE P

/-! ## Theorem 4.2 -/

/-- Theorem 4.2, monolithic semisimple closure. Let `G` be a finite family of finite groups, closed
under subgroups, whose coset instances of every arity are solved by `Coh_k` for some `k`. Let `Γ`
be a finite monolithic group whose minimal normal subgroup `M` is non-abelian (so `M` is a direct
product of isomorphic non-abelian simple groups), such that `Γ / M` and every proper subgroup of
`Γ` belong to the family. Then for every arity some `Coh_k` solves the coset instances over the
family together with `Γ`. -/
theorem thm_4_2 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (M : Subgroup Γ) [M.Normal] (hM : IsMinimalNormal M)
    (hmono : ∀ N : Subgroup Γ, IsMinimalNormal N → N = M)
    (hnonab : ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : ∃ i, Nonempty (Γ ⧸ M ≃* G i))
    (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  thm_4_2_proved G hsub hsolve Γ M hM hmono hnonab hquot hproper r hr

/-! ## Corollary 4.3 -/

/-- Corollary 4.3 in a general form: let `G` be a finite family of finite groups whose coset
instances of every arity are solved by `Coh_k` for some `k`, and let `Γ` be a non-trivial finite
group without abelian minimal normal subgroup, such that every proper subgroup of `Γ` and every
quotient of `Γ` by a non-trivial normal subgroup belong to the family. Then for every arity some
`Coh_k` solves the coset instances over the family together with `Γ`. -/
theorem cor_4_3_general {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] [Nontrivial Γ]
    (hΓ : ∀ M : Subgroup Γ, IsMinimalNormal M → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (hquot : ∀ (N : Subgroup Γ) [N.Normal], N ≠ ⊥ → ∃ i, Nonempty (Γ ⧸ N ≃* G i))
    (hproper : ∀ H : Subgroup Γ, H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  cor_4_3_general_of @solves_adjoin_monolith G hsolve Γ hΓ hquot hproper r hr

/-- Corollary 4.3, wreath closure with a non-solvable top: let `S` be a finite non-abelian simple
group, `B` a group with `Inn(S) ≤ B ≤ Aut(S)`, and `P` a group of permutations of `m ≥ 1` points.
If every proper subgroup of `B ≀ P` and every quotient of `B ≀ P` by a non-trivial normal subgroup
belong to a finite family, closed under subgroups, whose coset instances of every arity are solved
by `Coh_k` for some `k`, then for every arity some `Coh_k` solves the coset instances over the
family together with `B ≀ P`. -/
theorem cor_4_3 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hS : ¬ ∀ a b : S, a * b = b * a)
    (B : Subgroup (MulAut S)) (hB : (MulAut.conj : S →* MulAut S).range ≤ B)
    (m : ℕ) (hm : 0 < m) (P : Subgroup (Equiv.Perm (Fin m)))
    (hquot : ∀ (N : Subgroup (Wreath B P)) [N.Normal], N ≠ ⊥ →
      ∃ i, Nonempty (Wreath B P ⧸ N ≃* G i))
    (hproper : ∀ H : Subgroup (Wreath B P), H ≠ ⊤ → ∃ i, Nonempty (H ≃* G i))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Wreath B P)) r k :=
  cor_4_3_of @solves_adjoin_monolith G hsub hsolve S hS B hB m hm P hquot hproper r hr

/-! ## A consequence of Theorem 3.6, Proposition 2.5(1) and Theorem 4.2

This theorem is not printed in the paper. It needs no hypothesis beyond the three standard
axioms: neither the odd order theorem nor the classification of the finite simple groups. -/

/-- Let `G` be a finite family of finite groups, closed under subgroups and quotients, in which
every non-solvable monolithic member has a non-abelian minimal normal subgroup. Then for every
arity some `Coh_k` solves the coset instances over the family. (All finite solvable groups may be
members; so may, for example, a non-abelian simple group all of whose proper subgroups are
solvable.) -/
theorem thm_sections {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hmono : ∀ i, ¬ Group.IsSolvable (G i) → ∀ M : Subgroup (G i), IsMinimalNormal M →
      (∀ N : Subgroup (G i), IsMinimalNormal N → N = M) → ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (familyClass G) r k :=
  solves_sections_of @solves_adjoin_monolith G hsub hquot hmono r hr

/-! ## Theorem 4.4 -/

/-- Theorem 4.4, Phase-A central and solvable-centralizer lifting: let `G` be a finite family of
finite Phase-A groups, closed under subgroups, whose coset instances of every arity are solved by
`Coh_k` for some `k`. Let `Γ` be a finite Phase-A group with a solvable normal subgroup `N` such
that `Γ / N` belongs to the family and `[Γ^(∞), N] = 1`. Then for every arity some `Coh_k` solves
the coset instances over the family together with `Γ`. -/
theorem thm_4_4 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hA : ∀ i, IsPhaseA (G i))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (hΓ : IsPhaseA Γ) (N : Subgroup Γ) [N.Normal]
    (hN : Group.IsSolvable N) (hquot : ∃ i, Nonempty (Γ ⧸ N ≃* G i))
    (hcomm : ⁅derivedLimit Γ, N⁆ = ⊥) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  thm_4_4_of (solves_centralizer_lift_of perfectLift_holds properSupplement_holds)
    G hsub hA hsolve Γ hΓ N hN hquot hcomm r hr

/-! ## A consequence of Theorem 3.6, Proposition 2.5(1), Theorem 4.2 and Theorem 4.4

This theorem is not printed in the paper. It needs no hypothesis beyond the three standard
axioms: neither the odd order theorem nor the classification of the finite simple groups. -/

/-- Let `G` be a finite family of finite groups, closed under subgroups and quotients, in which
the minimal normal subgroup of every non-solvable monolithic member is non-abelian or is
centralized by the derived limit of that member. Then for every arity some `Coh_k` solves the
coset instances over the family. (For example, the subgroups of a perfect central extension of a
non-abelian simple group all of whose proper subgroups are solvable, and their quotients, form
such a family.) -/
theorem thm_sections_central {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hquot : ∀ (i : ι) (N : Subgroup (G i)) [N.Normal], ∃ j, Nonempty (G i ⧸ N ≃* G j))
    (hmono : ∀ i, ¬ Group.IsSolvable (G i) → ∀ M : Subgroup (G i), IsMinimalNormal M →
      (∀ N : Subgroup (G i), IsMinimalNormal N → N = M) →
        (¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∨ ⁅derivedLimit (G i), M⁆ = ⊥)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (familyClass G) r k :=
  solves_sections_central_of @solves_adjoin_monolith
    (solves_centralizer_lift_of perfectLift_holds properSupplement_holds) G hsub hquot hmono r hr

/-! ## Corollary 4.5 -/

/-- Corollary 4.5, perfect-centralizer lifting: let `L` be a perfect normal subgroup and `Z` a
normal subgroup of `K` with `[L, L ∩ Z] = 1`. Then `[L, Z] ≤ L ∩ Z`, `[L, [L, Z]] = 1`, and
`[L, Z] = 1`. (That `Z` is solvable is not used.) -/
theorem cor_4_5 {K : Type} [Group K] (L Z : Subgroup K) [L.Normal] [Z.Normal]
    (hL : ⁅L, L⁆ = L) (h : ⁅L, L ⊓ Z⁆ = ⊥) :
    ⁅L, Z⁆ ≤ L ⊓ Z ∧ ⁅L, ⁅L, Z⁆⁆ = ⊥ ∧ ⁅L, Z⁆ = ⊥ :=
  cor_4_5_proved L Z hL h

/-- Corollary 4.5, last clause, "so the commutator hypothesis of Theorem 4.4 holds when
`L = K^(∞)`": for a finite group `K` and a normal subgroup `Z`, if `[K^(∞), K^(∞) ∩ Z] = 1`, then
`[K^(∞), Z] = 1`. -/
theorem cor_4_5_applies (K : Type) [Group K] [Finite K] (Z : Subgroup K) [Z.Normal]
    (h : ⁅derivedLimit K, derivedLimit K ⊓ Z⁆ = ⊥) : ⁅derivedLimit K, Z⁆ = ⊥ :=
  cor_4_5_applies_proved K Z h

/-! ## Lemma 4.6 -/

/-- Lemma 4.6(1), Hall-Higman centralizer: in a finite solvable group `G` with `O_p(G) = 1`, the
centralizer of `O_{p'}(G)` lies in `O_{p'}(G)`. -/
theorem lem_4_6_1 (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (h : pCore p G = ⊥) :
    Subgroup.centralizer (pPrimeCore p G : Set G) ≤ pPrimeCore p G :=
  lem_4_6_1_proved p G h

/-- Lemma 4.6(2): let `T` be a non-trivial finite solvable group with `O_p(T) = 1` and `M` a
subdirect product in `T^n`. Then `O_{p'}(M)` has non-trivial projection on every coordinate. -/
theorem lem_4_6_2 (p : ℕ) [Fact p.Prime] (T : Type) [Group T] [Finite T] [Group.IsSolvable T]
    [Nontrivial T] (hT : pCore p T = ⊥) (n : ℕ) (M : Subgroup (Fin n → T))
    (hM : ∀ x : Fin n, ∀ a : T, ∃ m ∈ M, m x = a) :
    ∀ x : Fin n, ∃ m : M, m ∈ pPrimeCore p M ∧ (m : Fin n → T) x ≠ 1 :=
  lem_4_6_2_proved p T hT n M hM

/-! ## Theorem 4.7 -/

/-- Theorem 4.7, Phase-A solvable-radical lifting under factor-commutativity: let `G` be a finite
family of finite Phase-A groups, closed under subgroups, whose coset instances of every arity are
solved by `Coh_k` for some `k`. Let `Γ` be a finite group with a solvable normal subgroup `R` such
that `Γ / R` belongs to the family. Suppose that every non-solvable subquotient `K = H / N` of `Γ`
in which the image `R_K` of `R` is non-trivial satisfies: (a) `K` is Phase A, and (b) there is a
minimal normal elementary abelian `p`-subgroup `Z ≤ R_K` of `K` such that `[K^(∞), Z] = 1`, or the
perfect lifts `J_i`, `J_{i'}` of any two distinct simple direct factors of `Soc(K / O_solv(K))`
satisfy `[J_i, J_{i'}] ≤ C_K(Z)`. Then for every arity some `Coh_k` solves the coset instances over
the family together with `Γ`. -/
theorem thm_4_7 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hA : ∀ i, IsPhaseA (G i))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (Γ : Type) [Group Γ] [Finite Γ] (R : Subgroup Γ) [R.Normal] (hR : Group.IsSolvable R)
    (hquot : ∃ i, Nonempty (Γ ⧸ R ≃* G i))
    (hsection : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], ¬ Group.IsSolvable (H ⧸ N) →
      (R.subgroupOf H).map (QuotientGroup.mk' N) ≠ ⊥ →
      IsPhaseA (H ⧸ N) ∧
        ∃ (p : ℕ) (Z : Subgroup (H ⧸ N)), p.Prime ∧ IsMinimalNormal Z ∧
          Z ≤ (R.subgroupOf H).map (QuotientGroup.mk' N) ∧
          (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧ (∀ a ∈ Z, a ^ p = 1) ∧
          (⁅derivedLimit (H ⧸ N), Z⁆ = ⊥ ∨
            FactorCommutativity (H ⧸ N) (Subgroup.centralizer (Z : Set (H ⧸ N)))))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  thm_4_7_proved G hsub hA hsolve Γ R hR hquot hsection r hr

/-! ## Corollary 4.8(1) -/

/-- Corollary 4.8(1), hereditarily `s = 1` bases: let `Γbar` be a finite Phase-A group,
whose coset instances of every arity are solved by `Coh_k` for some `k`, such that every
non-solvable subgroup `H` of `Γbar` satisfies `s(H) = 1`. Then for every finite group `Γ` with a
solvable normal subgroup `R` such that `Γ / R` is isomorphic to `Γbar`, and for every arity, some
`Coh_k` solves the coset instances over `Γ`. -/
theorem cor_4_8_1 (Γbar : Type) [Group Γbar] [Finite Γbar] (hA : IsPhaseA Γbar)
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γbar)) r' k₀)
    (hone : ∀ H : Subgroup Γbar, ¬ Group.IsSolvable H → simpleFactorCount H = 1)
    (Γ : Type) [Group Γ] [Finite Γ] (R : Subgroup Γ) [R.Normal] (hR : Group.IsSolvable R)
    (hquot : Nonempty (Γ ⧸ R ≃* Γbar)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k :=
  cor_4_8_1_of @thm_4_7 Γbar hA hsolve hone Γ R hR hquot r hr

/-! ## Corollary 4.8(2) -/

/-- Corollary 4.8(2), solvable-top wreath towers: let `G` be a finite Phase-A group such that, for
every arity, some `Coh_k` solves the coset instances over the subgroups of `G`, and let `r₀` be a
prime such that every perfect subgroup `L` of `G` satisfies `[J_i(L), J_{i'}(L)] ≤ O_{r₀}(L)` for
all `i ≠ i'`. Then for every solvable group `Q` of permutations of a finite non-empty set `Ω`, every
quotient `(G ≀_Ω Q) / N` with `N ≤ O_solv(G)^Ω`, and every arity, some `Coh_k` solves the coset
instances over that quotient. -/
theorem cor_4_8_2 (G : Type) [Group G] [Finite G] (hA : IsPhaseA G)
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup G, Nonempty (K ≃* H)) r' k₀)
    (r₀ : ℕ) [Fact r₀.Prime]
    (hfc : ∀ L : Subgroup G, ⁅L, L⁆ = L → FactorCommutativity L (pCore r₀ L))
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (N : Subgroup (Wreath G Q)) [N.Normal]
    (hN : N ≤ (Subgroup.pi Set.univ fun _ : Ω => solvRadical G).map SemidirectProduct.inl)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath G Q ⧸ N)) r k :=
  cor_4_8_2_proved G hA hsolve r₀ hfc Ω Q hQ N hN r hr

/-! ## Lemma 4.9 -/

/-- Lemma 4.9, first sentence, subgroups: a subgroup of a Phase-A group is Phase A. -/
theorem lem_4_9_subgroup (K : Type) [Group K] (hK : IsPhaseA K) (H : Subgroup K) :
    IsPhaseA H :=
  lem_4_9_subgroup_proved K hK H

/-- Lemma 4.9, first sentence, quotients: a quotient of a finite Phase-A group is Phase A. -/
theorem lem_4_9_quotient (K : Type) [Group K] [Finite K] (hK : IsPhaseA K) (N : Subgroup K)
    [N.Normal] : IsPhaseA (K ⧸ N) :=
  lem_4_9_quotient_proved K hK N

/-- Lemma 4.9, first sentence, finite subdirect products: every subgroup of a finite direct product
of finite Phase-A groups is Phase A (a subdirect product is such a subgroup). -/
theorem lem_4_9_subdirect {ι : Type} [Finite ι] (P : ι → Type) [∀ i, Group (P i)]
    [∀ i, Finite (P i)] (hP : ∀ i, IsPhaseA (P i)) (D : Subgroup (∀ i, P i)) : IsPhaseA D :=
  lem_4_9_subdirect_proved P hP D

/-- Lemma 4.9, first sentence, extensions by solvable normal subgroups: a finite group with a
solvable normal subgroup `N` and Phase-A quotient by `N` is Phase A. -/
theorem lem_4_9_extension (K : Type) [Group K] [Finite K] (N : Subgroup K) [N.Normal]
    (hN : Group.IsSolvable N) (hK : IsPhaseA (K ⧸ N)) : IsPhaseA K :=
  lem_4_9_extension_proved K N hN hK

/-- Lemma 4.9, "hence every Phase-B group admits a monolithic Phase-B quotient with non-abelian
monolith". -/
theorem lem_4_9_monolithic_quotient (K : Type) [Group K] [Finite K] (hB : IsPhaseB K) :
    ∃ (N : Subgroup K) (_ : N.Normal), IsPhaseB (K ⧸ N) ∧
      ∃ M : Subgroup (K ⧸ N), IsMinimalNormal M ∧
        (∀ M' : Subgroup (K ⧸ N), IsMinimalNormal M' → M' = M) ∧
        ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a :=
  lem_4_9_monolithic_quotient_proved K hB

/-- Lemma 4.9, Phase-A / Phase-B decoupling: let `K̃` be a finite monolithic Phase-B group whose
minimal normal subgroup `M̃` is non-abelian, `P` a finite Phase-A group, and `D` a subdirect product
in `K̃ × P`. Then `M̃ × {1}` lies in `D`. -/
theorem lem_4_9_decoupling (Kt P : Type) [Group Kt] [Finite Kt] [Group P] [Finite P]
    (hB : IsPhaseB Kt) (Mt : Subgroup Kt) (hMt : IsMinimalNormal Mt)
    (hmono : ∀ N : Subgroup Kt, IsMinimalNormal N → N = Mt)
    (hnonab : ¬ ∀ a ∈ Mt, ∀ b ∈ Mt, a * b = b * a) (hP : IsPhaseA P)
    (D : Subgroup (Kt × P)) (h₁ : ∀ a : Kt, ∃ d ∈ D, d.1 = a) (h₂ : ∀ b : P, ∃ d ∈ D, d.2 = b) :
    ∀ m ∈ Mt, ((m, 1) : Kt × P) ∈ D :=
  lem_4_9_decoupling_proved Kt P hB Mt hMt hmono hnonab hP D h₁ h₂

/-! ## Theorem 4.10 -/

/-- Theorem 4.10, slot-central abelian lifting over Phase-B groups. Let `G` be a finite family of
finite groups, closed under subgroups, whose coset instances of every arity are solved by `Coh_k`
for some `k`; its Phase-A members form the class `F_A`, the others are its Phase-B members. Let `K`
be a finite group with an abelian normal subgroup `Z` such that `K / Z` and every proper subgroup
of `K` belong to the family. Suppose that `K` and every Phase-B member carry slot data (normal
subgroups `N_j` and `A`), with `Z ≤ N^tot ∩ A` in `K`, such that: (1) every slot quotient is a
monolithic Phase-B group with non-abelian monolith, and no slot quotient of any of these groups is a
quotient of a slot quotient taken modulo its monolith; (2) the quotient by `A` lies in `F_A` and
`N^tot ∩ A` is solvable; (3) `[L_j, Z] = 1` for every perfect monolith lift `L_j` of `K`; (4) there
is one supplement `Q t` of the monolith in each isomorphism type `T t` of slot quotient such that
every joint preimage of the supplements lies in `F_A`. Then for every arity some `Coh_k` solves the
coset instances over the family together with `K`. -/
theorem thm_4_10 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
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
      (fun (K' : Type) [Group K'] => familyClass G K' ∨ Nonempty (K' ≃* K)) r k :=
  thm_4_10_proved G hsub hsolve K Z hZ hquot hproper S SK hZK hS hSK hnq hnqK hnqKK hcentral T Q
    hT hQ hcover hcoverK r hr

/-! ## Theorem 4.11 -/

/-- Theorem 4.11, `p`-group extensions over Phase-B groups. Let `p` be a prime and `Γ` a finite
group such that, for every arity, some `Coh_k` solves the coset instances over the subgroups of
`Γ`. Fix one supplement `Q t` of the socle in each of a set of pairwise non-isomorphic model groups
`T t`. Suppose that: (H1) for every finite family `A` of finite Phase-A groups, closed under
subgroups, solved at every arity and containing all Phase-A subquotients of `Γ`, there is a finite
family `F`, closed under subgroups and solved at every arity, which contains `A` and the subgroups
of `Γ`, whose Phase-A members lie in `A`, and whose Phase-B members satisfy (H3) over `A`; (H2)
every Phase-A subquotient `L` of `Γ` satisfies `[J_i, J_i'] ≤ O_p(L)` for the perfect lifts of
distinct simple direct factors; (H3) every Phase-B subquotient of `Γ` carries slot data satisfying
the conditions of `SlotData.Hypothesis3`, with joint preimages of the supplements that are Phase A.
Then for every finite group `G` with a normal `p`-subgroup `P` such that `G / P` is isomorphic to
`Γ`, and for every arity, some `Coh_k` solves the coset instances over `G`. -/
theorem thm_4_11 (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ]
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ,
      CohSolves (fun (K : Type) [Group K] => ∃ H : Subgroup Γ, Nonempty (K ≃* H)) r' k₀)
    {τ : Type} (T : τ → Type) [∀ t, Group (T t)] (Q : ∀ t, Subgroup (T t))
    (hT : ∀ t t', Nonempty (T t ≃* T t') → t = t')
    (hQ : ∀ t, socle (T t) ⊔ Q t = ⊤)
    (h1 : ∀ {ι : Type} [Finite ι] (A : ι → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)],
      (∀ (i : ι) (H : Subgroup (A i)), ∃ j, Nonempty (H ≃* A j)) → (∀ i, IsPhaseA (A i)) →
      (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass A) r' k₀) →
      (∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
        ∃ i, Nonempty (H ⧸ N ≃* A i)) →
      ∃ (κ : Type) (_ : Finite κ) (F : κ → Type) (_ : ∀ j, Group (F j)) (_ : ∀ j, Finite (F j)),
        (∀ (j : κ) (H : Subgroup (F j)), ∃ j', Nonempty (H ≃* F j')) ∧
        (∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass F) r' k₀) ∧
        (∀ i, ∃ j, Nonempty (A i ≃* F j)) ∧
        (∀ j, IsPhaseA (F j) → ∃ i, Nonempty (F j ≃* A i)) ∧
        (∀ H : Subgroup Γ, ∃ j, Nonempty (H ≃* F j)) ∧
        (∀ j, IsPhaseB (F j) → HasStructuredSlots (F j) p (familyClass A) T Q))
    (h2 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseA (H ⧸ N) →
      FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)))
    (h3 : ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsPhaseB (H ⧸ N) →
      HasStructuredSlots (H ⧸ N) p (fun (X : Type) [Group X] => IsPhaseA X) T Q)
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  thm_4_11_of @thm_4_10 noncentral_step_proved p Γ hsolve T Q hT hQ h1 h2 G P hP hquot r hr

/-! ## Theorem 5.1(1) -/

/-- Theorem 5.1(1), central `p'`-stability: let `L` and `L̂` be finite perfect groups and
`f : L̂ → L` a surjection whose kernel is central of order prime to `p`. Then factor-commutativity
modulo `O_p` holds in `L` if and only if it holds in `L̂`. (The printed setting, `L` inside a
product of linear groups modulo a central subgroup, is not used.) -/
theorem thm_5_1_1 (p : ℕ) [Fact p.Prime] (L Lh : Type) [Group L] [Finite L] [Group Lh] [Finite Lh]
    (hL : commutator L = ⊤) (hLh : commutator Lh = ⊤) (f : Lh →* L)
    (hf : Function.Surjective f) (hcentral : f.ker ≤ Subgroup.center Lh)
    (hp : (Nat.card f.ker).Coprime p) :
    FactorCommutativity L (pCore p L) ↔ FactorCommutativity Lh (pCore p Lh) :=
  thm_5_1_1_proved p L Lh hL hLh f hf hcentral hp

/-! ## Theorem 5.1(2) -/

/-- Theorem 5.1(2), universal dimension-`15` factor-commutativity: let `p` be a prime, `Z₀` a
central subgroup of a product of general linear groups of degrees at most `15` over the algebraic
closure of `F_p`, all of whose elements have order prime to `p`, and `L` a finite perfect subgroup
of the quotient. Then the perfect lifts of two distinct simple direct factors of
`Soc(L / O_solv(L))` have their commutator in `O_p(L)`. -/
theorem thm_5_1_2 (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ) (hn : ∀ j, n j ≤ 15)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) : FactorCommutativity L (pCore p L) :=
  thm_5_1_2_proved p m n hn Z₀ hZc hZp L hL

/-! ## Theorem 5.1(3) -/

/-- Theorem 5.1(3), odd characteristic, GIVEN Schreier's conjecture (a consequence of the
classification of the finite simple groups): for a finite field `F` of odd characteristic,
`n ≤ 14` and a quadratic form `Q` on `F^n` with non-degenerate polar form, every subgroup of the
group `ΓO(F^n, Q)` of semisimilarities of `Q` is a Phase-A group. -/
theorem thm_5_1_3_odd (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (n : ℕ) (hn : n ≤ 14) (Q : QuadraticForm F (Fin n → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (semisimilarityGroup Q)) : IsPhaseA H :=
  thm_5_1_3_odd_proved hOut F hF n hn Q hQ H

/-- Theorem 5.1(3), characteristic `2`: for a finite field `F` of characteristic `2` and a
quadratic form `Q` on `F^10` with non-degenerate polar form, every group `H` of isometries of `Q`
has at most four simple direct factors in `Soc(H / O_solv(H))`. (The isometry group contains
`Ω^±(10, 2^f)`.) -/
theorem thm_5_1_3_even (F : Type) [Field F] [Finite F] [CharP F 2]
    (Q : QuadraticForm F (Fin 10 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : simpleFactorCount H ≤ 4 :=
  thm_5_1_3_even_proved F Q hQ H

/-- Theorem 5.1(3), characteristic `2`, the Phase-A conclusion, GIVEN Schreier's conjecture (a
consequence of the classification of the finite simple groups): every group of isometries of such
a form is a Phase-A group. -/
theorem thm_5_1_3_even_phaseA (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    [CharP F 2] (Q : QuadraticForm F (Fin 10 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (isometryGroup Q)) : IsPhaseA H :=
  thm_5_1_3_even_phaseA_proved hOut F Q hQ H

/-- Theorem 5.1(3), sharpness at dimension `15`: for a finite field `F` of odd characteristic with
at least five elements there are quadratic forms on `F^3` and on `F^15` with non-degenerate polar
forms such that, with `Ω` the commutator subgroup of the isometry group, the wreath product
`Ω_3 ≀ A_5` is a Phase-B group and embeds into `Ω_15`. -/
theorem thm_5_1_3_sharp (F : Type) [Field F] [Finite F] (hF : ringChar F ≠ 2)
    (h5 : 5 ≤ Nat.card F) :
    ∃ (Q₃ : QuadraticForm F (Fin 3 → F)) (Q₁₅ : QuadraticForm F (Fin 15 → F)),
      (QuadraticMap.polarBilin Q₃).Nondegenerate ∧
      (QuadraticMap.polarBilin Q₁₅).Nondegenerate ∧
      IsPhaseB (Wreath (commutator (isometryGroup Q₃)) (alternatingGroup (Fin 5))) ∧
      ∃ f : Wreath (commutator (isometryGroup Q₃)) (alternatingGroup (Fin 5)) →*
          isometryGroup Q₁₅,
        Function.Injective f ∧ f.range ≤ commutator (isometryGroup Q₁₅) :=
  thm_5_1_3_sharp_proved F hF h5

/-! ## Theorem 5.2(1) -/

/-- Theorem 5.2(1), the set-up: on `W = M_2(F_4)` the map `Q X = Tr_{F_4/F_2} (det X)` is a
quadratic form over `F_2` (its polar form is biadditive) that is non-degenerate and vanishes on a
subgroup of order `16` (so its Arf invariant is `0`); the action `X ↦ A X B⁻¹` of
`SL_2(4) × SL_2(4)` preserves it and is faithful; and `SL_2(4)` is isomorphic to `A_5`. -/
theorem thm_5_2_1_form (Q : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) → ZMod 2)
    (hQ : ∀ X, Q X = Algebra.trace (ZMod 2) (GaloisField 2 2) X.det) :
    (∀ X X' Y, Q (X + X' + Y) + Q (X + X') + Q Y =
      (Q (X + Y) + Q X + Q Y) + (Q (X' + Y) + Q X' + Q Y)) ∧
    (∀ X, (∀ Y, Q (X + Y) = Q X + Q Y) → X = 0) ∧
    (∃ W : AddSubgroup (Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
      Nat.card W = 16 ∧ ∀ X ∈ W, Q X = 0) ∧
    (∀ (A B : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2)) X,
      Q (A.1 * X * (B⁻¹).1) = Q X) ∧
    (∀ A B : Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2),
      (∀ X, A.1 * X * (B⁻¹).1 = X) → A = 1 ∧ B = 1) ∧
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2) ≃* A5) :=
  SharpDim16.form16 Q hQ

/-- Theorem 5.2(1), the counterexample at dimension `16` in every odd characteristic. For every odd
prime `p` there is a subgroup `L` of `GL(16, F_p)` whose elements are orthogonal for the form
`Σ x_i²` and have determinant `1`, such that `L` is perfect and `O_p(L) = 1`; the solvable radical
`E` of `L` has order `2^9`, the centre of `E` has order `2` and is the commutator subgroup of `E`,
every square of `E` lies in the centre, and `E` has an elementary abelian subgroup of order `2^5`
(so `E` is the extraspecial group `2^{1+8}` of plus type); `L / E` is isomorphic to `A_5 × A_5`; the
socle of `L` modulo its solvable radical has two simple direct factors, and the perfect lifts of two
distinct ones have commutator `E`; so factor-commutativity modulo `O_p` fails in `L`. Moreover `L`
is the lift along `E` of the action of `thm_5_2_1_form`: there are an isomorphism `q` of `L / E`
with `SL_2(4) × SL_2(4)` and a surjective additive map `w` of `E` onto `M_2(F_4)` with kernel the
centre of `E`, such that conjugation by `g` becomes `X ↦ A X B⁻¹` with `(A, B) = q(g)`, and an
element `x` of `E` has `x² = 1` exactly when `Tr (det (w x)) = 0`. -/
theorem thm_5_2_1 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ L : Subgroup (Matrix.GeneralLinearGroup (Fin 16) (ZMod p)),
      (∀ g ∈ L, Matrix.transpose (g : Matrix (Fin 16) (Fin 16) (ZMod p)) *
          (g : Matrix (Fin 16) (Fin 16) (ZMod p)) = 1 ∧
        Matrix.det (g : Matrix (Fin 16) (Fin 16) (ZMod p)) = 1) ∧
      commutator L = ⊤ ∧
      pCore p L = ⊥ ∧
      Nat.card (solvRadical L) = 2 ^ 9 ∧
      Nat.card (Subgroup.center (solvRadical L)) = 2 ∧
      commutator (solvRadical L) = Subgroup.center (solvRadical L) ∧
      (∀ x : solvRadical L, x ^ 2 ∈ Subgroup.center (solvRadical L)) ∧
      (∃ A : Subgroup (solvRadical L), (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        Nat.card A = 2 ^ 5) ∧
      Nonempty (L ⧸ solvRadical L ≃* A5 × A5) ∧
      Nat.card (socleFactors (L ⧸ solvRadical L)) = 2 ∧
      (∀ F ∈ socleFactors (L ⧸ solvRadical L), ∀ F' ∈ socleFactors (L ⧸ solvRadical L),
        F ≠ F' → ⁅perfectLift L F, perfectLift L F'⁆ = solvRadical L) ∧
      ¬ FactorCommutativity L (pCore p L) ∧
      ∃ (q : L ⧸ solvRadical L ≃*
            Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2) ×
              Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2))
          (w : solvRadical L → Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
        Function.Surjective w ∧ (∀ x y, w (x * y) = w x + w y) ∧
        (∀ x, w x = 0 ↔ x ∈ Subgroup.center (solvRadical L)) ∧
        (∀ (g : L) (x y : solvRadical L), (y : L) = g * (x : L) * g⁻¹ →
          w y = (q (QuotientGroup.mk g)).1.1 * w x * ((q (QuotientGroup.mk g)).2⁻¹).1) ∧
        ∀ x : solvRadical L, x ^ 2 = 1 ↔
          Algebra.trace (ZMod 2) (GaloisField 2 2) (w x).det = 0 :=
  thm_5_2_1_proved p hp

/-! ## Theorem 5.2(2) and (3) -/

/-- Theorem 5.2(2), the only obstruction up to dimension `19`: let `L` be a finite perfect
irreducible linear group of dimension `d ≤ 19` over the algebraic closure of `F_p` with
`O_p(L) = 1`, in which factor-commutativity fails. Then `p` is odd, `d = 16`, and `L` has a normal
extraspecial subgroup `E` of order `2^9` and of plus type (it has an elementary abelian subgroup of
order `2^5`) with `E ∩ Z(L) = Z(E)` and `L / (E Z(L))` isomorphic to `A₅ × A₅`. -/
theorem thm_5_2_2 (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 19)
    (L : Subgroup (Matrix.GeneralLinearGroup (Fin d) (AlgebraicClosure (ZMod p)))) [Finite L]
    (hirr : ∀ W : Submodule (AlgebraicClosure (ZMod p)) (Fin d → AlgebraicClosure (ZMod p)),
      (∀ g ∈ L, ∀ w ∈ W, Matrix.mulVec
        (g : Matrix (Fin d) (Fin d) (AlgebraicClosure (ZMod p))) w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hL : commutator L = ⊤) (hO : pCore p L = ⊥) (hJ : ¬ FactorCommutativity L ⊥) :
    p ≠ 2 ∧ d = 16 ∧ ∃ (E : Subgroup L) (_ : E.Normal),
      Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧ commutator E = Subgroup.center E ∧
      (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
      (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        Nat.card A = 2 ^ 5) ∧
      E ⊓ Subgroup.center L = (Subgroup.center E).map E.subtype ∧
      Nonempty (L ⧸ (E ⊔ Subgroup.center L) ≃* A5 × A5) :=
  thm_5_2_2_proved p d hd L hirr hL hO hJ

/-- Theorem 5.2(3) for `ΓSp(16, q)`, `q` odd: let `H` be a group of semisimilarities of a
non-degenerate alternating form in dimension `16`. Then factor-commutativity holds modulo `O_p` in
every quotient `H / N`, and no such quotient is isomorphic to a finite group in which it fails. -/
theorem thm_5_2_3_symplectic (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type) [Field F] [Finite F]
    [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup (symplecticSemisimilarityGroup B)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) ∧
      ∀ (L : Type) [Group L] [Finite L], ¬ FactorCommutativity L (pCore p L) →
        ¬ Nonempty (H ⧸ N ≃* L) :=
  thm_5_2_3_symplectic_of OrthoAux.coreAll
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2 p d hd L hirr hL hO hJ) p hp F B hB halt H N

/-- Theorem 5.2(3) for `ΓO⁻(16, q)`, `q` odd: let `H` be a group of semisimilarities of a
non-degenerate quadratic form in dimension `16` whose totally singular subspaces have dimension
less than `8` (minus type). Then factor-commutativity holds modulo `O_p` in every quotient `H / N`,
and no such quotient is isomorphic to a finite group in which it fails. -/
theorem thm_5_2_3_orthogonal (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type) [Field F] [Finite F]
    [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (H : Subgroup (semisimilarityGroup Q)) (N : Subgroup H) [N.Normal] :
    FactorCommutativity (H ⧸ N) (pCore p (H ⧸ N)) ∧
      ∀ (L : Type) [Group L] [Finite L], ¬ FactorCommutativity L (pCore p L) →
        ¬ Nonempty (H ⧸ N ≃* L) :=
  thm_5_2_3_orthogonal_of OrthoAux.coreAll
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2 p d hd L hirr hL hO hJ) p hp F Q hQ hminus H N

/-! ## Theorem 1.2(2), uniqueness -/

/-- Theorem 1.2(2), the only obstruction up to dimension `19`, in the form with a product of
general linear groups: let `Z₀` be a central subgroup of a product of general linear groups of
degrees at most `19` over the algebraic closure of `F_p`, all of whose elements have order prime to
`p`, and `L` a finite perfect subgroup of the quotient in which factor-commutativity fails. Then
`p` is odd, and for a perfect subgroup `L̂` of the product which maps onto `L`, some coordinate has
a subquotient of dimension `16` on which `L̂` acts through an irreducible perfect group `M` with
`O_p(M) = 1` in which factor-commutativity fails; and `M` has the structure of Theorem 5.2(2): a
normal extraspecial subgroup `E` of order `2^9` and of plus type with `E ∩ Z(M) = Z(E)` and
`M / (E Z(M))` isomorphic to `A₅ × A₅`. -/
theorem thm_1_2_2_unique (p : ℕ) [Fact p.Prime] (m : ℕ) (n : Fin m → ℕ) (hn : ∀ j, n j ≤ 19)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime p)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) (hJ : ¬ FactorCommutativity L (pCore p L)) :
    p ≠ 2 ∧ ∃ (j : Fin m)
      (Lh : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod p))))
      (M : Subgroup (Matrix.GeneralLinearGroup (Fin 16) (AlgebraicClosure (ZMod p))))
      (_ : Finite M) (f : Lh →* M)
      (W : Submodule (AlgebraicClosure (ZMod p)) (Fin (n j) → AlgebraicClosure (ZMod p)))
      (q : W →ₗ[AlgebraicClosure (ZMod p)] (Fin 16 → AlgebraicClosure (ZMod p))),
      Lh.map (QuotientGroup.mk' Z₀) = L ∧ commutator Lh = ⊤ ∧ Function.Surjective f ∧
      Function.Surjective q ∧
      (∀ (g : Lh) (w : W), ∃ hw : Matrix.mulVec
          (((g : ∀ i, Matrix.GeneralLinearGroup (Fin (n i)) (AlgebraicClosure (ZMod p))) j :
            Matrix (Fin (n j)) (Fin (n j)) (AlgebraicClosure (ZMod p))))
          (w : Fin (n j) → AlgebraicClosure (ZMod p)) ∈ W,
        q (Subtype.mk _ hw) = Matrix.mulVec
          (((f g : Matrix.GeneralLinearGroup (Fin 16) (AlgebraicClosure (ZMod p))) :
            Matrix (Fin 16) (Fin 16) (AlgebraicClosure (ZMod p)))) (q w)) ∧
      (∀ U : Submodule (AlgebraicClosure (ZMod p)) (Fin 16 → AlgebraicClosure (ZMod p)),
        (∀ g ∈ M, ∀ u ∈ U, Matrix.mulVec
          (g : Matrix (Fin 16) (Fin 16) (AlgebraicClosure (ZMod p))) u ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      commutator M = ⊤ ∧ pCore p M = ⊥ ∧ ¬ FactorCommutativity M ⊥ ∧
      ∃ (E : Subgroup M) (_ : E.Normal),
        Nat.card E = 2 ^ 9 ∧ Nat.card (Subgroup.center E) = 2 ∧
        commutator E = Subgroup.center E ∧ (∀ x : E, x ^ 2 ∈ Subgroup.center E) ∧
        (∃ A : Subgroup E, (∀ a ∈ A, a ^ 2 = 1) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
          Nat.card A = 2 ^ 5) ∧
        E ⊓ Subgroup.center M = (Subgroup.center E).map E.subtype ∧
        Nonempty (M ⧸ (E ⊔ Subgroup.center M) ≃* A5 × A5) :=
  thm_1_2_2_unique_proved p m n hn Z₀ hZc hZp L hL hJ

/-! ## Theorem 5.3(1) -/

/-- Theorem 5.3(1), factor-commutativity up to dimension `24` in characteristic `2`: let `Z₀` be a
central subgroup of odd order elements in a product of general linear groups of degrees at most
`24` over the algebraic closure of `F_2`, and `L` a finite perfect subgroup of the quotient. Then
the perfect lifts of two distinct simple direct factors of `Soc(L / O_solv(L))` have their
commutator in `O_2(L)`. -/
theorem thm_5_3_1 (m : ℕ) (n : Fin m → ℕ) (hn : ∀ j, n j ≤ 24)
    (Z₀ : Subgroup (∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod 2))))
    [Z₀.Normal] (hZc : Z₀ ≤ Subgroup.center _) (hZp : ∀ z ∈ Z₀, (orderOf z).Coprime 2)
    (L : Subgroup
      ((∀ j, Matrix.GeneralLinearGroup (Fin (n j)) (AlgebraicClosure (ZMod 2))) ⧸ Z₀))
    [Finite L] (hL : commutator L = ⊤) : FactorCommutativity L (pCore 2 L) :=
  thm_5_3_1_proved m n hn Z₀ hZc hZp L hL

/-! ## Theorem 5.3(2) -/

/-- Theorem 5.3(2), sharpness at dimension `25` in characteristic `2`. Let `U` be the tensor square
of the deleted permutation module of `A_5` over `F_3`, and `L_25 = U ⋊ (A_5 × A_5)`. Then `U` has
`3^16` elements and no submodule other than `0` and `U` preserved by `A_5 × A_5`; `L_25` embeds in
`C_3 ≀ (A_5 × A_5)`, with `A_5 × A_5` acting on the `25` points coordinatewise, and this group
embeds in `GL(25, F̄_2)`; `L_25` is perfect and has `O_2(L_25) = 1`; the socle of `L_25` modulo its
solvable radical has exactly two simple direct factors, and the perfect lifts of two distinct ones
have commutator `U`; so factor-commutativity modulo `O_2` fails in `L_25`. -/
theorem thm_5_3_2 :
    Nat.card deletedSquare = 3 ^ 16 ∧
    (∀ W : Submodule (ZMod 3) deletedSquare,
      (∀ g : A5 × A5, ∀ u ∈ W, deletedSquareSMul g u ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∃ Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5)),
      (∃ e : A5 × A5 ≃* Q, ∀ g x, (e g).1 x = (g.1.1 x.1, g.2.1 x.2)) ∧
      (∃ f : L25 →* Wreath (Multiplicative (ZMod 3)) Q, Function.Injective f) ∧
      ∃ h : Wreath (Multiplicative (ZMod 3)) Q →*
          Matrix.GeneralLinearGroup (Fin 25) (AlgebraicClosure (ZMod 2)),
        Function.Injective h) ∧
    commutator L25 = ⊤ ∧
    pCore 2 L25 = ⊥ ∧
    Nat.card (socleFactors (L25 ⧸ solvRadical L25)) = 2 ∧
    (∀ E ∈ socleFactors (L25 ⧸ solvRadical L25), ∀ E' ∈ socleFactors (L25 ⧸ solvRadical L25),
      E ≠ E' → ⁅perfectLift L25 E, perfectLift L25 E'⁆ =
        (SemidirectProduct.inl : Multiplicative deletedSquare →* L25).range) ∧
    ¬ FactorCommutativity L25 (pCore 2 L25) :=
  thm_5_3_2_proved

/-- Theorem 5.3(2), "`U := V_4 ⊗ V_4`": the module `U` of the functions on `Fin 5 × Fin 5` with
vanishing row and column sums is the tensor square of the deleted permutation module `V_4` of `A_5`
over `F_3`, by the map `v ⊗ w ↦ ((i, j) ↦ v i * w j)`. -/
theorem thm_5_3_2_tensor :
    ∃ e : TensorProduct (ZMod 3) deletedPerm deletedPerm ≃ₗ[ZMod 3] deletedSquare,
      ∀ (v w : deletedPerm) (x : Fin 5 × Fin 5),
        (e (TensorProduct.tmul (ZMod 3) v w)).1 x = v.1 x.1 * w.1 x.2 :=
  SharpDim25.deletedSquare_tensor

/-- Theorem 1.2(3), "`L_25 := 3^16 : (A_5 × A_5) ≤ C_3 ≀ (A_5 × A_5) ≤ GL(25, F̄_2)` (realized over
`F_4`)": the printed chain, with the field of four elements in the place of the algebraic closure.
Theorem 5.3(2) gives the other properties of `L_25`. -/
theorem thm_1_2_3_realized :
    ∃ Q : Subgroup (Equiv.Perm (Fin 5 × Fin 5)),
      (∃ e : A5 × A5 ≃* Q, ∀ g x, (e g).1 x = (g.1.1 x.1, g.2.1 x.2)) ∧
      (∃ f : L25 →* Wreath (Multiplicative (ZMod 3)) Q, Function.Injective f) ∧
      ∃ h : Wreath (Multiplicative (ZMod 3)) Q →*
          Matrix.GeneralLinearGroup (Fin 25) (GaloisField 2 2),
        Function.Injective h :=
  thm_1_2_3_realized_proved

/-! ## Lemma 5.4(1) -/

/-- Lemma 5.4(1), direct-power transfer: let `G₀` be a finite group all of whose perfect subgroups
satisfy factor-commutativity modulo `O_p`. Then every perfect subgroup of every finite direct power
of `G₀` satisfies it. -/
theorem lem_5_4_1 (p : ℕ) [Fact p.Prime] (G₀ : Type) [Group G₀] [Finite G₀]
    (h : ∀ H : Subgroup G₀, ⁅H, H⁆ = H → FactorCommutativity H (pCore p H))
    (Ω : Type) [Finite Ω] (L : Subgroup (Ω → G₀)) (hL : ⁅L, L⁆ = L) :
    FactorCommutativity L (pCore p L) :=
  lem_5_4_1_proved p G₀ h Ω L hL

/-! ## Lemma 5.4(2), the bounds -/

/-- Lemma 5.4(2), the first bound: "Let `L ≤ S_n` be a finite perfect subgroup. Then
`[J_i, J_i'] = {1}` for all `i ≠ i'` and all `n ≤ 39`". -/
theorem lem_5_4_2_bound39 (n : ℕ) (hn : n ≤ 39) (L : Subgroup (Equiv.Perm (Fin n)))
    (hL : commutator L = ⊤) : FactorCommutativity L ⊥ :=
  lem_5_4_2_bound39_proved n hn L

/-- Lemma 5.4(2), the second bound: "and `[J_i, J_i'] ≤ O_2(L)` for all `i ≠ i'` and all
`n ≤ 64`". -/
theorem lem_5_4_2_bound64 (n : ℕ) (hn : n ≤ 64) (L : Subgroup (Equiv.Perm (Fin n)))
    (hL : commutator L = ⊤) : FactorCommutativity L (pCore 2 L) :=
  lem_5_4_2_bound64_proved n hn L

/-! ## Lemma 5.4(2), sharpness at `n = 40` -/

/-- Lemma 5.4(2), "sharp at `n = 40` via `L_40 := 2^12 : (SL_3(2) × A_5) < AGL_3(2) ≀ A_5`":
factor-commutativity fails in a perfect subgroup of the symmetric group of degree `40`. The `40`
points are read, through a bijection `e`, as the pairs `(x, i)` of a vector `x` of `F_2^3` and an
index `i` among five. There is a subgroup `L` of `S_40` each element of which maps `(x, i)` to
`(A_i x + b_i, σ i)`, with `A_i` in `GL_3(F_2)`, `b_i` in `F_2^3` and `σ` in `A_5` (so `L` lies in
`AGL_3(2) ≀ A_5`), such that: `L` is perfect; the solvable radical `N` of `L` has order `2^12`, is
elementary abelian, equals `O_2(L)` and has a complement in `L` (the extension splits); `L / N` is
isomorphic to `SL_3(2) × A_5`; the socle of `L / N` has two simple direct factors, and the perfect
lifts of two distinct ones have commutator `N`; so factor-commutativity (even in the sense "the two
lifts commute") fails in `L`. -/
theorem lem_5_4_2_sharp :
    ∃ (L : Subgroup (Equiv.Perm (Fin 40))) (e : Fin 40 ≃ (Fin 3 → ZMod 2) × Fin 5),
      (∀ g ∈ L, ∃ (σ : alternatingGroup (Fin 5))
          (A : Fin 5 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
          (b : Fin 5 → Fin 3 → ZMod 2),
        ∀ x i, e (g (e.symm (x, i))) =
          (Matrix.mulVec (A i : Matrix (Fin 3) (Fin 3) (ZMod 2)) x + b i, σ.1 i)) ∧
      commutator L = ⊤ ∧
      Nat.card (solvRadical L) = 2 ^ 12 ∧
      (∀ x ∈ solvRadical L, x ^ 2 = 1) ∧
      (∀ x ∈ solvRadical L, ∀ y ∈ solvRadical L, x * y = y * x) ∧
      pCore 2 L = solvRadical L ∧
      (∃ H : Subgroup L, H ⊓ solvRadical L = ⊥ ∧ H ⊔ solvRadical L = ⊤) ∧
      Nonempty (L ⧸ solvRadical L ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) × A5) ∧
      Nat.card (socleFactors (L ⧸ solvRadical L)) = 2 ∧
      (∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
        E ≠ E' → ⁅perfectLift L E, perfectLift L E'⁆ = solvRadical L) ∧
      ¬ FactorCommutativity L ⊥ :=
  lem_5_4_2_sharp_proved

/-! ## Lemma 5.4(4), case (a) -/

/-- Lemma 5.4(4), case (a) (a Phase-B simple factor), given Schreier's conjecture: let `H` be a
group of semilinear maps of `F_q^d` with `d ≤ 24`, and `L` a perfect normal subgroup of `H` with
`L / O_solv(L)` isomorphic to a power of a simple Phase-B group `S`. Then `[L, R] ≤ O_p(H)` for
every normal subgroup `R` of `H` with `L ∩ R ≤ O_solv(H)`. The groups of semisimilarities of
dimension `16` are groups of semilinear maps (the next two theorems), so this covers all the
printed cases. -/
theorem lem_5_4_4a (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 24) (F : Type) [Field F] [Finite F] [CharP F p]
    (H : Subgroup (semilinearGroup F (Fin d → F))) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (hS : IsPhaseB S) (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (R : Subgroup H) [R.Normal]
    (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H :=
  lem_5_4_4a_proved hOut p d hd F H L hL S hS t e R hR

/-- Semisimilarities of a bilinear form are semilinear maps (used to apply `lem_5_4_4a` to
`ΓSp(16, q)`; not a printed claim). -/
theorem lem_5_4_4a_symplectic_le {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) :
    symplecticSemisimilarityGroup B ≤ semilinearGroup F V :=
  symplecticSemisimilarity_le_semilinear B

/-- Semisimilarities of a quadratic form are semilinear maps (used to apply `lem_5_4_4a` to
`ΓO⁻(16, q)`; not a printed claim). -/
theorem lem_5_4_4a_orthogonal_le {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : semisimilarityGroup Q ≤ semilinearGroup F V :=
  semisimilarity_le_semilinear Q

/-! ## Lemma 5.4(4), case (b), linear groups -/

/-- Lemma 5.4(4), case (b), for semilinear groups of dimension at most `15`, or at most `24` in
characteristic `2`: let `L` be a perfect normal subgroup of `H` with `L / O_solv(L)` isomorphic to
`S ^ t`, `S` simple and `t ≥ 5`, such that `H` permutes the factors transitively (by conjugation
of their perfect lifts) and not solvably. Then `[L, R] ≤ O_p(H)` for every normal subgroup `R` of
`H` with `L ∩ R ≤ O_solv(H)`. -/
theorem lem_5_4_4b_linear (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (H : Subgroup (semilinearGroup F (Fin d → F))) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H :=
  lem_5_4_4b_linear_proved p d hd F H L hL S t e ht htr hns R hR

/-! ## Lemma 5.4(4), case (b), the semisimilarity groups of dimension `16` -/

/-- Lemma 5.4(4), case (b), for `ΓSp(16, q)`, `q` odd: the conclusion of `lem_5_4_4b_linear` for a
group `H` of semisimilarities of a non-degenerate alternating form in dimension `16`. -/
theorem lem_5_4_4b_symplectic (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type) [Field F] [Finite F]
    [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup (symplecticSemisimilarityGroup B)) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H :=
  lem_5_4_4b_symplectic_of
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2 p d hd L hirr hL hO hJ)
    p hp F B hB halt H L hL S t e ht htr hns R hR

/-- Lemma 5.4(4), case (b), for `ΓO⁻(16, q)`, `q` odd: the conclusion of `lem_5_4_4b_linear` for a
group `H` of semisimilarities of a non-degenerate quadratic form of minus type in dimension
`16`. -/
theorem lem_5_4_4b_orthogonal (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type) [Field F] [Finite F]
    [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (H : Subgroup (semisimilarityGroup Q)) (L : Subgroup H) [L.Normal]
    (hL : commutator L = ⊤) (S : Type) [Group S] [IsSimpleGroup S] (t : ℕ)
    (e : L ⧸ solvRadical L ≃* (Fin t → S)) (ht : 5 ≤ t)
    (htr : ∀ E ∈ socleFactors (L ⧸ solvRadical L), ∀ E' ∈ socleFactors (L ⧸ solvRadical L),
      ∃ h : H, (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom =
        perfectLift L E')
    (hns : ¬ ∃ n : ℕ, ∀ h ∈ derivedSeries H n, ∀ E ∈ socleFactors (L ⧸ solvRadical L),
      (perfectLift L E).map (MulAut.conjNormal h : MulAut L).toMonoidHom = perfectLift L E)
    (R : Subgroup H) [R.Normal] (hR : L ⊓ R ≤ solvRadical H) : ⁅L, R⁆ ≤ pCore p H :=
  lem_5_4_4b_orthogonal_of
    (fun p _ d hd L _ hirr hL hO hJ => thm_5_2_2 p d hd L hirr hL hO hJ)
    p hp F Q hQ hminus H L hL S t e ht htr hns R hR

/-! ## Lemma 8.1(1) -/

/-- Lemma 8.1(1), solvable-base wreath products with `S_m`, `m ≤ 24`, given Schreier's conjecture:
for every finite solvable group `H`, every `m ≤ 24` and every arity, some `Coh_k` solves the coset
instances over `H ≀ S_m`. -/
theorem lem_8_1_1 (hOut : SchreierConjecture) (H : Type) [Group H] [Finite H]
    (hH : Group.IsSolvable H) (m : ℕ) (hm : m ≤ 24) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* Wreath H (⊤ : Subgroup (Equiv.Perm (Fin m))))) r k := by
  have := hH
  exact SectionsAAux.solves_wreath_perm @solves_adjoin_monolith hOut H (Fin m)
    (by rwa [Nat.card_fin]) r hr

/-! ## Lemma 8.1(2), and Theorem 8.4 up to degree `39` -/

/-- Lemma 8.1(2), given Schreier's conjecture: let `N` be a nilpotent normal subgroup of the finite
group `G` such that `G / N` is isomorphic to a group of permutations of `m ≤ 39` points. Then for
every arity some `Coh_k` solves the coset instances over `G`. With `G / N` the whole of `S_m` these
are the extensions `N · S_m` of the lemma, and among them the wreath products of a nilpotent group
with `S_m`. With `N` trivial, or of order `2` and central, and `G / N` equal to `A_m` or `S_m`,
these are the alternating and symmetric groups and their double covers of Theorem 8.4, for the
degrees at most `39`. -/
theorem lem_8_1_2 (hOut : SchreierConjecture) (m : ℕ) (hm : m ≤ 39) (G : Type) [Group G]
    [Finite G] (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N)
    (f : G ⧸ N →* Equiv.Perm (Fin m)) (hf : Function.Injective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  lem_8_1_2_proved hOut m hm G N hN f hf r hr

/-! ## Theorem 1.1(4), alternating and symmetric groups up to degree `39` -/

/-- Part of Theorem 1.1(4), given Schreier's conjecture: let `G` be a finite family of finite
groups, each with a nilpotent normal subgroup `N i` whose quotient is isomorphic to a group of
permutations of `m i ≤ 39` points (for example the alternating and symmetric groups up to degree
`39` and their double covers, in any combination). Then for every arity some `Coh_k` solves the
coset instances over the whole family. -/
theorem thm_1_1_4_deg39 (hOut : SchreierConjecture) {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (N : ∀ i, Subgroup (G i)) [∀ i, (N i).Normal]
    (hN : ∀ i, Group.IsNilpotent (N i)) (m : ι → ℕ) (hm : ∀ i, m i ≤ 39)
    (f : ∀ i, G i ⧸ N i →* Equiv.Perm (Fin (m i))) (hf : ∀ i, Function.Injective (f i))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k :=
  solves_family_nilpotent_by_perm39 hOut G N hN m hm f hf r hr

/-! ## Theorem 8.4, degrees up to `74` and double covers -/

/-- Theorem 8.4, given Schreier's conjecture: let `G` be a finite family of finite groups `G c`,
each with a normal `2`-subgroup `Z c` such that `G c / Z c` embeds in the group of permutations
of `n c ≤ 74` points. Then for every arity some `Coh_k` solves the coset instances over the whole
family. The alternating and symmetric groups are such groups with `Z c` trivial, and their double
covers with `Z c` of order `2`; the double covers are not constructed. -/
theorem thm_8_4 (hOut : SchreierConjecture) {κ : Type} [Finite κ] (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (Z : ∀ c, Subgroup (G c)) [∀ c, (Z c).Normal]
    (hZ : ∀ c, IsPGroup 2 (Z c)) (n : κ → ℕ) (hn : ∀ c, n c ≤ 74)
    (f : ∀ c, G c ⧸ Z c →* Equiv.Perm (Fin (n c))) (hf : ∀ c, Function.Injective (f c))
    (r : ℕ) (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k :=
  thm_8_4_proved hOut G Z hZ n hn f hf r hr

/-! ## Theorem 8.2(2) -/

/-- Theorem 8.2(2), `p`-group extensions of semilinear groups, given Schreier's conjecture: let
`d ≤ 15`, or `p = 2` and `d ≤ 19`, let `Γ` be a group of semilinear permutations of dimension `d`
over a finite field of characteristic `p`, and let `G` be a finite group with a normal
`p`-subgroup `P` such that `G / P` is isomorphic to `Γ`. Then for every arity some `Coh_k` solves
the coset instances over `G`. -/
theorem thm_8_2_2 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 19))
    (F : Type) [Field F] [Finite F] [CharP F p] (Γ : Subgroup (semilinearGroup F (Fin d → F)))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  thm_8_2_2_proved hOut p d hd F Γ G P hP hquot r hr

/-- Theorem 8.2(2) for `ΓSp(16, q)`, every prime power `q`, given Schreier's conjecture: `Γ` is a
group of semisimilarities of a non-degenerate alternating form in dimension `16`. -/
theorem thm_8_2_2_symplectic (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : B.Nondegenerate) (halt : B.IsAlt) (Γ : Subgroup (symplecticSemisimilarityGroup B))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  thm_8_2_2_symplectic_proved hOut p F B hB halt Γ G P hP hquot r hr

/-- Theorem 8.2(2) for `ΓO⁻(16, q)`, every prime power `q`, given Schreier's conjecture: `Γ` is a
group of semisimilarities of a quadratic form in dimension `16` with non-degenerate polar form and
no totally singular subspace of dimension `8`. -/
theorem thm_8_2_2_orthogonal (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (Γ : Subgroup (semisimilarityGroup Q))
    (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
    (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  thm_8_2_2_orthogonal_proved hOut p F Q hQ hminus Γ G P hP hquot r hr

/-! ## Theorem 8.2(1), the semilinear groups and automorphism groups through dimension `16` -/

/-- Theorem 8.2(1), the semilinear groups, given Schreier's conjecture: for `d ≤ 16`, or `p = 2`
and `d ≤ 19`, and every finite field of characteristic `p`, every group `Γ` of semilinear
permutations of dimension `d` (so `ΓL(d, q)`, and each classical `Γ(V)` of that dimension) is
solved at every arity. -/
theorem thm_8_2_1_semilinear (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 19))
    (F : Type) [Field F] [Finite F] [CharP F p] (Γ : Subgroup (semilinearGroup F (Fin d → F)))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* Γ)) r k := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  by_cases h16 : d = 16
  · subst h16
    exact LargeAux.solves_semilinear16 hOut p Γ
      ((semilinearGroup F (Fin 16 → F)).subtype.comp Γ.subtype)
      ((semilinearGroup F (Fin 16 → F)).subtype_injective.comp Γ.subtype_injective)
      (fun a => a.1.2) r hr
  have hP : IsPGroup p (⊥ : Subgroup Γ) := IsPGroup.of_bot
  exact thm_8_2_2_proved hOut p d (by omega) F Γ Γ ⊥ hP ⟨QuotientGroup.quotientBot⟩ r hr

/-- Theorem 8.2(1), `Aut(S)`, given Schreier's conjecture: for `d ≤ 16`, or `p = 2` and `d ≤ 19`,
let `S` be a finite simple group which is a quotient of a group `A` of semilinear permutations of
dimension `d` over a finite field of characteristic `p`. Then `Aut(S)` is solved at every arity.
(Each simple classical group of such a dimension is a quotient of a group of invertible matrices:
of the special linear, special unitary, symplectic or `Ω` group.) -/
theorem thm_8_2_1_aut (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 19)) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semilinearGroup F (Fin d → F)))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k := by
  have : Finite (semilinearGroup F (Fin d → F)) := Subtype.finite
  by_cases h16 : d = 16
  · subst h16
    exact LargeAux.solves_aut_semilinear16 hOut p S A
      ((semilinearGroup F (Fin 16 → F)).subtype.comp A.subtype)
      ((semilinearGroup F (Fin 16 → F)).subtype_injective.comp A.subtype_injective)
      (fun a => a.1.2) f hf r hr
  exact SolvableOverAux.solves_aut_semilinear hOut p d (by omega) F S A f hf r hr

/-- Theorem 8.2(1) for `Aut(PSL_n(q))`, given Schreier's conjecture: for `n ≤ 16`, or `q` even and
`n ≤ 19`, whenever `PSL_n(q)` is simple. -/
theorem thm_8_2_1_aut_psl (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F] (n : ℕ)
    (hn : n ≤ 16 ∨ (ringChar F = 2 ∧ n ≤ 19))
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) F)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin n) F))) r k := by
  by_cases h16 : n = 16
  · subst h16
    exact LargeAux.solves_aut_psl16 hOut F r hr
  exact SolvableOverAux.solves_aut_psl hOut F n (by omega) r hr

/-- Theorem 8.2(1), `Aut(S)` for the symplectic family of dimension `16`, every prime power `q`,
given Schreier's conjecture: `S` is a finite simple quotient of a group of semisimilarities of a
non-degenerate alternating form in dimension `16`. -/
theorem thm_8_2_1_aut_symplectic16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (B : LinearMap.BilinForm F (Fin 16 → F))
    (hB : B.Nondegenerate) (halt : B.IsAlt) (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (symplecticSemisimilarityGroup B)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  SolvableOverAux.solves_aut_symplectic16 hOut p F B hB halt S A f hf r hr

/-- Theorem 8.2(1), `Aut(S)` for the minus-orthogonal family of dimension `16`, every prime power
`q`, given Schreier's conjecture: `S` is a finite simple quotient of a group of semisimilarities of
a quadratic form in dimension `16` with non-degenerate polar form and no totally singular subspace
of dimension `8`. -/
theorem thm_8_2_1_aut_orthogonal16 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 16 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (semisimilarityGroup Q)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  SolvableOverAux.solves_aut_orthogonal16 hOut p F Q hQ hminus S A f hf r hr

/-! ## Theorem 8.2(3), the orthogonal groups of dimension `17` -/

/-- Theorem 8.2(3), `Aut(Ω(17, q))` for `q` odd, given Schreier's conjecture: `S` is a finite
simple quotient of a group of semisimilarities of a quadratic form in `17` variables with
non-degenerate polar form (such a form exists only for `q` odd); in particular `S` may be
`Ω(17, q)` itself. -/
theorem thm_8_2_3_orthogonal17 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [CharP F p] (Q : QuadraticForm F (Fin 17 → F))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (A : Subgroup (semisimilarityGroup Q)) (f : A →* S) (hf : Function.Surjective f)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  LargeAux.solves_aut_orthogonal17 hOut p F Q hQ S A f hf r hr

/-! ## Theorem 8.2(3), the orthogonal groups of minus type in dimension `18` -/

/-- Theorem 8.2(3), `ΓO⁻(18, q)`, given Schreier's conjecture, for every finite field: let `Q` be
a quadratic form in `18` variables with non-degenerate polar form all of whose totally singular
subspaces have dimension less than `9`. Then every group `A` of semisimilarities of `Q` (so
`ΓO⁻(18, q)` itself) is solved at every arity. -/
theorem thm_8_2_3_orthogonal18 (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (Q : QuadraticForm F (Fin 18 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (A : Subgroup (semisimilarityGroup Q)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* A)) r k :=
  thm_8_2_3_orthogonal18_proved hOut F Q hQ hminus A r hr

/-- Theorem 8.2(3), `Aut(PΩ⁻(18, q))`, given Schreier's conjecture, for every finite field: with
`Q` as in `thm_8_2_3_orthogonal18`, let `S` be a finite simple quotient of a group of
semisimilarities of `Q` (so `S` may be `PΩ⁻(18, q)` itself). Then `Aut(S)` is solved at every
arity. -/
theorem thm_8_2_3_orthogonal18_aut (hOut : SchreierConjecture) (F : Type) [Field F] [Finite F]
    (Q : QuadraticForm F (Fin 18 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semisimilarityGroup Q))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  thm_8_2_3_orthogonal18_aut_proved hOut F Q hQ hminus S A f hf r hr

/-! ## Theorem 8.3(1) -/

/-- Theorem 8.3(1), characteristic `2` through dimension `18`, given Schreier's conjecture: for a
finite field `F` of characteristic `2` and `d ≤ 18`, every group `A` of semilinear permutations of
dimension `d` (so each `Γ(V)`) is solved at every arity, and `Aut(S)` is solved at every arity for
every finite simple quotient `S` of such a group (so for each simple group of the five classical
families). -/
theorem thm_8_3_1 (hOut : SchreierConjecture) (d : ℕ) (hd : d ≤ 18) (F : Type) [Field F]
    [Finite F] [CharP F 2] (A : Subgroup (semilinearGroup F (Fin d → F))) (r : ℕ) (hr : 1 ≤ r) :
    (∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* A)) r k) ∧
      ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (f : A →* S), Function.Surjective f →
        ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  ⟨thm_8_2_1_semilinear hOut 2 d (Or.inr ⟨rfl, by omega⟩) F A r hr, fun S _ _ _ f hf =>
    thm_8_2_1_aut hOut 2 d (Or.inr ⟨rfl, by omega⟩) F S A f hf r hr⟩

/-! ## Theorem 8.3(2), the `2`-group extensions -/

/-- Theorem 8.3(2), `Γ(V)`, `AΓ(V)` and every `2`-group extension of `Γ(V)`, given Schreier's
conjecture: let `Γ` be a group of semilinear permutations of dimension `d ≤ 15`, or of dimension
`d ≤ 24` in characteristic `p = 2`, over a finite field of characteristic `p`, and let `G` be a
finite group with a normal `p`-subgroup `P` such that `G / P` is isomorphic to `Γ`. Then for every
arity some `Coh_k` solves the coset instances over `G`. With `P` trivial this is `Γ(V)`, and with
`P = V` the affine semilinear group. -/
theorem thm_8_3_2_pExt (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (Γ : Subgroup (semilinearGroup F (Fin d → F))) (G : Type) [Group G] [Finite G]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hquot : Nonempty (G ⧸ P ≃* Γ)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  thm_8_3_2_proved hOut p d hd F Γ G P hP hquot r hr

/-! ## Theorem 8.3(2), the automorphism groups -/

/-- Theorem 8.3(2), `Aut(S)`, given Schreier's conjecture: for `d ≤ 15`, or `p = 2` and
`d ≤ 24`, let `S` be a finite simple group which is a quotient of a group `A` of semilinear
permutations of dimension `d` over a finite field of characteristic `p`. Then `Aut(S)` is solved
at every arity. (In characteristic `2` this covers the simple symplectic and orthogonal groups
through dimension `24`.) -/
theorem thm_8_3_2_aut (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type)
    [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semilinearGroup F (Fin d → F)))
    (f : A →* S) (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut S)) r k :=
  thm_8_3_2_aut_proved hOut p d hd F S A f hf r hr

/-! ## Theorem 8.3, solvable extensions (the groups of the families which are not simple) -/

/-- Theorem 8.3, solvable extensions, given Schreier's conjecture: for `d ≤ 16`, or `p = 2` and
`d ≤ 24`, let `A` be a group of semilinear permutations of dimension `d` over a finite field of
characteristic `p`, and let `G` be a finite group with a normal subgroup `N` such that `G / N` is
solvable and `N` is a quotient of `A`. Then for every arity some `Coh_k` solves the coset
instances over `G`. The automorphism group of `Sp_4(2)`, which is not simple, is such a group with
`N` the inner automorphisms, a quotient of `Sp_4(2)` itself, with quotient of order two (classical
facts which are not stated). -/
theorem thm_8_3_solvable_extension (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (A : Subgroup (semilinearGroup F (Fin d → F))) (G : Type) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hq : Group.IsSolvable (G ⧸ N)) (f : A →* N)
    (hf : Function.Surjective f) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* G)) r k :=
  LargeAux.solves_of_layered hOut G
    (MixedAux.layered_extension hOut p d hd F A G N hq f hf) r hr

/-! ## Theorem 8.3, the values of the characteristic-`2` families which are not simple -/

/-- Theorem 8.3, a cyclic value: the automorphism group of a finite cyclic group is solvable, and
it is solved at every arity. No published theorem is a hypothesis. (The groups `Ω^±_2(2^f)` are
cyclic, a classical fact which is not stated.) -/
theorem thm_8_3_aut_cyclic (G : Type) [Group G] [Finite G] [IsCyclic G] :
    Group.IsSolvable (MulAut G) ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut G)) r k :=
  ⟨isSolvable_mulAut_of_isCyclic G, fun r hr => solves_mulAut_cyclic_proved G r hr⟩

/-- Theorem 8.3, a value with a small subgroup which contains its centralizer: let `P` be a
characteristic subgroup of odd order at most `9` of a finite group `G` which contains its
centralizer. Then `Aut(G)` is solvable, and it is solved at every arity. No published theorem is a
hypothesis. (The symmetric group of degree three, `PSU_3(2)` and `Ω^+_4(2) = S_3 × S_3` have such a
subgroup of order `3` or `9`, classical facts which are not stated.) -/
theorem thm_8_3_aut_smallCore (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Characteristic]
    (hC : Subgroup.centralizer (P : Set G) ≤ P) (hodd : Odd (Nat.card P)) (h9 : Nat.card P ≤ 9) :
    Group.IsSolvable (MulAut G) ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut G)) r k :=
  ⟨isSolvable_mulAut_of_smallCore G P hC hodd h9,
    fun r hr => solves_mulAut_smallCore_proved G P hC hodd h9 r hr⟩

/-- Theorem 8.3, a value which is the square of a simple group, given Schreier's conjecture: let
`T` be a non-abelian finite simple group such that `T × T` is a quotient of a group of semilinear
permutations of dimension at most `16`, or at most `24` in characteristic `2`. Then the quotient of
`Aut(T × T)` by the inner automorphisms is solvable, and `Aut(T × T)` is solved at every arity.
(`Ω^+_4(2^f) = SL_2(2^f) × SL_2(2^f)` with `SL_2(2^f)` simple for `f ≥ 2`, classical facts which
are not stated.) -/
theorem thm_8_3_aut_square (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p] (T : Type)
    [Group T] [Finite T] [IsSimpleGroup T] (hna : ¬ ∀ a b : T, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* T × T)
    (hf : Function.Surjective f) :
    Group.IsSolvable (MulAut (T × T) ⧸ (MulAut.conj : T × T →* MulAut (T × T)).range) ∧
      ∀ r : ℕ, 1 ≤ r →
        ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => Nonempty (K ≃* MulAut (T × T))) r k :=
  ⟨isSolvable_mulAut_prod_quotient_inner hOut T hna,
    fun r hr => solves_mulAut_prod_proved hOut p d hd F T hna A f hf r hr⟩

/-! ## Lemma 8.1(3), solvable groups on top -/

/-- Lemma 8.1(3) with a solvable group on top, small representations, given Schreier's conjecture:
let `S` be a non-abelian finite simple group which is a quotient of a group of semilinear
permutations of dimension at most `9` over a finite field. Then for every solvable group `Q` of
permutations of a finite non-empty set `Ω` and every arity, some `Coh_k` solves the coset instances
over `Aut(S) ≀_Ω Q`. (`PSL_2(q)`, `PSL_3(q)`, `PSU_3(q)` and `PSp_4(q)`, where they are simple, are
such groups by their definition.) -/
theorem thm_8_1_3_small (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ)
    (hd : d ≤ 9) (F : Type) [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S]
    [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) Q)) r k :=
  thm_8_1_3_small_proved hOut p d hd F S hna A f hf Ω Q hQ r hr

/-- Lemma 8.1(3) with a solvable group on top, alternating groups, given Schreier's conjecture: for
`5 ≤ n ≤ 24` (the print lists the degrees up to `14`), every solvable group `Q` of permutations of
a finite non-empty set `Ω` and every arity, some `Coh_k` solves the coset instances over
`Aut(A_n) ≀_Ω Q`. -/
theorem thm_8_1_3_alt (hOut : SchreierConjecture) (n : ℕ) (h5 : 5 ≤ n) (hn : n ≤ 24)
    (Ω : Type) [Finite Ω] [Nonempty Ω] (Q : Subgroup (Equiv.Perm Ω)) (hQ : Group.IsSolvable Q)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* Wreath (MulAut (alternatingGroup (Fin n))) Q)) r k :=
  thm_8_1_3_alt_proved hOut n h5 hn Ω Q hQ r hr

/-- Lemma 8.1(3) with a solvable group on few points, given Schreier's conjecture: let `S` be a
non-abelian finite simple group which is a quotient of a group of semilinear permutations of
dimension `d` over a finite field of characteristic `p`, and let `Q` be a solvable group of
permutations of `m` points, where `m * d ≤ 16`, or `p = 2` and `m * d ≤ 24`. Then for every arity
some `Coh_k` solves the coset instances over `Aut(S) ≀ Q`. The three printed wreaths of degree two
in characteristic `2`, over `Sp_10(2^f)`, `Ω^±_12(2^f)` and `Sp_12(2^f)`, are cases with `m = 2`
and `d = 10` or `d = 12`. -/
theorem thm_8_1_3_blocks (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d m : ℕ)
    (hd : m * d ≤ 16 ∨ (p = 2 ∧ m * d ≤ 24)) (F : Type) [Field F] [Finite F] [CharP F p]
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (Q : Subgroup (Equiv.Perm (Fin m))) (hQ : Group.IsSolvable Q) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) Q)) r k :=
  thm_8_1_3_blocks_proved hOut p d m hd F S hna A f hf Q hQ r hr

/-! ## Lemma 8.1(3), a group on top which need not be solvable -/

/-- Lemma 8.1(3) with any group on top on at most `24` points, given Schreier's conjecture: let
`S` be a non-abelian finite simple group which is a quotient of a group of semilinear
permutations of dimension at most `3` over a finite field (for example the simple groups
`PSL_2(q)`, `PSL_3(q)` and `PSU_3(q)`), and let `P` be any group of permutations of `m ≤ 24`
points. Then for every arity some `Coh_k` solves the coset instances over `Aut(S) ≀ P`. -/
theorem thm_8_1_3_top24 (hOut : SchreierConjecture) (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 3)
    (F : Type) [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ¬ ∀ a b : S, a * b = b * a)
    (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
    (m : ℕ) (hm : m ≤ 24) (P : Subgroup (Equiv.Perm (Fin m))) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves
      (fun (K : Type) [Group K] => Nonempty (K ≃* Wreath (MulAut S) P)) r k :=
  solves_nonsolvable_top_proved hOut p d hd F S hna A f hf m hm P r hr

/-! ## Theorem 1.1(4), finite families of extensions of semilinear groups -/

/-- Part of Theorem 1.1(4), given Schreier's conjecture: a finite family of finite groups `G c`,
each with a normal `p c`-subgroup `P c` such that `G c / P c` is isomorphic to a group of
semilinear permutations of dimension `d c` over a finite field of characteristic `p c`, where
`d c ≤ 15`, or `p c = 2` and `d c ≤ 24`; the characteristics may differ. Then for every arity some
`Coh_k` solves the coset instances over the whole family. -/
theorem thm_1_1_4_semilinear (hOut : SchreierConjecture) {κ : Type} [Finite κ]
    (p : κ → ℕ) [∀ c, Fact (p c).Prime] (d : κ → ℕ)
    (hd : ∀ c, d c ≤ 15 ∨ (p c = 2 ∧ d c ≤ 24)) (F : κ → Type) [∀ c, Field (F c)]
    [∀ c, Finite (F c)] [∀ c, CharP (F c) (p c)]
    (Γ : ∀ c, Subgroup (semilinearGroup (F c) (Fin (d c) → F c))) (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (P : ∀ c, Subgroup (G c)) [∀ c, (P c).Normal]
    (hP : ∀ c, IsPGroup (p c) (P c)) (hquot : ∀ c, Nonempty (G c ⧸ P c ≃* Γ c)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k :=
  solves_family_semilinear_pExt hOut p d hd F Γ G P hP hquot r hr

/-! ## Theorem 1.1, finite families with members of different kinds -/

/-- Theorem 1.1, parts (1) and (4), mixed families, given Schreier's conjecture: let `G` be a
finite family of finite groups, each of one of the kinds listed by `CoveredMember`: solvable
groups; extensions by nilpotent groups of permutation groups of degree at most `39`; extensions by
normal `2`-subgroups of permutation groups of degree at most `74`; extensions by `p`-groups of
semilinear groups of dimension at most `15` (at most `24` if `p = 2`), and of the groups of
semisimilarities of the symplectic and minus-orthogonal forms in dimension `16`; semilinear groups
of dimension `16`; `S` and `Aut(S)` for simple quotients `S` of semilinear groups of dimension at
most `16` (at most `24` if `p = 2`) and of orthogonal groups of dimension `17`; solvable
extensions of quotients of semilinear groups of these dimensions; groups of semisimilarities of
minus type of dimension `18`, and `S` and `Aut(S)` for their simple quotients
`S`. The kinds and the characteristics may differ from member to member. Then for every arity some
`Coh_k` solves the coset instances over the whole family. -/
theorem thm_1_1_mixed (hOut : SchreierConjecture) {κ : Type} [Finite κ] (G : κ → Type)
    [∀ c, Group (G c)] [∀ c, Finite (G c)] (h : ∀ c, CoveredMember (G c)) (r : ℕ)
    (hr : 1 ≤ r) : ∃ k : ℕ, CohSolves (familyClass G) r k :=
  MixedAux.solves_covered_family hOut G h r hr

end CosetCSP
