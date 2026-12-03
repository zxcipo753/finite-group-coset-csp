/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Groups
import CosetCSP.Defs.Orthogonal

/-!
# The members of a mixed family

Theorem 1.1 is about finite families of groups drawn from its four classes. `CoveredMember G` says
that `G` belongs to one of the kinds of groups for which a mixed family is proved to be solved
here. The kinds cover part of the four printed classes, and some groups outside them.
-/

namespace CosetCSP

/-- A finite group of one of the covered kinds. -/
inductive CoveredMember (G : Type) [Group G] : Prop
  /-- A solvable group, part (1). -/
  | solvable (h : Group.IsSolvable G)
  /-- An extension, by a nilpotent group, of a group of permutations of at most `39` points: the
  alternating and symmetric groups of degree at most `39` and their double covers are such
  groups. -/
  | permutation (N : Subgroup G) [N.Normal] (hN : Group.IsNilpotent N) (m : ℕ) (hm : m ≤ 39)
      (f : G ⧸ N →* Equiv.Perm (Fin m)) (hf : Function.Injective f)
  /-- An extension, by a normal `2`-subgroup, of a group of permutations of at most `74` points:
  the alternating and symmetric groups of degree at most `74` and their double covers are such
  groups. -/
  | twoByPermutation (Z : Subgroup G) [Z.Normal] (hZ : IsPGroup 2 Z) (m : ℕ) (hm : m ≤ 74)
      (f : G ⧸ Z →* Equiv.Perm (Fin m)) (hf : Function.Injective f)
  /-- An extension, by a `p`-group, of a group of semilinear permutations of dimension `d` in
  characteristic `p`, where `d ≤ 15`, or `p = 2` and `d ≤ 24`. -/
  | pExtension (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 15 ∨ (p = 2 ∧ d ≤ 24)) (F : Type)
      [Field F] [Finite F] [CharP F p] (Γ : Subgroup (semilinearGroup F (Fin d → F)))
      (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hquot : Nonempty (G ⧸ P ≃* Γ))
  /-- An extension, by a `p`-group, of a group of semisimilarities of a non-degenerate
  alternating form in dimension `16`, in characteristic `p`. -/
  | pExtensionSymplectic16 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
      (B : LinearMap.BilinForm F (Fin 16 → F)) (hB : B.Nondegenerate) (halt : B.IsAlt)
      (Γ : Subgroup (symplecticSemisimilarityGroup B)) (P : Subgroup G) [P.Normal]
      (hP : IsPGroup p P) (hquot : Nonempty (G ⧸ P ≃* Γ))
  /-- An extension, by a `p`-group, of a group of semisimilarities of a quadratic form of minus
  type in dimension `16`, in characteristic `p`: the polar form is non-degenerate and every
  totally singular subspace has dimension less than `8`. -/
  | pExtensionOrthogonal16 (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
      (Q : QuadraticForm F (Fin 16 → F)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
      (hminus : ∀ W : Submodule F (Fin 16 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 8)
      (Γ : Subgroup (semisimilarityGroup Q)) (P : Subgroup G) [P.Normal] (hP : IsPGroup p P)
      (hquot : Nonempty (G ⧸ P ≃* Γ))
  /-- A group of semilinear permutations of dimension `16`. -/
  | semilinear16 (F : Type) [Field F] [Finite F]
      (Γ : Subgroup (semilinearGroup F (Fin 16 → F))) (h : Nonempty (G ≃* Γ))
  /-- `S` or `Aut(S)` for a finite simple quotient `S` of a group of semilinear permutations of
  dimension `d` in characteristic `p`, where `d ≤ 16`, or `p = 2` and `d ≤ 24`. -/
  | simpleOrAut (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24)) (F : Type)
      [Field F] [Finite F] [CharP F p] (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
      (A : Subgroup (semilinearGroup F (Fin d → F))) (f : A →* S) (hf : Function.Surjective f)
      (h : Nonempty (G ≃* S) ∨ Nonempty (G ≃* MulAut S))
  /-- `S` or `Aut(S)` for a finite simple quotient `S` of a group of semisimilarities of a
  quadratic form in `17` variables with non-degenerate polar form. -/
  | simpleOrAut17 (F : Type) [Field F] [Finite F] (Q : QuadraticForm F (Fin 17 → F))
      (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (S : Type) [Group S] [Finite S]
      [IsSimpleGroup S] (A : Subgroup (semisimilarityGroup Q)) (f : A →* S)
      (hf : Function.Surjective f) (h : Nonempty (G ≃* S) ∨ Nonempty (G ≃* MulAut S))
  /-- A group with a normal subgroup `N` with solvable quotient, where `N` is a quotient of a
  group of semilinear permutations of dimension `d` in characteristic `p`, where `d ≤ 16`, or
  `p = 2` and `d ≤ 24`. The automorphism groups of those classical groups of characteristic `2`
  which are not simple are of this kind. -/
  | solvableOverSemilinear (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : d ≤ 16 ∨ (p = 2 ∧ d ≤ 24))
      (F : Type) [Field F] [Finite F] [CharP F p]
      (A : Subgroup (semilinearGroup F (Fin d → F))) (N : Subgroup G) [N.Normal]
      (hq : Group.IsSolvable (G ⧸ N)) (f : A →* N) (hf : Function.Surjective f)
  /-- A group of semisimilarities of a quadratic form of minus type in `18` variables: the polar
  form is non-degenerate and every totally singular subspace has dimension less than `9`. -/
  | orthogonal18 (F : Type) [Field F] [Finite F] (Q : QuadraticForm F (Fin 18 → F))
      (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
      (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
      (A : Subgroup (semisimilarityGroup Q)) (h : Nonempty (G ≃* A))
  /-- `S` or `Aut(S)` for a finite simple quotient `S` of such a group in `18` variables. -/
  | simpleOrAut18 (F : Type) [Field F] [Finite F] (Q : QuadraticForm F (Fin 18 → F))
      (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
      (hminus : ∀ W : Submodule F (Fin 18 → F), (∀ w ∈ W, Q w = 0) → Module.finrank F W < 9)
      (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (A : Subgroup (semisimilarityGroup Q))
      (f : A →* S) (hf : Function.Surjective f)
      (h : Nonempty (G ≃* S) ∨ Nonempty (G ≃* MulAut S))

end CosetCSP
