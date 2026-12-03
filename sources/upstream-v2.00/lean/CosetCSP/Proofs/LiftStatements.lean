/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Structure

/-!
# Two statements of finite group theory behind the lifting theorem of Section 4

The lifting theorem for a solvable normal subgroup that is centralized by the derived limit is
proved from two statements about finite groups. They are stated here as propositions, so that the
lifting theorem and the two statements can be proved separately.

* `PerfectLift`: a perfect subgroup of a product of quotients `K x ⧸ N x`, where the derived limit
  of `K x` centralizes `N x`, is the image of a perfect subgroup `L` of the product of the `K x`,
  and the restriction of `L` to a finite set of coordinates lies in every subgroup whose image
  contains the restriction of the given subgroup.
* `ProperSupplement`: a finite group that is not solvable, with finitely many normal subgroups of
  trivial intersection, has a normal subgroup `Y`, a perfect subgroup `D` and a proper subgroup
  `B ≥ Y` with `H = B D`, such that each of the given normal subgroups lies in `Y` or contains `D`.
-/

namespace CosetCSP

/-- Lifting a perfect subgroup through quotients by subgroups that the derived limits centralize. -/
def PerfectLift : Prop :=
  ∀ {X : Type} [Finite X] (K : X → Type) [∀ x, Group (K x)] [∀ x, Finite (K x)]
    (N : ∀ x, Subgroup (K x)) [∀ x, (N x).Normal],
    (∀ x, ⁅derivedLimit (K x), N x⁆ = ⊥) →
    ∀ A : Subgroup (∀ x, K x ⧸ N x), ⁅A, A⁆ = A →
    ∃ L : Subgroup (∀ x, K x), ⁅L, L⁆ = L ∧
      (∀ l ∈ L, (fun x => (QuotientGroup.mk (l x) : K x ⧸ N x)) ∈ A) ∧
      (∀ a ∈ A, ∃ l ∈ L, ∀ x, (QuotientGroup.mk (l x) : K x ⧸ N x) = a x) ∧
      (∀ (S : Finset X) (G : Subgroup (∀ x : S, K x)),
        (∀ a ∈ A, ∃ g ∈ G, ∀ x : S, (QuotientGroup.mk (g x) : K x ⧸ N x) = a x) →
        ∀ l ∈ L, (fun x : S => l x) ∈ G) ∧
      (∀ x, Group.IsSolvable (N x) → (∀ a ∈ A, a x = 1) → ∀ l ∈ L, l x = 1)

/-- A proper supplement of a perfect subgroup, adapted to finitely many normal subgroups. -/
def ProperSupplement : Prop :=
  ∀ (H : Type) [Group H] [Finite H], ¬ Group.IsSolvable H →
    ∀ {X : Type} [Finite X] (Yc : X → Subgroup H), (∀ x, (Yc x).Normal) → (⨅ x, Yc x) = ⊥ →
    ∃ Y D B : Subgroup H, Y.Normal ∧ ⁅D, D⁆ = D ∧ B ≠ ⊤ ∧ Y ≤ B ∧
      (∀ h : H, ∃ d ∈ D, h * d⁻¹ ∈ B) ∧ (∀ x, Yc x ≤ Y ∨ D ≤ Yc x)

end CosetCSP
