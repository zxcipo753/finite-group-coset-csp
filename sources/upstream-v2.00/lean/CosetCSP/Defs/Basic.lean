/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib

/-!
# Multi-sorted coset constraint satisfaction problems (Definition 2.1)

An instance has a finite set of variables, a finite domain group for each variable, and finitely many
constraints. A constraint has a scope (a finite set of variables) and a relation (a set of tuples on
the scope). The instance is a *coset* instance when every relation is a left coset `g H` of a subgroup
of the product of the domain groups over the scope.

The relation of a constraint is kept as a plain set, with the coset property stated apart
(`Instance.IsCoset`): the instances that the paper builds from a given one (a quotient instance, a
pinned instance) are then written down directly.
-/

open scoped Pointwise

namespace CosetCSP

/-- An instance of a multi-sorted constraint satisfaction problem over finite groups. -/
structure Instance where
  /-- The variables. -/
  X : Type
  [fintypeX : Fintype X]
  [decEqX : DecidableEq X]
  /-- The domain group of each variable. -/
  K : X → Type
  [groupK : ∀ x, Group (K x)]
  [fintypeK : ∀ x, Fintype (K x)]
  [decEqK : ∀ x, DecidableEq (K x)]
  /-- The index set of the constraints. -/
  C : Type
  [fintypeC : Fintype C]
  /-- The scope of each constraint. -/
  scope : C → Finset X
  /-- The relation of each constraint: a set of tuples on its scope. -/
  rel : ∀ c, Set (∀ x : scope c, K x)

attribute [instance] Instance.fintypeX Instance.decEqX Instance.groupK Instance.fintypeK
  Instance.decEqK Instance.fintypeC

namespace Instance

variable (J : Instance)

/-- A tuple on the set `U` of variables: one element of the domain group of each variable of `U`.
It is a group under the coordinatewise product. -/
abbrev Local (U : Finset J.X) : Type := ∀ x : U, J.K x

/-- A global assignment: one element of the domain group of every variable. -/
abbrev Assignment : Type := ∀ x : J.X, J.K x

/-- The restriction of a tuple on `U` to a subset `W` of `U`. -/
def restrict {U W : Finset J.X} (h : W ⊆ U) (t : J.Local U) : J.Local W :=
  fun x => t ⟨x.1, h x.2⟩

/-- The restriction of a global assignment to the set `U` of variables. -/
def proj (U : Finset J.X) (y : J.Assignment) : J.Local U :=
  fun x => y x.1

/-- The solution set: the global assignments whose restriction to the scope of every constraint
lies in its relation. -/
def Sol : Set J.Assignment :=
  {y | ∀ c, J.proj (J.scope c) y ∈ J.rel c}

/-- Every constraint has at most `r` variables in its scope. -/
def Arity (r : ℕ) : Prop :=
  ∀ c, (J.scope c).card ≤ r

/-- Every constraint relation is a left coset `g H` of a subgroup `H` of the product of the domain
groups over its scope. -/
def IsCoset : Prop :=
  ∀ c, ∃ (H : Subgroup (J.Local (J.scope c))) (g : J.Local (J.scope c)),
    J.rel c = g • (H : Set (J.Local (J.scope c)))

end Instance

/-- A class of groups. In every use it is closed under isomorphism. -/
abbrev GroupClass : Type 1 := ∀ (K : Type) [Group K], Prop

/-- The class of the groups isomorphic to a member of the family `G`. -/
def familyClass {ι : Type} (G : ι → Type) [∀ i, Group (G i)] : GroupClass :=
  fun (K : Type) [Group K] => ∃ i, Nonempty (K ≃* G i)

/-- Every domain group of the instance lies in the class `𝒦`. -/
def Instance.Over (J : Instance) (𝒦 : GroupClass) : Prop :=
  ∀ x, 𝒦 (J.K x)

end CosetCSP
