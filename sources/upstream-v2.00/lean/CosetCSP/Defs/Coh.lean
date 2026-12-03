/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic

/-!
# Cohomological `k`-consistency (Definition 2.2)

The algorithm keeps, for every set `U` of at most `k` variables, a set `S U` of tuples on `U`. It
starts from the tuples that satisfy every constraint with scope inside `U` and removes tuples by two
rules until nothing changes.

* A family `S` is a *`Coh_k`-family* (`Instance.IsCohFamily`) when it lies inside the starting sets
  and neither rule removes anything from it.
* The *fixpoint* (`Instance.cohFixpoint`) is the union of all `Coh_k`-families. It is the largest
  `Coh_k`-family, and the removal process ends at it in whatever order the rules are applied.
* The algorithm *accepts* (`Instance.Accepts`) when the fixpoint is non-empty.

The second algorithm of the paper, `ℤ`-affine `k`-consistency, runs the first rule alone and then
asks for one integer solution with no pinning (`Instance.AffineAccepts`).
-/

namespace CosetCSP

namespace Instance

variable (J : Instance)

/-- The starting sets: the tuples on `U` that satisfy every constraint whose scope lies in `U`. -/
def localSol (U : Finset J.X) : Set (J.Local U) :=
  {t | ∀ (c : J.C) (h : J.scope c ⊆ U), J.restrict h t ∈ J.rel c}

/-- A family of sets of tuples, one set for every finite set of variables. Only the sets `S U` with
`U` of at most `k` elements are used. -/
abbrev Family : Type := ∀ U : Finset J.X, Set (J.Local U)

/-- A system of integer weights: one integer for every tuple on every finite set of variables. -/
abbrev Weights : Type := ∀ U : Finset J.X, J.Local U → ℤ

/-- `w` is a `ℤ`-affine `k`-solution on the family `S`: the weights vanish outside `S`, they sum to
`1` on every set of at most `k` variables, and the weights on `U` have the weights on `W` as their
marginals, for all `W ⊆ U`. -/
structure IsAffineSol (k : ℕ) (S : J.Family) (w : J.Weights) : Prop where
  /-- The weights vanish outside the family. -/
  support : ∀ U : Finset J.X, U.card ≤ k → ∀ t : J.Local U, t ∉ S U → w U t = 0
  /-- The weights on every set sum to `1`. -/
  sum_one : ∀ U : Finset J.X, U.card ≤ k → ∑ t : J.Local U, w U t = 1
  /-- Marginals: summing the weights on `U` over the tuples that restrict to `s` gives the weight
  of `s`. -/
  marginal : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ s ∈ S W,
    (∑ t : J.Local U, if J.restrict h t = s then w U t else 0) = w W s

/-- The weights are pinned at `(U₀, s₀)`: on `U₀` they are the indicator of the tuple `s₀`. -/
def IsPinned (w : J.Weights) (U₀ : Finset J.X) (s₀ : J.Local U₀) : Prop :=
  ∀ t : J.Local U₀, w U₀ t = if t = s₀ then 1 else 0

/-- `S` lies inside the starting sets and the first rule (`k`-consistency) removes nothing from it:
for `W ⊆ U`, every tuple of `S U` restricts into `S W`, and every tuple of `S W` is the restriction
of a tuple of `S U`. -/
structure IsConsistentFamily (k : ℕ) (S : J.Family) : Prop where
  /-- The family lies inside the starting sets. -/
  subset_localSol : ∀ U : Finset J.X, U.card ≤ k → S U ⊆ J.localSol U
  /-- Restrictions stay in the family. -/
  restrict_mem : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ t ∈ S U, J.restrict h t ∈ S W
  /-- Every tuple of the family extends to every larger set. -/
  exists_extension : ∀ (U W : Finset J.X) (h : W ⊆ U), U.card ≤ k → ∀ s ∈ S W,
    ∃ t ∈ S U, J.restrict h t = s

/-- `S` is a `Coh_k`-family: it lies inside the starting sets and neither rule removes anything from
it. The second rule keeps a tuple `s₀ ∈ S U₀` when a `ℤ`-affine `k`-solution on `S` pinned at
`(U₀, s₀)` exists. -/
structure IsCohFamily (k : ℕ) (S : J.Family) : Prop extends J.IsConsistentFamily k S where
  /-- Every tuple of the family has a pinned `ℤ`-affine `k`-solution on the family. -/
  exists_pinned : ∀ U₀ : Finset J.X, U₀.card ≤ k → ∀ s₀ ∈ S U₀,
    ∃ w : J.Weights, J.IsAffineSol k S w ∧ J.IsPinned w U₀ s₀

/-- The fixpoint of cohomological `k`-consistency: the union of all `Coh_k`-families, on the sets of
at most `k` variables (and empty on larger sets). -/
def cohFixpoint (k : ℕ) : J.Family :=
  fun U => {t | U.card ≤ k ∧ ∃ S : J.Family, J.IsCohFamily k S ∧ t ∈ S U}

/-- Cohomological `k`-consistency accepts the instance: its fixpoint is non-empty. (A fixpoint is
non-empty exactly when its set at the empty set of variables is.) -/
def Accepts (k : ℕ) : Prop :=
  (J.cohFixpoint k ∅).Nonempty

/-- The fixpoint of `k`-consistency alone: the union of all families that lie inside the starting
sets and from which the first rule removes nothing. -/
def consFixpoint (k : ℕ) : J.Family :=
  fun U => {t | U.card ≤ k ∧ ∃ S : J.Family, J.IsConsistentFamily k S ∧ t ∈ S U}

/-- `ℤ`-affine `k`-consistency accepts the instance: a `ℤ`-affine `k`-solution, with no pinning,
exists on the fixpoint of `k`-consistency. -/
def AffineAccepts (k : ℕ) : Prop :=
  ∃ w : J.Weights, J.IsAffineSol k (J.consFixpoint k) w

/-- One removal step of the algorithm of Definition 2.2 on the current family `S`: the tuple `t` of
`S U` may be removed when the first rule removes it (a restriction of `t` is missing, or `t` is not
a restriction of a tuple on a larger set) or the second rule removes it (no pinned solution). -/
def Removable (k : ℕ) (S : J.Family) (U : Finset J.X) (t : J.Local U) : Prop :=
  (∃ (W : Finset J.X) (h : W ⊆ U), J.restrict h t ∉ S W) ∨
  (∃ (U' : Finset J.X) (h : U ⊆ U'), U'.card ≤ k ∧ ¬ ∃ t' ∈ S U', J.restrict h t' = t) ∨
  ¬ ∃ w : J.Weights, J.IsAffineSol k S w ∧ J.IsPinned w U t

/-- One removal step of the first rule alone on the current family `S`: a restriction of `t` is
missing, or `t` is not a restriction of a tuple on a larger set. -/
def RemovableByRuleOne (k : ℕ) (S : J.Family) (U : Finset J.X) (t : J.Local U) : Prop :=
  (∃ (W : Finset J.X) (h : W ⊆ U), J.restrict h t ∉ S W) ∨
  (∃ (U' : Finset J.X) (h : U ⊆ U'), U'.card ≤ k ∧ ¬ ∃ t' ∈ S U', J.restrict h t' = t)

end Instance

/-- `Coh_k` solves the `r`-ary coset instances over the class `𝒦`: the width `k` is at least the
arity `r`, and every such instance that `Coh_k` accepts has a solution. -/
def CohSolves (𝒦 : GroupClass) (r k : ℕ) : Prop :=
  r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over 𝒦 → J.Arity r → J.Accepts k → J.Sol.Nonempty

/-- `ℤ`-affine `k`-consistency solves the `r`-ary coset instances over the class `𝒦`. -/
def AffineSolves (𝒦 : GroupClass) (r k : ℕ) : Prop :=
  r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over 𝒦 → J.Arity r → J.AffineAccepts k → J.Sol.Nonempty

/-- A group is a subdirect product of finitely many groups of the class `𝒦`: it embeds in their
product, and it projects onto every factor. A direct product of groups of `𝒦` is a special case. -/
def IsSubdirectProductOf (𝒦 : GroupClass) (Γ : Type) [Group Γ] : Prop :=
  ∃ (m : ℕ) (B : Fin m → Type) (_ : ∀ j, Group (B j)) (f : Γ →* ∀ j, B j),
    (∀ j, 𝒦 (B j)) ∧ Function.Injective f ∧ ∀ j, Function.Surjective (fun γ : Γ => f γ j)

/-- Every finite family of groups drawn from the class `𝒦` is solved by `Coh_k` of some constant
width, at every arity. -/
def SolvedAtEveryArity (𝒦 : GroupClass) : Prop :=
  ∀ (ι : Type) [Finite ι] (G : ι → Type) [∀ i, Group (G i)], (∀ i, 𝒦 (G i)) →
    ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, CohSolves (familyClass G) r k

end CosetCSP
