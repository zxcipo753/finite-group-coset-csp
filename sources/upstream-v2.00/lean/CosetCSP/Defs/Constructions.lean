/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh

/-!
# Instances built from a given instance

* `Instance.pin`: one more constraint, "the variable `x` takes the value `a`".
* `Instance.quotInst`: the refined quotient instance of Theorem 2.3(2).
-/

namespace CosetCSP

namespace Instance

variable (J : Instance)

/-- The coordinatewise image of a tuple on `U` under maps `π x` of the domains. -/
def mapLocal {K' : J.X → Type} (π : ∀ x, J.K x → K' x) (U : Finset J.X) (t : J.Local U) :
    ∀ x : U, K' x :=
  fun x => π x.1 (t x)

/-- The pinned instance: the instance `J` with one more constraint, of scope `{x}`, which says that
the variable `x` takes the value `a`. -/
def pin (x : J.X) (a : J.K x) : Instance where
  X := J.X
  K := J.K
  C := Option J.C
  scope := fun c => c.elim {x} J.scope
  rel := fun c =>
    match c with
    | none => {t | t ⟨x, Finset.mem_singleton_self x⟩ = a}
    | some c => J.rel c

/-- The refined quotient instance of Theorem 2.3(2), for group homomorphisms `π x : K x →* K' x`, a
family `S` and an arity `r`. Its variables are those of `J`, its domains are the groups `K' x`, and
its constraints are the images under `π` of `S (scope c)` for every constraint `c` of `J`, and of
`S U` for every set `U` of at most `r` variables. -/
def quotInst (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]
    [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x) (S : J.Family) (r : ℕ) : Instance where
  X := J.X
  K := K'
  C := J.C ⊕ {U : Finset J.X // U.card ≤ r}
  scope := fun c => c.elim J.scope (fun U => U.1)
  rel := fun c =>
    match c with
    | .inl c => J.mapLocal (fun x => π x) (J.scope c) '' S (J.scope c)
    | .inr U => J.mapLocal (fun x => π x) U.1 '' S U.1

/-- The instance conjugated coordinatewise by the global assignment `g`: every relation is replaced
by its image under conjugation by the restriction of `g` to the scope. -/
def conj (g : J.Assignment) : Instance where
  X := J.X
  K := J.K
  C := J.C
  scope := J.scope
  rel := fun c => (fun t : J.Local (J.scope c) =>
    J.proj (J.scope c) g * t * (J.proj (J.scope c) g)⁻¹) '' J.rel c

/-- The instance restricted to subgroups `Q x` of the domain groups: the domain of `x` is `Q x`, and
a tuple of elements of the subgroups satisfies a constraint when it satisfies it in `J`. -/
noncomputable def restrictDomains (Q : ∀ x, Subgroup (J.K x)) : Instance where
  X := J.X
  K := fun x => Q x
  fintypeK := fun _ => Fintype.ofFinite _
  C := J.C
  scope := J.scope
  rel := fun c => {t | (fun x : J.scope c => ((t x : Q x.1) : J.K x.1)) ∈ J.rel c}

end Instance

end CosetCSP
