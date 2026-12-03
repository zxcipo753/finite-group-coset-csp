/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Coh

/-!
# The standard shifted form of Proposition 2.5(2)

Proposition 2.5(2) first normalizes an instance: every domain group `K x` has a normal elementary
abelian `p`-subgroup `Z x` with quotient `Q x`, every constraint is a coset `z*_C H_C` with `z*_C` in
the product of the `Z x` over the scope, and there is a subgroup `H̄` of the product of the `Q x`
whose restriction to every scope is the image of `H_C`. `ShiftedForm` records this situation.

* The subgroup `Z x` is given as a vector space `A x` over the field with `p` elements, with an
  injective homomorphism `ι x` onto the kernel of the quotient map `π x : K x →* Q x`. The group
  `Q x` acts on `A x`, and `ι x` turns this action into conjugation.
* `ShiftedForm.CokModel` is a model of the module `V_cok`, the cokernel of the stacked constraint
  map: a module `V` with an action of `H̄` and a surjective linear map `q` from the families
  `(a_C)`, `a_C` in the product of the `Z x` over the scope of `C`, whose kernel consists of the
  families that agree, modulo `K_{C,Z} = H_C ∩ Z_{S_C}` on every constraint, with the restrictions of
  one global element of the product of all `Z x`.
* `ShiftedForm.IsCocycleOf` says that a map `Φ : H̄ → V` is the map of Proposition 2.5(2).
-/

open scoped Pointwise

namespace CosetCSP

/-- The situation of Proposition 2.5(2) after its normalizations. -/
structure ShiftedForm (p : ℕ) where
  /-- The instance. -/
  J : Instance
  /-- The quotient group `Q x` of the domain group of every variable. -/
  Q : J.X → Type
  [groupQ : ∀ x, Group (Q x)]
  /-- The quotient map `K x → Q x`. -/
  π : ∀ x, J.K x →* Q x
  π_surjective : ∀ x, Function.Surjective (π x)
  /-- The normal subgroup `Z x`, written additively. -/
  A : J.X → Type
  [addCommGroupA : ∀ x, AddCommGroup (A x)]
  [moduleA : ∀ x, Module (ZMod p) (A x)]
  [actionA : ∀ x, DistribMulAction (Q x) (A x)]
  /-- The inclusion of `Z x` in `K x`. -/
  ι : ∀ x, Multiplicative (A x) →* J.K x
  ι_injective : ∀ x, Function.Injective (ι x)
  /-- `Z x` is the kernel of the quotient map. -/
  range_ι : ∀ x, (ι x).range = (π x).ker
  /-- The action of `Q x` on `Z x` is conjugation. -/
  ι_smul : ∀ (x : J.X) (g : J.K x) (a : A x),
    ι x (Multiplicative.ofAdd (π x g • a)) = g * ι x (Multiplicative.ofAdd a) * g⁻¹
  /-- The subgroup `H_C` of every constraint. -/
  Hc : ∀ c : J.C, Subgroup (J.Local (J.scope c))
  /-- The element `z*_C` of every constraint. -/
  zstar : ∀ c : J.C, ∀ x : J.scope c, A x.1
  /-- Every constraint is the coset `z*_C H_C`. -/
  rel_eq : ∀ c : J.C, J.rel c =
    (fun x : J.scope c => ι x.1 (Multiplicative.ofAdd (zstar c x))) •
      (Hc c : Set (J.Local (J.scope c)))
  /-- The subgroup `H̄` of the product of the quotient groups. -/
  Hbar : Subgroup (∀ x, Q x)
  /-- `H̄` projects onto every `Q x`. -/
  Hbar_surjective : ∀ x, Function.Surjective (fun h : Hbar => (h : ∀ x, Q x) x)
  /-- The image of `H_C` in the quotient is the restriction of `H̄` to the scope. -/
  proj_Hc : ∀ c : J.C,
    (fun (t : J.Local (J.scope c)) (x : J.scope c) => π x.1 (t x)) '' (Hc c : Set _) =
      (fun (h : ∀ x, Q x) (x : J.scope c) => h x.1) '' (Hbar : Set (∀ x, Q x))
  /-- Every solution projects into `H̄`. -/
  sol_mem : ∀ y ∈ J.Sol, (fun x => π x (y x)) ∈ Hbar

attribute [instance] ShiftedForm.groupQ ShiftedForm.addCommGroupA ShiftedForm.moduleA
  ShiftedForm.actionA

namespace ShiftedForm

variable {p : ℕ} (D : ShiftedForm p)

/-- The product of the `Z x` over the scope of the constraint `c`, written additively. -/
abbrev Vloc (c : D.J.C) : Type := ∀ x : D.J.scope c, D.A x.1

/-- The inclusion of the product of the `Z x` over the scope of `c` in the product of the `K x`. -/
def incl (c : D.J.C) (a : D.Vloc c) : D.J.Local (D.J.scope c) :=
  fun x => D.ι x.1 (Multiplicative.ofAdd (a x))

/-- `K_{C,Z}`: the elements of the product of the `Z x` over the scope of `c` that lie in `H_C`. -/
def KCZ (c : D.J.C) : Set (D.Vloc c) :=
  {a | D.incl c a ∈ D.Hc c}

/-- The families `(a_C)` that are zero in `V_cok`: for one global element `z` of the product of all
`Z x`, every `a_C` agrees with the restriction of `z` modulo `K_{C,Z}`. -/
def cokRel : Set (∀ c, D.Vloc c) :=
  {a | ∃ z : ∀ x, D.A x, ∀ c, (a c - fun x : D.J.scope c => z x.1) ∈ D.KCZ c}

/-- The coordinatewise action of an element of the product of the `Q x` on the families `(a_C)`. -/
def act (h : ∀ x, D.Q x) (a : ∀ c, D.Vloc c) : ∀ c, D.Vloc c :=
  fun c x => h x.1 • a c x

/-- A model of the module `V_cok` of Proposition 2.5(2): a module `V` over the field with `p`
elements, with an action of `H̄`, and a surjective linear map `q` from the families `(a_C)` onto `V`
that is compatible with the actions and whose kernel is `cokRel`. -/
structure CokModel (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [DistribMulAction D.Hbar V] where
  /-- The quotient map onto `V_cok`. -/
  q : (∀ c, D.Vloc c) →ₗ[ZMod p] V
  q_surjective : Function.Surjective q
  q_eq_zero_iff : ∀ a : ∀ c, D.Vloc c, q a = 0 ↔ a ∈ D.cokRel
  q_act : ∀ (h : D.Hbar) (a : ∀ c, D.Vloc c), q (D.act (h : ∀ x, D.Q x) a) = h • q a

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]

/-- The element `c*` of `V_cok`: the class of the family `(-z*_C)`. -/
def cstar (M : D.CokModel V) : V :=
  M.q (fun c => - D.zstar c)

/-- `Φ` is the map of Proposition 2.5(2): whenever `y` is a global lift of `h ∈ H̄`, and for every
constraint `C` the element `incl (d C) * y|_{S_C}` is a lift of `h|_{S_C}` in `H_C`, the value
`Φ h` is the class of the family `d`. (With `y` the value of the chosen sections at `h`, the element
`d C` is the paper's `z` of the lift.) -/
def IsCocycleOf (M : D.CokModel V) (Φ : D.Hbar → V) : Prop :=
  ∀ (h : D.Hbar) (y : D.J.Assignment) (d : ∀ c, D.Vloc c),
    (∀ x, D.π x (y x) = (h : ∀ x, D.Q x) x) →
    (∀ c, D.incl c (d c) * D.J.proj (D.J.scope c) y ∈ D.Hc c) →
    Φ h = M.q d

/-- The variable `x` is in the support of the section `W₁ / W₂` of `V`: this section is isomorphic,
compatibly with the action of `H̄`, to a section `U₁ / U₂` of `Z x`, on which `H̄` acts through its
projection to `Q x`. The isomorphism is given by a linear map `f` from `W₁` to `Z x` with values in
`U₁`, onto `U₁` modulo `U₂`, with `f w ∈ U₂` exactly for `w ∈ W₂`, and compatible with the actions
modulo `U₂`. -/
def InSupport (W₁ W₂ : Submodule (ZMod p) V) (x : D.J.X) : Prop :=
  ∃ (U₁ U₂ : Submodule (ZMod p) (D.A x)) (f : W₁ →ₗ[ZMod p] D.A x),
    U₂ ≤ U₁ ∧
    (∀ (g : D.Q x), ∀ u ∈ U₁, g • u ∈ U₁) ∧
    (∀ (g : D.Q x), ∀ u ∈ U₂, g • u ∈ U₂) ∧
    (∀ w : W₁, f w ∈ U₁) ∧
    (∀ w : W₁, f w ∈ U₂ ↔ (w : V) ∈ W₂) ∧
    (∀ u ∈ U₁, ∃ w : W₁, f w - u ∈ U₂) ∧
    (∀ (h : D.Hbar) (w w' : W₁), (w' : V) = h • (w : V) →
      f w' - (h : ∀ x, D.Q x) x • f w ∈ U₂)

end ShiftedForm

end CosetCSP
