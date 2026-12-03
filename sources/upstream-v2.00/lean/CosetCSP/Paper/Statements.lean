/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import CosetCSP.Defs.Basic
import CosetCSP.Defs.Coh
import CosetCSP.Defs.Constructions
import CosetCSP.Defs.Groups
import CosetCSP.Defs.Shifted
import CosetCSP.Defs.Polynomials
import CosetCSP.Proofs.GroupRows
import CosetCSP.Proofs.Fixpoint
import CosetCSP.Proofs.MaltsevClosure
import CosetCSP.Proofs.QuotientPush
import CosetCSP.Proofs.Thm23General
import CosetCSP.Proofs.Pinning
import CosetCSP.Proofs.Subdirect
import CosetCSP.Proofs.Theorem24
import CosetCSP.Proofs.CocycleExact
import CosetCSP.Proofs.Normalize
import CosetCSP.Proofs.Lifting
import CosetCSP.Proofs.ClassInduction
import CosetCSP.Proofs.CentralCoordinates
import CosetCSP.Proofs.PolynomialExpectation
import CosetCSP.Proofs.PolynomialRepresentation
import CosetCSP.Proofs.Conventions
import CosetCSP.Proofs.SmallClaims

/-!
# The statements of Sections 2 and 3

One theorem for each claim, named by the paper's numbering.
-/

open scoped Pointwise
open scoped commutatorElement

namespace CosetCSP

/-! ## The conventions of Section 2: left commutators and the left-kernel normal form

The paper's commutator is `[a, b] = a b a⁻¹ b⁻¹`, and `a · z` means `a z a⁻¹`. The paper writes a
normal abelian subgroup `Z` additively; here everything is written multiplicatively, so
`(u − v) w` reads `u * v⁻¹ * w`.
-/

section Conventions

variable {K : Type} [Group K]

/-- Conventions, left commutators: `[a, bc] = [a, b] · b [a, c] b⁻¹`. -/
theorem conv_commutator_mul (a b c : K) : ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) :=
  conv_commutator_mul_proved a b c

/-- Conventions, the first displayed formula: `[a, zh] = (a · z − [a, h] · z) [a, h]`. It holds for
all elements of a group. -/
theorem conv_commutator_shift (a h z : K) :
    ⁅a, z * h⁆ = (a * z * a⁻¹) * (⁅a, h⁆ * z * ⁅a, h⁆⁻¹)⁻¹ * ⁅a, h⁆ :=
  conv_commutator_shift_proved a h z

/-- Conventions, the second displayed formula:
`[z_a a, zh] = (z_a + a · z − (a h a⁻¹) · z_a − [a, h] · z) [a, h]`. It holds for all elements of a
group, with the factors in this order. -/
theorem conv_commutator_shift_both (a h zₐ z : K) :
    ⁅zₐ * a, z * h⁆ = zₐ * (a * z * a⁻¹) * ((a * h * a⁻¹) * zₐ * (a * h * a⁻¹)⁻¹)⁻¹ *
      (⁅a, h⁆ * z * ⁅a, h⁆⁻¹)⁻¹ * ⁅a, h⁆ :=
  conv_commutator_shift_both_proved a h zₐ z

/-- Conventions, "In particular": let `Z` be a normal abelian subgroup. If `[a, h]` centralizes `Z`
then `[a, zh] = (a · z − z) [a, h]` for every `z` in `Z`. The commutator `[a, h]` centralizes `Z`
when `h` centralizes `Z`, and when `h` lies in `Z`. -/
theorem conv_commutator_centralizing (Z : Subgroup K) [Z.Normal] [IsMulCommutative Z] (a h : K) :
    (⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K) → ∀ z ∈ Z,
      ⁅a, z * h⁆ = (a * z * a⁻¹) * z⁻¹ * ⁅a, h⁆) ∧
    (h ∈ Subgroup.centralizer (Z : Set K) → ⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K)) ∧
    (h ∈ Z → ⁅a, h⁆ ∈ Subgroup.centralizer (Z : Set K)) :=
  conv_commutator_centralizing_proved Z a h

/-- Conventions, "zero leakage": let `Z` be a normal abelian subgroup and let `h` centralize `Z`.
Then `a h a⁻¹` centralizes `Z`, and `[z_a a, zh] = (a · z − z) [a, h]` for all `z_a`, `z` in `Z`. -/
theorem conv_commutator_no_leakage (Z : Subgroup K) [Z.Normal] [IsMulCommutative Z] (a h : K)
    (hh : h ∈ Subgroup.centralizer (Z : Set K)) :
    a * h * a⁻¹ ∈ Subgroup.centralizer (Z : Set K) ∧ ∀ zₐ ∈ Z, ∀ z ∈ Z,
      ⁅zₐ * a, z * h⁆ = (a * z * a⁻¹) * z⁻¹ * ⁅a, h⁆ :=
  conv_commutator_no_leakage_proved Z a h hh

variable {Q : Type} [Group Q]

/-- Conventions, left-kernel normal form: for a homomorphism `π : K → Q` with a section `σ`, every
element `y` is `z σ(π y)` for exactly one element `z` of the kernel. -/
theorem conv_normal_form (π : K →* Q) (σ : Q → K) (hσ : Function.RightInverse σ π) (y : K) :
    ∃! z : π.ker, y = z.val * σ (π y) :=
  conv_normal_form_proved π σ hσ y

/-- Conventions, the left action of `Q` on the kernel `Z` of `π`, for an ABELIAN kernel:
`q · z = σ(q) z σ(q)⁻¹` lies in `Z`, the identity of `Q` acts trivially, and
`(q q') · z = q · (q' · z)`. -/
theorem conv_left_action (π : K →* Q) [IsMulCommutative π.ker] (σ : Q → K)
    (hσ : Function.RightInverse σ π) (q q' : Q) (z : K) (hz : z ∈ π.ker) :
    σ q * z * (σ q)⁻¹ ∈ π.ker ∧ σ 1 * z * (σ 1)⁻¹ = z ∧
      σ (q * q') * z * (σ (q * q'))⁻¹ = σ q * (σ q' * z * (σ q')⁻¹) * (σ q)⁻¹ :=
  conv_left_action_proved π σ hσ q q' z hz

end Conventions

/-! ## Definition 2.1 and Definition 2.2: the claims made inside the definitions -/

/-- Definition 2.1, last sentence: the operation `m (a, b, c) = a b⁻¹ c`, taken coordinatewise,
preserves every constraint relation of a coset instance. -/
theorem def_2_1_maltsev (J : Instance) (hJ : J.IsCoset) (c : J.C)
    (a b d : J.Local (J.scope c)) (ha : a ∈ J.rel c) (hb : b ∈ J.rel c) (hd : d ∈ J.rel c) :
    a * b⁻¹ * d ∈ J.rel c :=
  def_2_1_maltsev_proved J hJ c a b d ha hb hd

/-- Definition 2.2: `Coh_k`-stable families are closed under arbitrary coordinatewise union. -/
theorem def_2_2_union_closed (J : Instance) (k : ℕ) (ℱ : Set J.Family)
    (hℱ : ∀ S ∈ ℱ, J.IsCohFamily k S) :
    J.IsCohFamily k (fun U => ⋃ S ∈ ℱ, S U) :=
  def_2_2_union_closed_proved J k ℱ hℱ

/-- Definition 2.2: the fixpoint is itself a `Coh_k`-family. -/
theorem def_2_2_fixpoint_isCohFamily (J : Instance) (k : ℕ) :
    J.IsCohFamily k (J.cohFixpoint k) :=
  def_2_2_fixpoint_isCohFamily_proved J k

/-- Definition 2.2: the fixpoint is the largest `Coh_k`-family. -/
theorem def_2_2_fixpoint_largest (J : Instance) (k : ℕ) (S : J.Family) (hS : J.IsCohFamily k S)
    (U : Finset J.X) (hU : U.card ≤ k) : S U ⊆ J.cohFixpoint k U :=
  def_2_2_fixpoint_largest_proved J k S hS U hU

/-- Definition 2.2, "iterates the two pruning rules to a fixpoint": every run of the removal process
ends at the fixpoint. A run starts from the starting sets; each step removes only tuples that one of
the two rules removes from the current family; the run ends when neither rule removes anything. -/
theorem def_2_2_iteration (J : Instance) (k n : ℕ) (S : ℕ → J.Family)
    (hstart : ∀ U : Finset J.X, U.card ≤ k → S 0 U = J.localSol U)
    (hstep : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k →
      S (i + 1) U ⊆ S i U ∧ ∀ t ∈ S i U, t ∉ S (i + 1) U → J.Removable k (S i) U t)
    (hend : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ S n U, ¬ J.Removable k (S n) U t)
    (U : Finset J.X) (hU : U.card ≤ k) : S n U = J.cohFixpoint k U :=
  def_2_2_iteration_proved J k n S hstart hstep hend U hU

/-- Definition 2.2, "the fixpoint is non-empty (equivalently `S ∅ ≠ ∅`)". -/
theorem def_2_2_nonempty_iff (J : Instance) (k : ℕ) :
    (∀ U : Finset J.X, U.card ≤ k → (J.cohFixpoint k U).Nonempty) ↔ J.Accepts k :=
  def_2_2_nonempty_iff_proved J k

/-- Definition 2.2, "`Coh_k` is sound": the restrictions of a solution lie in the fixpoint. -/
theorem def_2_2_sound_fixpoint (J : Instance) (k : ℕ) (y : J.Assignment) (hy : y ∈ J.Sol)
    (U : Finset J.X) (hU : U.card ≤ k) : J.proj U y ∈ J.cohFixpoint k U :=
  def_2_2_sound_fixpoint_proved J k y hy U hU

/-- Definition 2.2, "`Coh_k` is sound": an instance with a solution is accepted. -/
theorem def_2_2_sound (J : Instance) (k : ℕ) (h : J.Sol.Nonempty) : J.Accepts k :=
  def_2_2_sound_proved J k h

/-- Definition 2.2: `Coh_k` accepts if and only if a non-empty `Coh_k`-family exists. -/
theorem def_2_2_accepts_iff (J : Instance) (k : ℕ) :
    J.Accepts k ↔ ∃ S : J.Family, J.IsCohFamily k S ∧ (S ∅).Nonempty :=
  def_2_2_accepts_iff_proved J k

/-- Definition 2.2: the fixpoint of the first rule alone is a `k`-consistent family. -/
theorem def_2_2_consFixpoint_isConsistent (J : Instance) (k : ℕ) :
    J.IsConsistentFamily k (J.consFixpoint k) :=
  def_2_2_consFixpoint_isConsistent_proved J k

/-- Definition 2.2: the fixpoint of the first rule alone is the greatest `k`-consistent family. -/
theorem def_2_2_consFixpoint_largest (J : Instance) (k : ℕ) (S : J.Family)
    (hS : J.IsConsistentFamily k S) (U : Finset J.X) (hU : U.card ≤ k) :
    S U ⊆ J.consFixpoint k U :=
  def_2_2_consFixpoint_largest_proved J k S hS U hU

/-- Definition 2.2, "running rule (1) alone yields the greatest `k`-consistent family": every run
of the first rule alone, from the starting sets until it removes nothing, ends at that family. -/
theorem def_2_2_iteration_ruleOne (J : Instance) (k n : ℕ) (S : ℕ → J.Family)
    (hstart : ∀ U : Finset J.X, U.card ≤ k → S 0 U = J.localSol U)
    (hstep : ∀ i < n, ∀ U : Finset J.X, U.card ≤ k →
      S (i + 1) U ⊆ S i U ∧ ∀ t ∈ S i U, t ∉ S (i + 1) U → J.RemovableByRuleOne k (S i) U t)
    (hend : ∀ U : Finset J.X, U.card ≤ k → ∀ t ∈ S n U, ¬ J.RemovableByRuleOne k (S n) U t)
    (U : Finset J.X) (hU : U.card ≤ k) : S n U = J.consFixpoint k U :=
  def_2_2_iteration_ruleOne_proved J k n S hstart hstep hend U hU

/-- `ℤ`-affine `k`-consistency is sound: an instance with a solution is accepted. -/
theorem def_2_2_affine_sound (J : Instance) (k : ℕ) (h : J.Sol.Nonempty) : J.AffineAccepts k :=
  def_2_2_affine_sound_proved J k h

/-- Definition 2.2, "whenever `Coh_k` solves the class, it accepts exactly the satisfiable
instances". -/
theorem def_2_2_solves_accepts_iff {𝒦 : GroupClass} {r k : ℕ} (h : CohSolves 𝒦 r k)
    (J : Instance) (hJ : J.IsCoset) (hK : J.Over 𝒦) (hr : J.Arity r) :
    J.Accepts k ↔ J.Sol.Nonempty :=
  def_2_2_solves_accepts_iff_proved h J hJ hK hr

/-! ## Theorem 2.3 -/

/-- Theorem 2.3(1), for the fixpoint: every set of the non-empty fixpoint of a coset instance is a
left coset of a subgroup. -/
theorem thm_2_3_1 (J : Instance) (hJ : J.IsCoset) (k : ℕ) (hacc : J.Accepts k)
    (U : Finset J.X) (hU : U.card ≤ k) :
    ∃ (H : Subgroup (J.Local U)) (g : J.Local U),
      J.cohFixpoint k U = g • (H : Set (J.Local U)) :=
  thm_2_3_1_proved J hJ k hacc U hU

/-- Theorem 2.3(2): the image of the non-empty fixpoint under surjective homomorphisms of the
domains is a non-empty `Coh_k`-family of the refined quotient instance, which is a coset
instance. -/
theorem thm_2_3_2 (J : Instance) (hJ : J.IsCoset) (r k : ℕ) (hr : J.Arity r) (hrk : r ≤ k)
    (hacc : J.Accepts k) (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]
    [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x) (hπ : ∀ x, Function.Surjective (π x)) :
    (J.quotInst K' π (J.cohFixpoint k) r).IsCoset ∧
    (J.quotInst K' π (J.cohFixpoint k) r).IsCohFamily k
      (fun U => J.mapLocal (fun x => π x) U '' J.cohFixpoint k U) ∧
    (J.mapLocal (fun x => π x) ∅ '' J.cohFixpoint k ∅).Nonempty :=
  thm_2_3_2_proved J hJ r k hr hrk hacc K' π hπ

/-- Theorem 2.3(2), second half: on every set of at most `r` variables the image family is the
fixpoint of the refined quotient instance. -/
theorem thm_2_3_2_small (J : Instance) (hJ : J.IsCoset) (r k : ℕ) (hr : J.Arity r) (hrk : r ≤ k)
    (hacc : J.Accepts k) (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)]
    [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x) (hπ : ∀ x, Function.Surjective (π x))
    (U : Finset J.X) (hU : U.card ≤ r) :
    (J.quotInst K' π (J.cohFixpoint k) r).cohFixpoint k U =
      J.mapLocal (fun x => π x) U '' J.cohFixpoint k U :=
  thm_2_3_2_small_proved J hJ r k hr hrk hacc K' π hπ U hU

/-- Theorem 2.3(2), general form for any non-empty `Coh_k`-stable family `S`:
if `S` is Maltsev-closed on every set of at most `k` variables then the refined quotient instance
is a coset CSP; the pushforward family is a non-empty `Coh_k`-stable family on the refined quotient
instance and on any coarser quotient instance satisfied by the image; and on the refined quotient
instance the image agrees with the `Coh_k`-fixpoint on every set of at most `r` variables. -/
theorem thm_2_3_2_general
    (J : Instance) (r k : ℕ) (hr : J.Arity r) (hrk : r ≤ k)
    (S : J.Family) (hS : J.IsCohFamily k S) (hne : (S ∅).Nonempty)
    (K' : J.X → Type) [∀ x, Group (K' x)] [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)]
    (q : ∀ x, J.K x →* K' x) (hq : ∀ x, Function.Surjective (q x)) :
    ((∀ U : Finset J.X, U.card ≤ k → ∀ a ∈ S U, ∀ b ∈ S U, ∀ c ∈ S U, a * b⁻¹ * c ∈ S U) →
      (J.quotInst K' q S r).IsCoset) ∧
    (J.quotInst K' q S r).IsCohFamily k (fun U => J.mapLocal (fun x => q x) U '' S U) ∧
    (J.mapLocal (fun x => q x) ∅ '' S ∅).Nonempty ∧
    (∀ (CQ : Type) [Fintype CQ] (scopeQ : CQ → Finset J.X)
       (relQ : ∀ c : CQ, Set (∀ x : scopeQ c, K' x)),
       (∀ c : CQ, (scopeQ c).card ≤ k →
         J.mapLocal (fun x => q x) (scopeQ c) '' S (scopeQ c) ⊆ relQ c) →
       ({ X := J.X, K := K', C := CQ, scope := scopeQ, rel := relQ } : Instance).IsCohFamily k
         (fun U => J.mapLocal (fun x => q x) U '' S U)) ∧
    (∀ U : Finset J.X, U.card ≤ r →
      (J.quotInst K' q S r).cohFixpoint k U = J.mapLocal (fun x => q x) U '' S U) :=
  thm_2_3_2_general_proved J r k hr hrk S hS hne K' q hq

/-- Theorem 2.3(2), fixpoint Maltsev-closure clause: the non-empty `Coh_k`-fixpoint of a coset
instance is Maltsev-closed on every set of at most `k` variables (by Theorem 2.3(1)). -/
theorem thm_2_3_2_fixpoint_maltsev
    (J : Instance) (hJ : J.IsCoset) (k : ℕ) (hacc : J.Accepts k)
    (U : Finset J.X) (hU : U.card ≤ k) :
    ∀ a ∈ J.cohFixpoint k U, ∀ b ∈ J.cohFixpoint k U, ∀ c ∈ J.cohFixpoint k U,
      a * b⁻¹ * c ∈ J.cohFixpoint k U :=
  thm_2_3_2_fixpoint_maltsev_proved J hJ k hacc U hU

/-- Theorem 2.3(3), Exact Pinning-Lifting, containment: if `Coh_{k'}` solves a class of instances
that is closed under pinning, then for an instance of the class every `Coh_{k'+m}`-family consists,
on every set of at most `m` variables, of restrictions of solutions. -/
theorem thm_2_3_3_family (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (S : J.Family) (hS : J.IsCohFamily (k' + m) S)
    (U₀ : Finset J.X) (hU₀ : U₀.card ≤ m) : S U₀ ⊆ J.proj U₀ '' J.Sol :=
  thm_2_3_3_family_proved 𝒞 hpin k' m hsolve J hJ S hS U₀ hU₀

/-- Theorem 2.3(3), Exact Pinning-Lifting, for the fixpoint: on every set of at most `m` variables
the fixpoint of `Coh_{k'+m}` is exactly the set of restrictions of the solutions. -/
theorem thm_2_3_3 (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (U₀ : Finset J.X) (hU₀ : U₀.card ≤ m) :
    J.cohFixpoint (k' + m) U₀ = J.proj U₀ '' J.Sol :=
  thm_2_3_3_proved 𝒞 hpin k' m hsolve J hJ U₀ hU₀

/-- Theorem 2.3(3), Exact Pinning-Lifting, equality on a constraint: if a set of a
`Coh_{k'+m}`-family is imposed as a constraint of the instance, on a scope of at most `m` variables,
then it is exactly the set of restrictions of the solutions. -/
theorem thm_2_3_3_constraint (𝒞 : Instance → Prop)
    (hpin : ∀ J : Instance, 𝒞 J → ∀ (x : J.X) (a : J.K x), 𝒞 (J.pin x a)) (k' m : ℕ)
    (hsolve : ∀ J : Instance, 𝒞 J → J.Accepts k' → J.Sol.Nonempty)
    (J : Instance) (hJ : 𝒞 J) (S : J.Family) (hS : J.IsCohFamily (k' + m) S)
    (c : J.C) (hc : J.rel c = S (J.scope c)) (hcard : (J.scope c).card ≤ m) :
    S (J.scope c) = J.proj (J.scope c) '' J.Sol :=
  thm_2_3_3_constraint_proved 𝒞 hpin k' m hsolve J hJ S hS c hc hcard

/-- Theorem 2.3(3), "as holds on every scope and every set of at most `r` variables of the refined
quotient instance": the image of `S` on every scope of `J`, and on every set of at most `r`
variables, is imposed as a constraint of the refined quotient instance. -/
theorem thm_2_3_3_scopes (J : Instance) (K' : J.X → Type) [∀ x, Group (K' x)]
    [∀ x, Fintype (K' x)] [∀ x, DecidableEq (K' x)] (π : ∀ x, J.K x →* K' x)
    (S : J.Family) (r : ℕ) :
    (∀ c : J.C, (J.quotInst K' π S r).rel (.inl c) =
      J.mapLocal (fun x => π x) (J.scope c) '' S (J.scope c)) ∧
    (∀ (U : Finset J.X) (hU : U.card ≤ r), (J.quotInst K' π S r).rel (.inr ⟨U, hU⟩) =
      J.mapLocal (fun x => π x) U '' S U) :=
  thm_2_3_3_scopes_proved J K' π S r

/-! ## Theorem 2.4(1), in terms of functions

The two consequences of the Nullstellensatz representations of Theorem 2.4(1) that Section 3 uses,
stated for functions on the tuples instead of polynomials: a function of the tuples on a set of
variables is the same thing as a polynomial in the coordinates of these variables, reduced by the
field equations.
-/

/-- Theorem 2.4(1), refutation clause, function form: for a finite family of finite `p`-groups and
every arity there is a width `k` such that a coset instance with a `ℤ`-affine `k`-solution on some
`k`-consistent family has a solution. -/
theorem thm_2_4_1_refutation (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
        J.Sol.Nonempty :=
  thm_2_4_1_refutation_proved p G hG r hr

/-- Theorem 2.4(1), "In particular", function form: for a finite family of finite `p`-groups and
every arity `r` there is a width `k` such that, for every satisfiable coset instance, every finite
sum of functions of at most `r` variables each that vanishes on all solutions has expectation `0`
modulo `p` under every `ℤ`-affine `k`-solution on every `k`-consistent family. -/
theorem thm_2_4_1_expectation (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (D : Type) [Fintype D] (T : D → Finset J.X) (f : ∀ d, J.Local (T d) → ZMod p),
        (∀ d, (T d).card ≤ r) →
        (∀ y ∈ J.Sol, ∑ d, f d (J.proj (T d) y) = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
          ∑ d, ∑ t : J.Local (T d), (w (T d) t : ZMod p) * f d t = 0 :=
  thm_2_4_1_expectation_proved p G hG r hr

/-! ## Theorem 2.4(1), in terms of polynomials

The printed form: coordinates of a central series, polynomials in these coordinates, the ideal
generated by coset-defining polynomials and the field equations, Nullstellensatz representations of
bounded scope-width. The statements hold for every choice of coordinates and of coset-defining
polynomials, and with no bound on the total degree.
-/

/-- Theorem 2.4(1), the coordinates: every group of order `p ^ L` has coordinates of a central
series with factors of order `p`, in which the multiplication is the sum of the coordinates up to a
correction that depends on the earlier coordinates only. -/
theorem thm_2_4_1_coordinates (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (L : ℕ)
    (hG : Nat.card G = p ^ L) :
    ∃ e : G ≃ (Fin L → ZMod p), IsCentralSeriesCoordinates p e :=
  thm_2_4_1_coordinates_proved p G L hG

/-- Theorem 2.4(1), Nullstellensatz membership: for a finite family of finite `p`-groups and every
arity `r` there is a width `k` such that, for every satisfiable coset instance, every polynomial of
group-variable degree at most `r` that vanishes on all solutions has a Nullstellensatz
representation of scope-width at most `k`. -/
theorem thm_2_4_1_nullstellensatz (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (gen : J.C → Set (MvPolynomial κ.Var (ZMod p))), κ.IsDefining gen →
      ∀ F : MvPolynomial κ.Var (ZMod p), κ.GroupDegreeLE r F →
        (∀ y ∈ J.Sol, MvPolynomial.eval (κ.point y) F = 0) → κ.HasRepresentation gen k F :=
  thm_2_4_1_nullstellensatz_proved p G hG r hr

/-- Theorem 2.4(1), "Moreover": there is a width `k` such that, for every coset instance without a
solution, the polynomial `1` has a Nullstellensatz representation of scope-width at most `k`. -/
theorem thm_2_4_1_nullstellensatz_one (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      ¬ J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (gen : J.C → Set (MvPolynomial κ.Var (ZMod p))), κ.IsDefining gen →
        κ.HasRepresentation gen k 1 :=
  thm_2_4_1_nullstellensatz_one_proved p G hG r hr

/-- Theorem 2.4(1), "In particular", for polynomials: there is a width `k` such that, for every
satisfiable coset instance, every polynomial of group-variable degree at most `r` that vanishes on
all solutions has expectation `0` modulo `p` under every `ℤ`-affine `k`-solution on every
`k`-consistent family. -/
theorem thm_2_4_1_expectation_poly (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (hG : ∀ i, IsPGroup p (G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      J.Sol.Nonempty →
      ∀ (κ : J.Coordinates p) (F : MvPolynomial κ.Var (ZMod p)), κ.GroupDegreeLE r F →
        (∀ y ∈ J.Sol, MvPolynomial.eval (κ.point y) F = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily k S → J.IsAffineSol k S w →
          κ.expectation w F = 0 :=
  thm_2_4_1_expectation_poly_proved p G hG r hr

/-! ## Theorem 2.4(2) -/

/-- Theorem 2.4(2), nilpotent completeness: for a finite family of finite nilpotent groups and every
arity, `ℤ`-affine `k`-consistency of some constant width solves the coset instances, and so does
`Coh_k`. -/
theorem thm_2_4_2 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsNilpotent (G i)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, AffineSolves (familyClass G) r k ∧ CohSolves (familyClass G) r k :=
  thm_2_4_2_proved G r hr

/-! ## Proposition 2.5(1) -/

/-- Proposition 2.5(1), subdirect reduction: let `N₁`, `N₂` be normal subgroups of `Γ` with trivial
intersection. If `Coh_k` solves the instances of arity `2 r` over a class `𝒦` together with `Γ / N₁`
and `Γ / N₂`, then `Coh_k` solves the instances of arity `r` over `𝒦` together with `Γ`. -/
theorem prop_2_5_1 (𝒦 : GroupClass) (Γ : Type) [Group Γ] [Finite Γ] (N₁ N₂ : Subgroup Γ)
    [N₁.Normal] [N₂.Normal] (hN : N₁ ⊓ N₂ = ⊥) (r k : ℕ)
    (hsolve : CohSolves
      (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ ⧸ N₁) ∨ Nonempty (K ≃* Γ ⧸ N₂))
      (2 * r) k) :
    CohSolves (fun (K : Type) [Group K] => 𝒦 K ∨ Nonempty (K ≃* Γ)) r k :=
  prop_2_5_1_proved 𝒦 Γ N₁ N₂ hN r k hsolve

/-- Proposition 2.5(1), "In particular": if every finite family drawn from a class of groups is
solved by constant-width `Coh_k` at every arity, the same holds for the class of the subdirect
products of finitely many of its groups (direct products among them). -/
theorem prop_2_5_1_products (𝒦 : GroupClass) (h : SolvedAtEveryArity 𝒦) :
    SolvedAtEveryArity (fun (Γ : Type) [Group Γ] => IsSubdirectProductOf 𝒦 Γ) :=
  prop_2_5_1_products_proved 𝒦 h

/-- Proposition 2.5(1), "in particular, whenever `Γ` is non-monolithic": a finite NON-TRIVIAL group
that does not have exactly one minimal normal subgroup has two non-trivial normal subgroups with
trivial intersection. -/
theorem prop_2_5_1_nonmonolithic (Γ : Type) [Group Γ] [Finite Γ] [Nontrivial Γ]
    (h : ¬ ∃! N : Subgroup Γ, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup Γ, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ N₁ N₂ : Subgroup Γ, N₁.Normal ∧ N₂.Normal ∧ N₁ ≠ ⊥ ∧ N₂ ≠ ⊥ ∧ N₁ ⊓ N₂ = ⊥ :=
  prop_2_5_1_nonmonolithic_proved Γ h

/-! ## Proposition 2.5(2) -/

/-- Proposition 2.5(2), universal 1-cocycle exactness, for an instance in standard shifted form and
a model `V` of the module `V_cok`: the map `Φ` of the proposition exists (so it does not depend on
the lifts or on the sections), it is a 1-cocycle of `H̄` in `V_cok`, and the instance has a solution
if and only if `c*` is a value of `Φ`. -/
theorem prop_2_5_2 (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction D.Hbar V] (M : D.CokModel V) :
    ∃ Φ : D.Hbar → V, D.IsCocycleOf M Φ ∧ groupCohomology.IsCocycle₁ Φ ∧
      (D.J.Sol.Nonempty ↔ ∃ h : D.Hbar, Φ h = D.cstar M) :=
  prop_2_5_2_proved p D V M

/-- Proposition 2.5(2): a model of the module `V_cok` exists for every instance in standard shifted
form. -/
theorem prop_2_5_2_cokModel_exists (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : DistribMulAction D.Hbar V),
      Nonempty (D.CokModel V) :=
  prop_2_5_2_cokModel_exists_proved p D

/-- Proposition 2.5(2), the normalizations. Let `J` be a coset instance of arity `r` with
non-empty `Coh_k` fixpoint, `r ≤ k`, and let `Z x` be abelian normal subgroups of exponent `p`
such that on every set of at most `r` variables the image of the fixpoint is the set of
restrictions of the solutions of the refined quotient instance. Then there is an instance in
standard shifted form, on the same variables, in which every set of at most `r` variables is the
scope of a constraint, with a non-empty `Coh_k`-family, which is the `Coh_k` fixpoint of the new
instance (the family is "unchanged"), whose sets on the scopes are the
constraints and whose refined quotient instance has solution set `H̄`. Its domain groups are
subgroups of the groups `K x` (the embeddings `κ x`), and it is the translate of `J` by an
assignment `g`: the solutions of `J` are the assignments `g * κ y` for the solutions `y` of the new
instance, and the family consists of the tuples `s` with `g * κ s` in the fixpoint of `J`. Its
quotient groups are subgroups of the groups `K x / Z x`, namely the translates by `g` of the images
of the sets of the fixpoint on the single variables; and its subgroups `Z x` are the given ones. -/
theorem prop_2_5_2_normalization (p : ℕ) [Fact p.Prime] (J : Instance) (hJ : J.IsCoset)
    (r k : ℕ) (hr : J.Arity r) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hacc : J.Accepts k)
    (Z : ∀ x, Subgroup (J.K x)) [∀ x, (Z x).Normal] [∀ x, Fintype (J.K x ⧸ Z x)]
    [∀ x, DecidableEq (J.K x ⧸ Z x)]
    (hZcomm : ∀ x, ∀ a ∈ Z x, ∀ b ∈ Z x, a * b = b * a) (hZp : ∀ x, ∀ a ∈ Z x, a ^ p = 1)
    (hlift : ∀ T : Finset J.X, T.card ≤ r →
      J.mapLocal (fun x => QuotientGroup.mk' (Z x)) T '' J.cohFixpoint k T =
        (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).proj T ''
          (J.quotInst (fun x => J.K x ⧸ Z x) (fun x => QuotientGroup.mk' (Z x))
            (J.cohFixpoint k) r).Sol) :
    ∃ (D : ShiftedForm p) (_ : ∀ x, Fintype (D.Q x)) (_ : ∀ x, DecidableEq (D.Q x))
      (S : D.J.Family) (e : D.J.X ≃ J.X) (κ : ∀ x, D.J.K x →* J.K (e x)) (g : J.Assignment),
      D.J.Arity r ∧ D.J.IsCohFamily k S ∧
      (∀ U : Finset D.J.X, U.card ≤ k → D.J.cohFixpoint k U = S U) ∧ (S ∅).Nonempty ∧
      (∀ c, D.J.rel c = S (D.J.scope c)) ∧
      (∀ U : Finset D.J.X, U.card ≤ r → ∃ c, D.J.scope c = U) ∧
      (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) ∧
      (D.J.Sol.Nonempty ↔ J.Sol.Nonempty) ∧
      (∀ y ∈ D.J.Sol, ∃ z ∈ J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      (∀ z ∈ J.Sol, ∃ y ∈ D.J.Sol, ∀ x, z (e x) = g (e x) * κ x (y x)) ∧
      (∀ U : Finset D.J.X, U.card ≤ k → ∀ s : D.J.Local U, s ∈ S U ↔
        ∃ t ∈ J.cohFixpoint k (U.map e.toEmbedding),
          ∀ x : U, t ⟨e x, Finset.mem_map_of_mem e.toEmbedding x.2⟩ = g (e x) * κ x (s x)) ∧
      ∀ x : D.J.X, Function.Injective (κ x) ∧ ∃ f : D.Q x →* J.K (e x) ⧸ Z (e x),
        Function.Injective f ∧
        (∀ y, QuotientGroup.mk' (Z (e x)) (κ x y) = f (D.π x y)) ∧
        ((κ x).comp (D.ι x)).range = Z (e x) ∧
        ∀ q : J.K (e x) ⧸ Z (e x),
          q ∈ f.range ↔ ∃ t ∈ J.cohFixpoint k {e x},
            QuotientGroup.mk' (Z (e x)) (t ⟨e x, Finset.mem_singleton_self (e x)⟩) =
              QuotientGroup.mk' (Z (e x)) (g (e x)) * q :=
  prop_2_5_2_normalization_proved p J hJ r k hr hr1 hrk hacc Z hZcomm hZp hlift

/-! ## Proposition 2.5(3) -/

/-- Proposition 2.5(3), composition-factor locality, for an instance in standard shifted form and a
model `V` of `V_cok`. Let `W₁ / W₂` be a simple section of `V` (a composition factor `L`). Then
`L` is isomorphic to a section of `Z x` for some variable `x`; for every such `x` the elements of
`H̄` with trivial coordinate at `x` act trivially on `L`; and `O_p (H̄ / K_L) = 1`, where `K_L` is
the kernel of the action of `H̄` on `L`. -/
theorem prop_2_5_3 (p : ℕ) [Fact p.Prime] (D : ShiftedForm p) (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction D.Hbar V] (M : D.CokModel V)
    (W₁ W₂ : Submodule (ZMod p) V)
    (hW₁ : ∀ (h : D.Hbar), ∀ w ∈ W₁, h • w ∈ W₁) (hW₂ : ∀ (h : D.Hbar), ∀ w ∈ W₂, h • w ∈ W₂)
    (hle : W₂ ≤ W₁) (hne : W₂ ≠ W₁)
    (hsimple : ∀ W : Submodule (ZMod p) V, (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
      W₂ ≤ W → W ≤ W₁ → W = W₂ ∨ W = W₁) :
    (∃ x, D.InSupport W₁ W₂ x) ∧
    (∀ x, D.InSupport W₁ W₂ x →
      ∀ h : D.Hbar, (h : ∀ x, D.Q x) x = 1 → ∀ w ∈ W₁, h • w - w ∈ W₂) ∧
    (∀ (N : Subgroup D.Hbar) [N.Normal],
      (N : Set D.Hbar) = {h | ∀ w ∈ W₁, h • w - w ∈ W₂} → pCore p (D.Hbar ⧸ N) = ⊥) :=
  prop_2_5_3_proved p D V M W₁ W₂ hW₁ hW₂ hle hne hsimple

/-! ## Lemma 3.1 -/

/-- Lemma 3.1, Hall simultaneous alignment. For finite solvable groups `L x` with a Sylow
`p`-subgroup `Q x` and a Hall `p'`-subgroup `R x` each, every subgroup `H` of the product has a
conjugate `g H g⁻¹ = P R'` with `P` inside the product of the `Q x`, `R'` inside the product of the
`R x`, `P` a Sylow `p`-subgroup and `R'` a Hall `p'`-subgroup of `g H g⁻¹`; and `P` is the
intersection of `g H g⁻¹` with the product of the `Q x`. -/
theorem lem_3_1 (p : ℕ) [Fact p.Prime] {X : Type} [Finite X] (L : X → Type) [∀ x, Group (L x)]
    [∀ x, Finite (L x)] [∀ x, Group.IsSolvable (L x)] (Q R : ∀ x, Subgroup (L x))
    (hQ : ∀ x, IsSylowIn p (Q x) ⊤) (hR : ∀ x, IsHallPrimeIn p (R x) ⊤)
    (H : Subgroup (∀ x, L x)) :
    ∃ (g : ∀ x, L x) (P R' : Subgroup (∀ x, L x)),
      (P : Set (∀ x, L x)) * (R' : Set (∀ x, L x)) =
        (H.map (MulAut.conj g).toMonoidHom : Set (∀ x, L x)) ∧
      P ≤ Subgroup.pi Set.univ Q ∧ R' ≤ Subgroup.pi Set.univ R ∧
      IsSylowIn p P (H.map (MulAut.conj g).toMonoidHom) ∧
      IsHallPrimeIn p R' (H.map (MulAut.conj g).toMonoidHom) ∧
      H.map (MulAut.conj g).toMonoidHom ⊓ Subgroup.pi Set.univ Q = P :=
  lem_3_1_proved p L Q R hQ hR H

/-- Lemma 3.1, "Moreover", for instances: if the solution set of a coset instance over finite
solvable groups is a subgroup `H`, then the conjugating element `g` of the lemma can be chosen so
that, after conjugating the instance by `g`, the instance restricted to the Sylow subgroups `Q x`
has solution set exactly `P`. -/
theorem lem_3_1_instance (p : ℕ) [Fact p.Prime] (J : Instance) (hJ : J.IsCoset)
    [∀ x, Group.IsSolvable (J.K x)] (Q R : ∀ x, Subgroup (J.K x))
    (hQ : ∀ x, IsSylowIn p (Q x) ⊤) (hR : ∀ x, IsHallPrimeIn p (R x) ⊤)
    (H : Subgroup J.Assignment) (hH : J.Sol = (H : Set J.Assignment)) :
    ∃ (g : J.Assignment) (P R' : Subgroup J.Assignment),
      (P : Set J.Assignment) * (R' : Set J.Assignment) =
        (H.map (MulAut.conj g).toMonoidHom : Set J.Assignment) ∧
      P ≤ Subgroup.pi Set.univ Q ∧ R' ≤ Subgroup.pi Set.univ R ∧
      IsSylowIn p P (H.map (MulAut.conj g).toMonoidHom) ∧
      IsHallPrimeIn p R' (H.map (MulAut.conj g).toMonoidHom) ∧
      ((J.conj g).restrictDomains Q).Sol =
        {y | (fun x => ((y x : Q x) : J.K x)) ∈ P} :=
  lem_3_1_instance_proved p J hJ Q R hQ hR H hH

/-- Lemma 3.1, "(so `L_x = Q_{p,x} R_x`)": a finite group is the product of a Sylow `p`-subgroup
and a Hall `p'`-subgroup. -/
theorem lem_3_1_factorization (p : ℕ) [Fact p.Prime] {L : Type} [Group L] [Finite L]
    (Q R : Subgroup L) (hQ : IsSylowIn p Q ⊤) (hR : IsHallPrimeIn p R ⊤) :
    (Q : Set L) * (R : Set L) = Set.univ :=
  lem_3_1_factorization_proved p Q R hQ hR

/-! ## Proposition 3.2 -/

/-- Proposition 3.2, central lifting. Let `G` be a finite family of finite solvable groups, closed
under subgroups, whose coset instances of every arity are solved by `Coh_k` for some `k`. Let `Γ` be
a finite solvable group with a central subgroup `Z` of exponent `p` such that `Γ / Z` belongs to the
family. Then for every arity some `Coh_k` solves the coset instances over the family together with
`Γ`. -/
theorem prop_3_2 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)] (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ] (Z : Subgroup Γ)
    [Z.Normal] (hZc : Z ≤ Subgroup.center Γ) (hZp : ∀ z ∈ Z, z ^ p = 1)
    (hΓ : ∃ i, Nonempty (Γ ⧸ Z ≃* G i)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, CohSolves (fun (K : Type) [Group K] => familyClass G K ∨ Nonempty (K ≃* Γ)) r k :=
  prop_3_2_proved G hsub hsolve p Γ Z hZc hZp hΓ r hr

/-! ## Lemma 3.3 -/

/-- Lemma 3.3, dual-socle vanishing. Let `G` be a finite family of finite solvable groups, closed
under subgroups, whose coset instances of every arity are solved by `Coh_k` for some `k`, and let
`r ≥ 1`. There is a width `k₁` such that for every `k ≥ k₁` the following holds. Let an instance of
arity `r` be in standard shifted form with all quotient groups `Q x` in the family, and let `S` be a
non-empty `Coh_k`-family of it whose sets on the scopes are the constraints and whose sets on at
most `r` variables are cosets, such that `H̄` is the solution set of the refined quotient instance.
Let `W` be a submodule of `V_cok` preserved by `H̄`, and `x₁` a variable such that the elements of
`H̄` with trivial coordinate at `x₁` act trivially on `V_cok / W`. If `Φ` maps these elements into
`W`, then `c*` lies in `W`. -/
theorem lem_3_3 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.Arity r → (∀ x, familyClass G (D.Q x)) →
        ∀ S : D.J.Family, D.J.IsCohFamily k S → (S ∅).Nonempty →
        (∀ c, D.J.rel c = S (D.J.scope c)) →
        (∀ U : Finset D.J.X, U.card ≤ r →
          ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U))) →
        (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
        ∀ x₁ : D.J.X,
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W :=
  lem_3_3_proved p G hsub hsolve r hr

/-- Lemma 3.3 in the printed form: `W` is a maximal proper submodule of `V_cok` preserved by `H̄`,
and `x₁` is a variable in the support of `L = V_cok / W`. If `Φ` maps the elements of `H̄` with
trivial coordinate at `x₁` into `W`, then `c*` lies in `W`. -/
theorem lem_3_3_printed (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)]
    (hsub : ∀ (i : ι) (H : Subgroup (G i)), ∃ j, Nonempty (H ≃* G j))
    (hsolve : ∀ r' : ℕ, 1 ≤ r' → ∃ k₀ : ℕ, CohSolves (familyClass G) r' k₀)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.Arity r → (∀ x, familyClass G (D.Q x)) →
        ∀ S : D.J.Family, D.J.IsCohFamily k S → (S ∅).Nonempty →
        (∀ c, D.J.rel c = S (D.J.scope c)) →
        (∀ U : Finset D.J.X, U.card ≤ r →
          ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U))) →
        (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) → W ≠ ⊤ →
          (∀ W' : Submodule (ZMod p) V, (∀ (h : D.Hbar), ∀ w ∈ W', h • w ∈ W') →
            W ≤ W' → W' = W ∨ W' = ⊤) →
        ∀ x₁ : D.J.X, D.InSupport ⊤ W x₁ →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W := by
  obtain ⟨k₁, hk₁⟩ := lem_3_3 p G hsub hsolve r hr
  refine ⟨k₁, ?_⟩
  intro k hk D _ _ hD hQ S hS hne hrel hcos hsol V _ _ _ M Φ hΦ W hW hWtop hmax x₁ hx₁ hΦ₁
  have hloc := prop_2_5_3 p D V M ⊤ W (fun _ _ _ => Submodule.mem_top) hW le_top hWtop
    (fun W' hW' hle _ => hmax W' hW' hle)
  exact hk₁ k hk D hD hQ S hS hne hrel hcos hsol V M Φ hΦ W hW x₁
    (fun h hh v => hloc.2.1 x₁ hx₁ h hh v Submodule.mem_top) hΦ₁

/-- Lemma 3.3 with the printed width bound `k − 1 ≥ max (k₀ + r, k_NS)`. Here `k₀` is any width at
which `Coh` solves the coset instances of arity `r` over the family, and `k_NS` is any width for
which the expectation clause of Theorem 2.4(1), in terms of functions, holds at arity `r` for the
family of chosen Sylow `p`-subgroups `P i` of the groups of the family. The family need not be
closed under subgroups, and it need be solved at the arity `r` only. -/
theorem lem_3_3_bound (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)] (r : ℕ) (hr : 1 ≤ r)
    (P : ∀ i, Sylow p (G i)) (k₀ kNS : ℕ) (h₀ : CohSolves (familyClass G) r k₀)
    (hNS : ∀ J : Instance, J.IsCoset →
      J.Over (familyClass fun i => ((P i : Subgroup (G i)))) → J.Arity r → J.Sol.Nonempty →
      ∀ (E : Type) [Fintype E] (T : E → Finset J.X) (f : ∀ e, J.Local (T e) → ZMod p),
        (∀ e, (T e).card ≤ r) → (∀ y ∈ J.Sol, ∑ e, f e (J.proj (T e) y) = 0) →
        ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily kNS S → J.IsAffineSol kNS S w →
          ∑ e, ∑ t : J.Local (T e), (w (T e) t : ZMod p) * f e t = 0) :
    ∀ k : ℕ, max (k₀ + r) kNS + 1 ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.Arity r → (∀ x, familyClass G (D.Q x)) →
        ∀ S : D.J.Family, D.J.IsCohFamily k S → (S ∅).Nonempty →
        (∀ c, D.J.rel c = S (D.J.scope c)) →
        (∀ U : Finset D.J.X, U.card ≤ r →
          ∃ (H : Subgroup (D.J.Local U)) (g : D.J.Local U), S U = g • (H : Set (D.J.Local U))) →
        (D.J.quotInst D.Q D.π S r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) →
        ∀ x₁ : D.J.X,
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → ∀ v : V, h • v - v ∈ W) →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W :=
  lem_3_3_bound_proved p G r hr P k₀ kNS h₀ hNS

/-- Lemma 3.3 as printed, in one statement: for chosen Sylow `p`-subgroups of the groups of a finite
family of finite solvable groups there is a width `k_NS`, the one of the expectation clause of
Theorem 2.4(1) for these `p`-groups, such that for every width `k₀` at which `Coh` solves the coset
instances of arity `r` over the family, every `k` with `k − 1 ≥ max (k₀ + r) k_NS` and the non-empty
`Coh_k` fixpoint: if `W` is a maximal proper submodule of `V_cok` preserved by `H̄`, `x₁` a variable
in the support of `V_cok / W`, and `Φ` maps the elements of `H̄` with trivial coordinate at `x₁`
into `W`, then `c*` lies in `W`. -/
theorem lem_3_3_fixpoint (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsSolvable (G i)] (r : ℕ) (hr : 1 ≤ r)
    (P : ∀ i, Sylow p (G i)) :
    ∃ kNS : ℕ,
      (∀ J : Instance, J.IsCoset →
        J.Over (familyClass fun i => ((P i : Subgroup (G i)))) → J.Arity r → J.Sol.Nonempty →
        ∀ (E : Type) [Fintype E] (T : E → Finset J.X) (f : ∀ e, J.Local (T e) → ZMod p),
          (∀ e, (T e).card ≤ r) → (∀ y ∈ J.Sol, ∑ e, f e (J.proj (T e) y) = 0) →
          ∀ (S : J.Family) (w : J.Weights), J.IsConsistentFamily kNS S → J.IsAffineSol kNS S w →
            ∑ e, ∑ t : J.Local (T e), (w (T e) t : ZMod p) * f e t = 0) ∧
      ∀ k₀ : ℕ, CohSolves (familyClass G) r k₀ → ∀ k : ℕ, max (k₀ + r) kNS + 1 ≤ k →
      ∀ (D : ShiftedForm p) [∀ x, Fintype (D.Q x)] [∀ x, DecidableEq (D.Q x)],
        D.J.IsCoset → D.J.Arity r → (∀ x, familyClass G (D.Q x)) → D.J.Accepts k →
        (∀ c, D.J.rel c = D.J.cohFixpoint k (D.J.scope c)) →
        (D.J.quotInst D.Q D.π (D.J.cohFixpoint k) r).Sol = (D.Hbar : Set (∀ x, D.Q x)) →
        ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction D.Hbar V]
          (M : D.CokModel V) (Φ : D.Hbar → V), D.IsCocycleOf M Φ →
        ∀ (W : Submodule (ZMod p) V), (∀ (h : D.Hbar), ∀ w ∈ W, h • w ∈ W) → W ≠ ⊤ →
          (∀ W' : Submodule (ZMod p) V, (∀ (h : D.Hbar), ∀ w ∈ W', h • w ∈ W') →
            W ≤ W' → W' = W ∨ W' = ⊤) →
        ∀ x₁ : D.J.X, D.InSupport ⊤ W x₁ →
          (∀ h : D.Hbar, (h : ∀ x, D.Q x) x₁ = 1 → Φ h ∈ W) →
          D.cstar M ∈ W := by
  obtain ⟨kNS, -, hNS⟩ := thm_2_4_1_expectation p (fun i => ((P i : Subgroup (G i))))
    (fun i => (P i).isPGroup') r hr
  refine ⟨kNS, hNS, ?_⟩
  intro k₀ h₀ k hk D _ _ hJ har hQ hacc hrel hsol V _ _ _ M Φ hΦ W hW hWtop hmax x₁ hx₁ hΦ₁
  have hrk : r ≤ k := by omega
  have hloc := prop_2_5_3 p D V M ⊤ W (fun _ _ _ => Submodule.mem_top) hW le_top hWtop
    (fun W' hW' hle _ => hmax W' hW' hle)
  exact lem_3_3_bound p G r hr P k₀ kNS h₀ hNS k hk D har hQ _
    (def_2_2_fixpoint_isCohFamily D.J k) hacc hrel
    (fun U hU => thm_2_3_1 D.J hJ k hacc U (hU.trans hrk)) hsol V M Φ hΦ W hW x₁
    (fun h hh v => hloc.2.1 x₁ hx₁ h hh v Submodule.mem_top) hΦ₁

/-! ## Lemma 3.4 -/

section Lemma34

variable {H V : Type} [Group H] [Finite H] (p : ℕ) [Fact p.Prime] [AddCommGroup V]
  [Module (ZMod p) V] [DistribMulAction H V] [SMulCommClass H (ZMod p) V] [Finite V]

/-- Lemma 3.4(1): `Φ (K_r) = U*_r` as sets. -/
theorem lem_3_4_1 (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    Φ '' actionKernelMod H (kernelChain Φ r) = kernelChain Φ (r + 1) :=
  lem_3_4_1_proved Φ hΦ r

/-- Lemma 3.4(2): `U*_r` is a submodule of `V` that the action of `H` preserves, and it contains
`U*_{r-1}`. -/
theorem lem_3_4_2 (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    (∃ U : Submodule (ZMod p) V, (U : Set V) = kernelChain Φ (r + 1) ∧
      ∀ (g : H), ∀ u ∈ U, g • u ∈ U) ∧
    kernelChain Φ r ⊆ kernelChain Φ (r + 1) :=
  lem_3_4_2_proved p Φ hΦ r

/-- Lemma 3.4(3), in terms of `H` and `V`: the chain stabilizes at some `r₀`. With `U* = U*_{r₀}`
and `K* = K_{r₀+1}`: `K*` is a normal subgroup, `U*` is a submodule preserved by `H`,
`Φ (K*) = U*` lies in the image of `Φ`, the value of `Φ` modulo `U*` depends only on the coset of
`K*`, and an element of `H` that acts trivially on `V / U*` lies in `K*`. -/
theorem lem_3_4_3 (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) :
    ∃ (r₀ : ℕ) (N : Subgroup H) (U : Submodule (ZMod p) V),
      kernelChain Φ (r₀ + 2) = kernelChain Φ (r₀ + 1) ∧
      (U : Set V) = kernelChain Φ (r₀ + 1) ∧
      (N : Set H) = actionKernelMod H (kernelChain Φ (r₀ + 1)) ∧
      N.Normal ∧
      (∀ (g : H), ∀ u ∈ U, g • u ∈ U) ∧
      Φ '' (N : Set H) = (U : Set V) ∧
      (U : Set V) ⊆ Set.range Φ ∧
      (∀ (g : H), ∀ n ∈ N, Φ (g * n) - Φ g ∈ U) ∧
      (∀ g : H, (∀ v : V, g • v - v ∈ U) → g ∈ N) :=
  lem_3_4_3_proved p Φ hΦ

end Lemma34

/-- Lemma 3.4, "normal subgroups `K_r`": for every index `r` of the chain, the elements of `H` that
act trivially modulo `kernelChain Φ r` form a normal subgroup. -/
theorem lem_3_4_normal {H V : Type} [Group H] [AddCommGroup V] [DistribMulAction H V]
    (Φ : H → V) (hΦ : groupCohomology.IsCocycle₁ Φ) (r : ℕ) :
    ∃ N : Subgroup H, (N : Set H) = actionKernelMod H (kernelChain Φ r) ∧ N.Normal :=
  lem_3_4_normal_proved Φ hΦ r

/-! ## Lemma 3.5 -/

section Lemma35

variable (p : ℕ) [Fact p.Prime] {A : Type} [Group A] [Finite A] [Group.IsSolvable A] [Nontrivial A]
  {T : Type} [Fintype T] (B : T → Type) [∀ j, Group (B j)]

/-- Lemma 3.5(1): let `A` be a non-trivial finite solvable group with `O_p(A) = 1` and let `Q` be a
subdirect product of groups `B j`, each isomorphic to `A`. Then `O_{p'}(Q)` projects non-trivially
to every factor. -/
theorem lem_3_5_1 (hA : pCore p A = ⊥) (e : ∀ j, B j ≃* A) (Q : Subgroup (∀ j, B j))
    (hQ : ∀ j, Function.Surjective (fun q : Q => (q : ∀ j, B j) j)) (j : T) :
    ∃ n ∈ pPrimeCore p Q, (n : ∀ j, B j) j ≠ 1 :=
  lem_3_5_1_proved p B hA e Q hQ j

/-- Lemma 3.5(2): in the situation of (1), let every `L j` be a finite, faithful, irreducible module
of `B j` over the field with `p` elements, and let `Q` act on the direct sum of the `L j`
coordinatewise through its projections. Then every 1-cocycle of `Q` in this module is a
1-coboundary. -/
theorem lem_3_5_2 (hA : pCore p A = ⊥) (e : ∀ j, B j ≃* A) (Q : Subgroup (∀ j, B j))
    (hQ : ∀ j, Function.Surjective (fun q : Q => (q : ∀ j, B j) j))
    (L : T → Type) [∀ j, AddCommGroup (L j)] [∀ j, Module (ZMod p) (L j)]
    [∀ j, DistribMulAction (B j) (L j)] [∀ j, SMulCommClass (B j) (ZMod p) (L j)]
    [∀ j, Finite (L j)]
    (hfaithful : ∀ j, ∀ b : B j, (∀ v : L j, b • v = v) → b = 1)
    (hirreducible : ∀ j, Nontrivial (L j) ∧ ∀ U : Submodule (ZMod p) (L j),
      (∀ (b : B j), ∀ u ∈ U, b • u ∈ U) → U = ⊥ ∨ U = ⊤)
    (Φ : Q → ∀ j, L j) (hΦ : groupCohomology.IsCocycle₁ Φ) :
    groupCohomology.IsCoboundary₁ Φ :=
  lem_3_5_2_proved p B hA e Q hQ L hfaithful hirreducible Φ hΦ

end Lemma35

/-! ## Theorem 3.6 -/

/-- Theorem 3.6. For every finite family of finite solvable groups and every arity `r ≥ 1` there is
a width `k ≥ r` such that, for every coset instance of arity at most `r` over the family,
cohomological `k`-consistency accepts the instance if and only if the instance has a solution. -/
theorem thm_3_6 {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)] (r : ℕ) (hr : 1 ≤ r) :
    ∃ k : ℕ, r ≤ k ∧ ∀ J : Instance, J.IsCoset → J.Over (familyClass G) → J.Arity r →
      (J.Accepts k ↔ J.Sol.Nonempty) :=
  thm_3_6_proved G r hr

end CosetCSP
