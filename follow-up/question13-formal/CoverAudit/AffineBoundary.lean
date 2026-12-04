import CoverAudit.AffineRootCover
import CoverAudit.TemplateRetraction

/-! Separate the prime-root case of the expanded-cover construction from the
remaining cases. The witness refers to a single map on a single original
sort. Every copy of that sort is restricted to the same fibre. -/
namespace Question13.Geometry
open Coh Descent Relational
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def rootFiber {K : Type} (z : X) (label : D z → K) (b : K) : TreeReduction.Domains D :=
  fun x => {a | ∀ h : x = z, label (h ▸ a) = b}

structure PrimeRootObstruction (P : Instance X D) (w : Operation D (Fin s)) where
  prime : ℕ
  [primeFact : Fact prime.Prime]
  arity : (s : ZMod prime) = 1
  root : X
  label : D root → ZMod prime
  linear : ∀ u, label (w root u) = ∑ n, label (u n)
  Y : Type
  [finiteY : Finite Y]
  parent : Y → X
  J : Instance Y (D ∘ parent)
  expanded : ExpandedAtoms P parent J
  compatible : Preserves J (fun y => w (parent y))
  subdirect : ∀ (y : Y) (a : D (parent y)), ∃ f ∈ J.Sol, f y = a
  distinct : ∀ c : J.C, (∃ f : Assign D, proj (J.scope c) (fun y => f (parent y)) ∉ J.rel c) →
    Function.Injective (fun i : J.scope c => parent i.1)
  blocked : ∀ b, ¬ TrialSol J (fun y => rootFiber root label b (parent y))
attribute [instance] PrimeRootObstruction.primeFact PrimeRootObstruction.finiteY

def RectangularAtoms [DecidableEq X] (P : Instance X D) : Prop :=
  ∀ (c : P.C) (i : P.scope c), Rectangular (P.rel c) i

private theorem castOperation {x z : X} (h : x = z) (u : Fin s → D x) :
    (h ▸ w x u : D z) = w z (fun n => h ▸ u n) := by cases h; rfl

private theorem castAssignment (f : Assign D) {x z : X} (h : x = z) :
    (h ▸ f x : D z) = f z := by cases h; rfl

theorem PrimeRootObstruction.expansion [Finite X] [DecidableEq X] [∀ x, Finite (D x)]
    (O : PrimeRootObstruction P w) (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (poly : Preserves P w) (critical : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (rect : RectangularAtoms P) :
    Nonempty (CrucialExpansion P w) := by
  classical
  let _ := Fintype.ofFinite O.Y
  let T := Finset.univ.filter (fun y : O.Y => O.parent y = O.root)
  have owns (i : T) : O.parent i.1 = O.root := (Finset.mem_filter.mp i.2).2
  let π (i : T) (a : D (O.parent i.1)) := O.label (owns i ▸ a)
  have diag (f : Assign D) : ∃ b, ∀ i : T, π i (f (O.parent i.1)) = b :=
    ⟨O.label (f O.root),fun i => congrArg O.label (castAssignment f (owns i))⟩
  have stable (i : T) (u : Fin s → D (O.parent i.1)) :
      π i (w (O.parent i.1) u) = ∑ n, π i (u n) :=
    (congrArg O.label (castOperation (w := w) (owns i) u)).trans (O.linear _)
  have blocked (b : ZMod O.prime) : ¬ TrialSol O.J (AffineRoot.trial T π b) := by
    rintro ⟨f,hf,values⟩
    exact O.blocked b ⟨f,hf,fun y e => values y (Finset.mem_filter.mpr ⟨Finset.mem_univ y,e⟩)⟩
  have labels := AffineRoot.incidenceLabels inh hw O.arity poly critical sd rect O.J O.expanded
    O.compatible O.subdirect O.distinct T π (fun i j => (owns i).trans (owns j).symm) diag stable blocked
  exact AffineRoot.expansionOfLabels O.root inh hw O.arity poly critical sd cc irr rect labels

/-- Only those full-domain instances not already covered by the
rectangular prime-root construction require another argument. -/
def RemainingOutsidePrimeRoot : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → Crucial P w → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P →
    ¬ Nonempty (ProjectedFailure P) → ¬ IdentityCandidate P w →
    ¬ (RectangularAtoms P ∧ Nonempty (PrimeRootObstruction P w)) → Nonempty (CrucialExpansion P w)

theorem remainingCover41_iff_outsidePrimeRoot : RemainingCover41 ↔ RemainingOutsidePrimeRoot := by
  classical
  constructor
  · intro cover X _ _ D _ s P w inh hw sp pp cr ne sd cc irr idc _
    exact cover P w inh hw sp pp cr ne sd cc irr idc
  · intro rest X _ _ D _ s P w inh hw sp pp cr ne sd cc irr idc
    by_cases prime : RectangularAtoms P ∧ Nonempty (PrimeRootObstruction P w)
    · obtain ⟨rect,⟨O⟩⟩ := prime
      exact O.expansion inh hw pp cr sd cc irr rect
    · exact rest P w inh hw sp pp cr ne sd cc irr idc prime

theorem question13General_of_outsidePrimeRoot (remaining : RemainingOutsidePrimeRoot) :
    Question13General :=
  question13General_of_remainingCover41 (remainingCover41_iff_outsidePrimeRoot.mpr remaining)

end
end Question13.Geometry
