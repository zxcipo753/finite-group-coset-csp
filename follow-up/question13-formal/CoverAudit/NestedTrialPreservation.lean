import CoverAudit.GeneralDividingFibre
import CoverAudit.TrialCoverAtDomain

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles
noncomputable section
variable {X : Type} [DecidableEq X] [Finite X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D}

theorem linearChildSolution (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (full : SolutionSubdirect P) (linear : LinearOccurrence P w)
    (prior : ∀ x, Strong (w x) (U x)) (cut : ∀ x, UnaryStep (w x) (U x) (V x))
    (rows : ∀ c, CriticalIn P w c V) (large : TrialSol P U) : TrialSol P V := by
  obtain ⟨c,i,L,rect,fork,off⟩ := linear
  exact arbitraryStrongLinearTrial c i L divisorIntersection hw sp poly rect fork off full prior cut (rows c) large

theorem simultaneousHits (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (full : SolutionSubdirect P) (linear : LinearOccurrence P w)
    (prior : ∀ x, Strong (w x) (U x)) (cut : ∀ x, UnaryStep (w x) (U x) (V x))
    (rows : ∀ c, CriticalIn P w c V) (large : TrialSol P U) :
    ∃ a ∈ P.Sol, ∀ x y, a x ∈ V x ∧ a y ∈ V y :=
  jointHitsOfFibreTest dividingFibreTest hw sp poly full linear prior cut rows large

def TrialOutcome (P : Instance X D) (w : Operation D (Fin s)) (V : Restriction D) : Prop :=
  RectangularAtoms P ∧ ((SolutionSubdirect P ∧ LinearOccurrence P w) ∨ Nonempty (TrialCover P w V))

/-- The solution-preserving part of Theorem 41 for a nested predecessor,
using the two structural alternatives for critical weakenings in V. -/
theorem nestedPreservation (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (prior : ∀ x, Strong (w x) (U x)) (cut : ∀ x, UnaryStep (w x) (U x) (V x))
    (one : OneConsistent P V) (large : TrialSol P U)
    (child : ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J →
      ¬ Nonempty (ProjectedFailure J) → OneConsistent J V → ¬ TrialSol J V →
      (∀ c, CriticalIn J w c V) → TrialOutcome J w V) : TrialSol P V := by
  classical
  by_contra blocked
  obtain ⟨_,_,family,props,kills,priv⟩ := simultaneousCrucialWeakening P w inh poly
    (fun _ : Unit => V) (fun _ => blocked)
  obtain ⟨j,no⟩ := kills ()
  obtain ⟨_,_,each,_⟩ := priv j
  let J := family j
  have weak : Paths.Weaker P id J := (props j).1
  have expanded : ExpandedAtoms P id J := fun c => Or.inr (weak c)
  have oc : OneConsistent J V := by
    intro c i a ha
    obtain ⟨d,into,take⟩ := weak c
    obtain ⟨row,legal,eq,bounds⟩ := one d ⟨i.val,into i⟩ a ha
    exact ⟨_,take row legal,eq,fun z => bounds ⟨z.val,into z⟩⟩
  obtain ⟨f,sol,bounds⟩ := large
  have feasible : TrialSol J U := ⟨f,fun c => by
    obtain ⟨d,_,map⟩ := weak c
    exact map _ (sol d),bounds⟩
  have result := child J weak (props j).2 (expanded.cycles inh cc) (expanded.irreducible inh cc irr) oc no each
  rcases result.2 with ⟨full,lin⟩ | cover
  · exact no (linearChildSolution hw sp (props j).2 full lin prior cut each feasible)
  · exact linkedAlternativeImpossible inh sd cc hw sp expanded (fun x => (cut x).le)
      (fun x => (cut x).closed) (fun x => (prior x).closed (hw x)) (fun x => (cut x).absorber)
      feasible cover.some.toRelativeLinkedExpansion

end
end Question13.Geometry.LinearDescent.Fibres

