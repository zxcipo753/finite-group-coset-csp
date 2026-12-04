import CoverAudit.NestedCentralDomain

/-! At a terminal trial all current domains are free of proper nonempty
binary absorbing and central subuniverses. Only the original instance
has a cycle-consistency hypothesis. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
  {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D}

theorem freeTerminalDomains (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P) (prior : ∀ x, Strong (w x) (U x))
    (live : ∀ x, (U x).Nonempty) (one : OneConsistent P U) (terminal : ∀ V, ¬ Admissible P w U V) :
    ∀ x, Free (w x) (U x) := by
  intro x B hit cut
  by_contra diff
  have strict := cut.le.ssubset_of_ne diff
  rcases cut.kind with ⟨t,word⟩ | ⟨abs,sep⟩
  · obtain ⟨V,lt,nonempty,oc,each,_⟩ := binaryTrialCut poly (fun y => (prior y).closed (hw y)) live one
      ⟨x,B,strict,hit,cut.closed,t,word⟩
    exact terminal V ⟨lt,nonempty,oc,each⟩
  · obtain ⟨V,ad,_⟩ := nestedCentralTrialCut hw sp poly sd cc prior live one strict hit ⟨cut.le,cut.closed,abs,sep⟩
    exact terminal V ad

def FreeForkCases : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ poly : Preserves P w, (∀ c, (P.rel c).Nonempty) → ∀ sd : SubdirectAtoms P,
    ClosedPaths P → ¬ Nonempty (ProjectedFailure P) → (∀ x, Strong (w x) (U x)) →
    (∀ x, (U x).Nonempty) → OneConsistent P U → ¬ TrialSol P U → (∀ c, CriticalIn P w c U) →
    (∃ x, ¬ (U x).Subsingleton) → (∀ x, Free (w x) (U x)) →
    (¬ RectangularAtoms P ∨ ∃ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c))) ∧
      ¬ (SolutionSubdirect P ∧ LinkedSite P w poly sd rect)) → TrialOutcome P w U

theorem terminalForksOfFree (h : FreeForkCases) : TerminalForkCases := by
  intro X _ _ D _ s w P U inh hw sp poly rows sd cc irr prior live one blocked critical nontrivial _ term _ forks
  exact h w P U inh hw sp poly rows sd cc irr prior live one blocked critical nontrivial
    (freeTerminalDomains hw sp poly sd cc prior live one term) forks

theorem remainingCoverOfFreeForks (h : FreeForkCases) : RemainingCover41 :=
  remainingCoverOfTerminalForks (terminalForksOfFree h)

theorem question13OfFreeForks (h : FreeForkCases) : Question13General :=
  question13OfTerminalForks (terminalForksOfFree h)

end
end Question13.Geometry.LinearDescent.Fibres

