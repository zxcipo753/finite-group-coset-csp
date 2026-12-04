import CoverAudit.CriticalMarkedSupport

/-! The remaining structural construction concerns rectangular trials
whose individual fork components are solution-subdirect. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U V : Restriction D}

def RemainingRectangularCovers : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, (∀ x, Free (w x) (U x)) → (∃ x, ¬ (U x).Subsingleton) →
    ∀ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
      ¬ (SolutionSubdirect P ∧ LinearOccurrence P w) → Nonempty (TrialCover P w U)

/-- For each admissible unary reduction the smaller-trial hypothesis is
needed only at that reduction, including its critical weakenings. -/
theorem CoverTrial.atAdmissible (T : CoverTrial P w U) (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (ad : Admissible P w U V)
    (below : ∀ J : Instance X D, Paths.Weaker P id J → CoverTrial J w V → TrialOutcome J w V) : TrialOutcome P w U := by
  classical
  obtain ⟨_,live,one,cuts⟩ := ad
  have strong (x) : Strong (w x) (V x) := by
    by_cases eq : V x = U x
    · rw [eq]; exact T.strong x
    · exact (T.strong x).tail (.unary ((cuts x).le.ssubset_of_ne eq) (live x) (cuts x))
  have dead : ¬ TrialSol P V := fun ⟨a,sol,bounds⟩ => T.blocked ⟨a,sol,fun x => (cuts x).le (bounds x)⟩
  have smallerRows (c : P.C) : CriticalIn P w c V := by
    apply (criticalInIffMarked (T.rows c) dead).mpr
    obtain ⟨a,h,pairs⟩ := strongMarkedPairs divisorIntersection inh hw sp T.poly T.subdirect T.cycles T.irreducible
      T.strong cuts one (T.rows c) (fun J weak hp _ _ valid no each => by
        rcases (below J weak (T.weaken inh weak hp strong live valid no each)).2 with lin | cover
        · exact Or.inl lin
        · exact Or.inr ⟨cover.some.toRelativeLinkedExpansion⟩)
    exact ⟨a,h,fun x => (pairs x x).1⟩
  obtain ⟨rect,alt⟩ := below P (fun c => ⟨c,fun j => j.2,fun _ h => h⟩)
    { T with strong,live,one,blocked := dead,rows := smallerRows }
  exact ⟨rect,alt.imp_right (fun h => h.some.enlarge inh T.subdirect T.cycles hw sp
    (fun x => (T.strong x).closed (hw x)) cuts)⟩

theorem outcomeOfRectangularCovers (h : RemainingRectangularCovers) (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) : TrialOutcome P w U := by
  classical
  have go (n : ℕ) : ∀ (I : Instance X D) (W : Restriction D), domainSize W = n →
      CoverTrial I w W → TrialOutcome I w W := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro I W size trial
      have small (J : Instance X D) (V : Restriction D) (lt : domainSize V < domainSize W) :
          CoverTrial J w V → TrialOutcome J w V := prev _ (size ▸ lt) J V rfl
      by_cases reducible : ∃ V, Admissible I w W V
      · obtain ⟨V,ad⟩ := reducible
        exact trial.atAdmissible inh hw sp ad (fun J _ => small J V ad.1)
      have free := freeTerminalDomains hw sp trial.poly trial.subdirect trial.cycles trial.strong trial.live trial.one
        (fun V ad => reducible ⟨V,ad⟩)
      have nontriv := nonsingletonTrial trial.atoms trial.live trial.one trial.blocked
      have rect := rectangularOfSmallerTrials inh hw sp trial free nontriv (fun J V lt t => (small J V lt t).1)
      by_cases yes : SolutionSubdirect I ∧ LinearOccurrence I w
      · exact ⟨rect,Or.inl yes⟩
      rcases terminalGeometry inh hw sp trial.poly trial.atoms trial.subdirect trial.cycles trial.irreducible
        trial.blocked trial.rows with done | bad | ⟨_,pieces,_⟩
      · exact done
      · exact (bad rect).elim
      · exact ⟨rect,Or.inr (h w I W inh hw sp trial free nontriv rect pieces yes)⟩
  exact go _ P U rfl T

theorem remainingCoverOfRectangularCovers (h : RemainingRectangularCovers) : RemainingCover41 := by
  apply remainingCoverOfTerminal
  intro X _ _ D _ s w P U inh hw sp poly atoms sd cc irr prior live one dead rows _ _
  exact outcomeOfRectangularCovers h inh hw sp ⟨poly,atoms,sd,cc,irr,prior,live,one,dead,rows⟩

theorem question13OfRectangularCovers (h : RemainingRectangularCovers) : Question13General :=
  question13General_of_remainingCover41 (remainingCoverOfRectangularCovers h)

end
end Question13.Geometry.LinearDescent.Fibres
