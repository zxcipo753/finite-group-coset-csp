import CoverAudit.DividingTrialObstructions

/-! The two terminal alternatives that survive simultaneous induction on
the actual trial size. A nonrectangular row now requires a concrete loss
of unary support in its strictly smaller, marked dividing box. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U V : Restriction D}

def RemainingDivisorTrials : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, (∃ x, ¬ (U x).Subsingleton) → (∀ x, Free (w x) (U x)) →
    (∀ x, ¬ (U x).Subsingleton → ∃ (δ : Congruence (w x)) (a : D x), Divides (w x) (U x) δ ∧
      a ∈ U x ∧ cutClass (U x) δ a ⊂ U x ∧ StrongCut (w x) (U x) (cutClass (U x) δ a)) →
    (NonrectangularLoss P w U ∨ ∃ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) ∧
      ¬ (SolutionSubdirect P ∧ LinkedSite P w T.poly T.subdirect rect)) → TrialOutcome P w U

private theorem outcomeAtCut (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (ad : Admissible P w U V)
    (small : ∀ J : Instance X D, CoverTrial J w V → TrialOutcome J w V) : TrialOutcome P w U := by
  classical
  obtain ⟨_,live,oc,cuts⟩ := ad
  have next (x) : Strong (w x) (V x) := by
    by_cases eq : V x = U x
    · exact eq.symm ▸ T.strong x
    · exact (T.strong x).tail (.unary ((cuts x).le.ssubset_of_ne eq) (live x) (cuts x))
  have no : ¬ TrialSol P V := fun ⟨a,sol,bounds⟩ => T.blocked ⟨a,sol,fun x => (cuts x).le (bounds x)⟩
  have each (c : P.C) : CriticalIn P w c V := by
    apply (criticalInIffMarked (T.rows c) no).mpr
    obtain ⟨a,sol,pairs⟩ := strongMarkedPairs divisorIntersection inh hw sp T.poly T.subdirect T.cycles T.irreducible
      T.strong cuts oc (T.rows c) (fun J weak hp _ _ ocJ dead rows => by
        rcases (small J (T.weaken inh weak hp next live ocJ dead rows)).2 with lin | cover
        · exact Or.inl lin
        · exact Or.inr ⟨cover.some.toRelativeLinkedExpansion⟩)
    exact ⟨a,sol,fun x => (pairs x x).1⟩
  obtain ⟨rect,alt⟩ := small P { T with strong := next,live := live,one := oc,blocked := no,rows := each }
  refine ⟨rect,?_⟩
  rcases alt with lin | cover
  · exact Or.inl lin
  · exact Or.inr (cover.some.enlarge inh T.subdirect T.cycles hw sp (fun x => (T.strong x).closed (hw x)) cuts)

theorem outcomeOfDivisorTrials (h : RemainingDivisorTrials) (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) : TrialOutcome P w U := by
  classical
  have go (n : ℕ) : ∀ (I : Instance X D) (W : Restriction D), domainSize W = n →
      CoverTrial I w W → TrialOutcome I w W := by
    induction n using Nat.strong_induction_on with
    | h n prev =>
      intro I W eq trial
      have small (J : Instance X D) (V : Restriction D) (lt : domainSize V < domainSize W) :
          CoverTrial J w V → TrialOutcome J w V := prev _ (eq ▸ lt) J V rfl
      by_cases can : ∃ V, Admissible I w W V
      · obtain ⟨V,ad⟩ := can
        exact outcomeAtCut inh hw sp trial ad (fun J => small J V ad.1)
      have free := freeTerminalDomains hw sp trial.poly trial.subdirect trial.cycles trial.strong trial.live trial.one
        (fun V step => can ⟨V,step⟩)
      have nontrivial := nonsingletonTrial trial.atoms trial.live trial.one trial.blocked
      rcases terminalGeometry inh hw sp trial.poly trial.atoms trial.subdirect trial.cycles trial.irreducible
        trial.blocked trial.rows with done | forks
      · exact done
      apply h w I W inh hw sp trial nontrivial free (fun x n => strictDividingClass (hw x) (sp x) (trial.strong x) (free x) n)
      rcases forks with bad | rect
      · exact Or.inl (nonrectangularLossOfSmaller inh hw sp trial free nontrivial bad small)
      · exact Or.inr rect
  exact go _ P U rfl T

theorem remainingCoverOfDivisorTrials (h : RemainingDivisorTrials) : RemainingCover41 := by
  apply remainingCoverOfTerminal
  intro X _ _ D _ s w P U inh hw sp poly atoms sd cc irr prior live one dead rows _ _
  exact outcomeOfDivisorTrials h inh hw sp ⟨poly,atoms,sd,cc,irr,prior,live,one,dead,rows⟩

theorem question13OfDivisorTrials (h : RemainingDivisorTrials) : Question13General :=
  question13General_of_remainingCover41 (remainingCoverOfDivisorTrials h)

end
end Question13.Geometry.LinearDescent.Fibres

