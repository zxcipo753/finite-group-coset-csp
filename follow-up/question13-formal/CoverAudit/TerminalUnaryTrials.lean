import CoverAudit.NestedBinaryDomain
import CoverAudit.NestedTrialPreservation
import CoverAudit.ComponentBoundary

/-! Well-founded elimination of nonterminal unary trials in the
simultaneous induction of Theorem 41. The terminal structural alternative
is explicit and is required only when no smaller admissible cut exists. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D}

/-- Each cut is a genuine BA or central cut on the current domains. -/
def Admissible (P : Instance X D) (w : Operation D (Fin s)) (U V : Restriction D) : Prop :=
  domainSize V < domainSize U ∧ (∀ x, (V x).Nonempty) ∧ OneConsistent P V ∧
    ∀ x, UnaryStep (w x) (U x) (V x)

def TerminalTrialCases : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P → ¬ Nonempty (ProjectedFailure P) →
    (∀ x, Strong (w x) (U x)) → (∀ x, (U x).Nonempty) → OneConsistent P U →
    ¬ TrialSol P U → (∀ c, CriticalIn P w c U) →
    ¬ Nonempty (BinaryRoot w U) → (∀ V, ¬ Admissible P w U V) → TrialOutcome P w U

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
private theorem nextStrong (prior : ∀ x, Strong (w x) (U x)) (ne : ∀ x, (V x).Nonempty)
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) : ∀ x, Strong (w x) (V x) := by
  intro x
  by_cases eq : V x = U x
  · exact eq.symm ▸ prior x
  · exact (prior x).tail (.unary ((each x).le.ssubset_of_ne eq) (ne x) (each x))

theorem outcomeOfTerminal (terminal : TerminalTrialCases)
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (rowsLive : ∀ c, (P.rel c).Nonempty) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (strong : ∀ x, Strong (w x) (U x)) (live : ∀ x, (U x).Nonempty) (oc : OneConsistent P U)
    (dead : ¬ TrialSol P U) (each : ∀ c, CriticalIn P w c U) : TrialOutcome P w U := by
  classical
  have go (n : ℕ) : ∀ (I : Instance X D) (W : Restriction D), domainSize W = n →
      Preserves I w → (∀ c, (I.rel c).Nonempty) → SubdirectAtoms I → ClosedPaths I → ¬ Nonempty (ProjectedFailure I) →
      (∀ x, Strong (w x) (W x)) → (∀ x, (W x).Nonempty) → OneConsistent I W →
      ¬ TrialSol I W → (∀ c, CriticalIn I w c W) → TrialOutcome I w W := by
    induction n using Nat.strong_induction_on with
    | h n previous =>
      intro I W size compat atoms sdI ccI irrI prior ne one blocked critical
      by_cases step : ∃ V, Admissible I w W V
      · obtain ⟨V,lt,liveV,oneV,cuts⟩ := step
        have next := nextStrong prior liveV cuts
        have child (J : Instance X D) (weak : Paths.Weaker I id J) (hp : Preserves J w)
            (hc : ClosedPaths J) (hi : ¬ Nonempty (ProjectedFailure J)) (ocJ : OneConsistent J V)
            (noJ : ¬ TrialSol J V) (rows : ∀ d, CriticalIn J w d V) : TrialOutcome J w V := by
          have exp : ExpandedAtoms I id J := fun c => Or.inr (weak c)
          have atomsJ (d : J.C) : (J.rel d).Nonempty := by
            obtain ⟨c,_,take⟩ := weak d
            obtain ⟨a,ha⟩ := atoms c
            exact ⟨_,take a ha⟩
          exact previous _ (size ▸ lt) J V rfl hp atomsJ (exp.subdirect inh sdI) hc hi next liveV ocJ noJ rows
        have no : ¬ TrialSol I V := fun ⟨a,sol,within⟩ => blocked ⟨a,sol,fun x => (cuts x).le (within x)⟩
        have every (c : I.C) : CriticalIn I w c V := by
          apply (criticalInIffMarked (critical c) no).mpr
          obtain ⟨a,sol,pairs⟩ := strongMarkedPairs divisorIntersection inh hw sp compat sdI ccI irrI
            prior cuts oneV (critical c) (fun J weak hp hc hi ocJ noJ all => by
              rcases (child J weak hp hc hi ocJ noJ all).2 with lin | cover
              · exact Or.inl lin
              · exact Or.inr ⟨cover.some.toRelativeLinkedExpansion⟩)
          exact ⟨a,sol,fun x => (pairs x x).1⟩
        obtain ⟨rect,alt⟩ := previous _ (size ▸ lt) I V rfl compat atoms sdI ccI irrI next liveV oneV no every
        refine ⟨rect,?_⟩
        rcases alt with lin | cover
        · exact Or.inl lin
        · exact Or.inr (cover.some.enlarge inh sdI ccI hw sp (fun x => (prior x).closed (hw x)) cuts)
      · have noBinary : ¬ Nonempty (BinaryRoot w W) := by
          rintro ⟨root⟩
          obtain ⟨V,lt,nonempty,consistent,each,_⟩ := binaryTrialCut compat
            (fun x => (prior x).closed (hw x)) ne one root
          exact step ⟨V,lt,nonempty,consistent,each⟩
        exact terminal w I W inh hw sp compat atoms sdI ccI irrI prior ne one blocked critical
          noBinary (fun V a => step ⟨V,a⟩)
  exact go _ P U rfl poly rowsLive sd cc irr strong live oc dead each

theorem remainingCoverOfTerminal (terminal : TerminalTrialCases) : RemainingCover41 := by
  intro X _ _ D _ s P w inh hw sp poly cr rows sd cc irr _
  classical
  let _ := Fintype.ofFinite X
  let U : Restriction D := fun _ => Set.univ
  have oc : OneConsistent P U := by
    intro c i b _
    obtain ⟨t,ht,eq⟩ := sd c i b
    exact ⟨t,ht,eq,fun _ => trivial⟩
  have no : ¬ TrialSol P U := fun ⟨a,sol,_⟩ => cr.2.1 ⟨a,sol⟩
  have out := outcomeOfTerminal terminal inh hw sp poly rows sd cc irr (fun _ => .refl)
    (U := U) (fun x => ⟨Classical.choice (inh x),trivial⟩) oc no (fun c => fullCriticalRow cr c)
  rcases out.2 with ⟨full,_⟩ | cover
  · obtain ⟨x⟩ := ForkComponents.nonemptySortOfUnsat rows cr.2.1
    obtain ⟨a,sol,_⟩ := full x (Classical.choice (inh x))
    exact (cr.2.1 ⟨a,sol⟩).elim
  · exact cover.some.atFull

theorem question13OfTerminal (terminal : TerminalTrialCases) : Question13General :=
  question13General_of_remainingCover41 (remainingCoverOfTerminal terminal)

end
end Question13.Geometry.LinearDescent.Fibres

