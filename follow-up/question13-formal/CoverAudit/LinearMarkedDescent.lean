import CoverAudit.NestedLinearTrials
import CoverAudit.RootRepairDescent

/-! The smaller-domain alternatives give real solutions for the marked
weakening on absorbing and linear-divisor predecessors. The first
ternary-absorbing root therefore admits the same strict rectangularity
induction as the binary root, with the actual linear smaller alternative. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles TreeReduction.PairTrials
open scoped BigOperators
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}
variable [DecidableEq X]

/-- A port of a rectangular row with a proper linear fork. This is
structural data about one primitive relation, independent of the trial. -/
def LinearOccurrence (J : Instance X D) (w : Operation D (Fin s)) : Prop :=
  ∃ (c : J.C) (i : J.scope c) (L : DifferenceLayer (w i.val)),
    Rectangular (J.rel c) i ∧ (∀ a b, Fork (J.rel c) i a b ↔ L.lower.r a b) ∧
    ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b

theorem solutionOfLinearChild {J : Instance X D} (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves J w) (full : SolutionSubdirect J)
    (linear : LinearOccurrence J w) {U V : Restriction D} (path : Chain w (fun _ => Set.univ) U)
    (step : AbsorbingStep w U V) (critical : ∀ d, CriticalIn J w d V) (large : TrialSol J U) :
    TrialSol J V := by
  obtain ⟨d,i,L,rect,fork,off⟩ := linear
  exact linearTrialSol d i L hw sp poly rect fork off (full _) path step (critical d) large

omit [DecidableEq X] in
private theorem compose {M J : Instance X D} (base : Paths.Weaker P id M)
    (child : Paths.Weaker M id J) : Paths.Weaker P id J := by
  intro d
  obtain ⟨e,ie,take⟩ := child d
  obtain ⟨k,ik,first⟩ := base e
  exact ⟨k,fun i => ik ⟨i.val,ie i⟩,fun t ht => take _ (first t ht)⟩

omit [DecidableEq X] in
private theorem inheritSolution {M J : Instance X D} (weak : Paths.Weaker M id J)
    {a : Assign D} (h : a ∈ M.Sol) : a ∈ J.Sol := by
  intro d
  obtain ⟨c,_,take⟩ := weak d
  exact take _ (h c)

omit [DecidableEq X] in
private theorem inheritTrial {M J : Instance X D} (weak : Paths.Weaker M id J)
    {V : Restriction D} (one : OneConsistent M V) : OneConsistent J V := by
  intro d i a ha
  obtain ⟨c,inc,take⟩ := weak d
  obtain ⟨t,ht,eq,inside⟩ := one c ⟨i.val,inc i⟩ a ha
  exact ⟨_,take t ht,eq,fun j => inside ⟨j.val,inc j⟩⟩

variable [Finite X] [∀ x, Finite (D x)]

/-- The same assignment solves every constraint of the marked instance in
the final trial. In particular it simultaneously hits any designated pair.
The only child call is on a blocked, relatively critical weakening in V. -/
theorem markedSolutionByLinearCase (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    {U V : Restriction D} (big : ClosedBox w U)
    (step : AbsorbingStep w U V) (one : OneConsistent P V) {c : P.C} (old : CriticalIn P w c U)
    (linearCase : ∀ J : Instance X D, Preserves J w → SolutionSubdirect J → LinearOccurrence J w →
      (∀ d, CriticalIn J w d V) → TrialSol J U → TrialSol J V)
    (smaller : ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J →
      ¬ Nonempty (ProjectedFailure J) → OneConsistent J V → ¬ TrialSol J V →
      (∀ d, CriticalIn J w d V) →
      (SolutionSubdirect J ∧ LinearOccurrence J w) ∨ Nonempty (RelativeLinkedExpansion J w V)) :
    TrialSol (marked P w c) V := by
  classical
  by_contra blocked
  let M := marked P w c
  obtain ⟨_,_,family,properties,cover,privateTrial⟩ := simultaneousCrucialWeakening M w inh
    (markedPreserves poly c) (fun _ : Unit => V) (fun _ => blocked)
  obtain ⟨j,no⟩ := cover ()
  obtain ⟨_,_,critical,_⟩ := privateTrial j
  let J := family j
  have mp : Paths.Weaker P id M := markedWeaker c
  have weakM : Paths.Weaker M id J := (properties j).1
  have weak := compose mp weakM
  have expanded : ExpandedAtoms P id J := fun d => Or.inr (weak d)
  obtain ⟨f,within,others,_,every⟩ := old.witness
  have solM : f ∈ M.Sol := (markedSol c f).mpr ⟨others,every⟩
  have large : TrialSol J U := ⟨f,inheritSolution weakM solM,within⟩
  rcases smaller J weak (properties j).2 (expanded.cycles inh cc) (expanded.irreducible inh cc irr)
      (inheritTrial weak one) no critical with ⟨full,linear⟩ | ⟨coverJ⟩
  · exact no (linearCase J (properties j).2 full linear critical large)
  · obtain ⟨m,t,term⟩ := step.term
    exact linkedAlternativeImpossible inh sd cc hw sp expanded step.le step.closed big
      (fun x => ⟨m,t,term x⟩) large coverJ.some

theorem markedSolutionFromSmaller (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SubdirectAtoms P)
    (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    {U V : Restriction D} (path : Chain w (fun _ => Set.univ) U) (big : ClosedBox w U)
    (step : AbsorbingStep w U V) (one : OneConsistent P V) {c : P.C} (old : CriticalIn P w c U)
    (smaller : ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J →
      ¬ Nonempty (ProjectedFailure J) → OneConsistent J V → ¬ TrialSol J V →
      (∀ d, CriticalIn J w d V) →
      (SolutionSubdirect J ∧ LinearOccurrence J w) ∨ Nonempty (RelativeLinkedExpansion J w V)) :
    TrialSol (marked P w c) V :=
  markedSolutionByLinearCase inh hw sp poly sd cc irr big step one old
    (fun _ hp full linear crit large => solutionOfLinearChild hw sp hp full linear path step crit large) smaller

/-- Actual pair hits and rectangularity for a proper ternary-absorbing
root. Both the marks and the critical weakenings are ordinary CSPs. -/
theorem ternaryRootRectangleAndPairs [Fintype X]
    (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (cr : Crucial P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (irr : ¬ Nonempty (ProjectedFailure P)) (z : X) (B : Set (D z)) (nonempty : B.Nonempty)
    (proper : ∃ a, a ∉ B) (closed : ∀ v, (∀ j, v j ∈ B) → w z v ∈ B)
    (t : WTerm s (Fin 3)) (absorbing : UnaryAbsorbs (w z) t B Set.univ)
    (smaller : let V := Hull P (rootBox z B)
      (∑ x, Nat.card (V x)) < (∑ x, Nat.card (D x)) →
      ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J →
        ¬ Nonempty (ProjectedFailure J) → OneConsistent J V → ¬ TrialSol J V →
        (∀ d, CriticalIn J w d V) →
        RectangularAtoms J ∧ ((SolutionSubdirect J ∧ LinearOccurrence J w) ∨
          Nonempty (RelativeLinkedExpansion J w V))) :
    let V := Hull P (rootBox z B)
    RectangularAtoms P ∧ ∀ c, ∃ a ∈ (marked P w c).Sol, ∀ x y, a x ∈ V x ∧ a y ∈ V y := by
  classical
  let V := Hull P (rootBox z B)
  obtain ⟨_,one,_,term⟩ := ternaryHull sd cc poly inh B nonempty t absorbing
  have small : ClosedBox w V := by
    apply ClassGluing.hullMix poly (U := fun _ => rootBox z B)
    intro y v hv eq
    subst y
    exact closed v (fun j => hv j rfl)
  have step : AbsorbingStep w (fun _ => Set.univ) V := ⟨fun _ => Set.subset_univ _,small,⟨3,t,term⟩⟩
  have recur := smaller (rootHullStrict (P := P) z B proper)
  have markedV (c : P.C) : TrialSol (marked P w c) V :=
    markedSolutionFromSmaller inh hw sp poly sd cc irr Relation.ReflTransGen.refl
      (fun _ _ _ => trivial) step one (fullCriticalRow cr c)
      (fun J weak hp cyc ir oc no h => (recur J weak hp cyc ir oc no h).2)
  have dead : ¬ TrialSol P V := fun ⟨f,h,_⟩ => cr.2.1 ⟨f,h⟩
  have each (c : P.C) := (criticalInIffMarked (fullCriticalRow cr c) dead).mpr (markedV c)
  refine ⟨(recur P (fun c => ⟨c,fun i => i.2,fun _ h => h⟩) poly cc irr one dead each).1,?_⟩
  intro c
  obtain ⟨f,h,inside⟩ := markedV c
  exact ⟨f,h,fun x y => ⟨inside x,inside y⟩⟩

end
end Question13.Geometry.LinearDescent

