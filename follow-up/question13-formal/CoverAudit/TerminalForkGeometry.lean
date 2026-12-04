import CoverAudit.TerminalUnaryTrials

/-! Discharge terminal alternatives when a canonical component misses a
value, or when a subdirect instance has a linked incidence in such a
component. All components are computed on the original unrestricted rows. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {A X : Type} {D : X → Type} {s : ℕ} {v : (Fin s → A) → A}
  {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}

/-- Two left edges have the same comparison when they have a common
right edge in the trace. Its diagonal domain is the entire upper block. -/
def traceLayer {δ : Congruence v} (T : ProperTrace v δ) (hw : WNU v) (sp : Special.IsSpecial v) :
    DifferenceLayer v where
  lower := δ
  upper := T.specialAnchor hw sp T.saturated
  le := fun a _ ab => T.saturated ⟨a,a,T.trace a a⟩ (δ.refl a) ab
  diff a b c d := ∃ k l, T.rel a b k l ∧ T.rel c d k l
  stable a b c d h := by
    choose k l left right using h
    exact ⟨v k,v l,T.closed a b k l left,T.closed c d k l right⟩
  diagonals a b _ := ⟨a,a,T.trace a a,T.trace b a⟩
  identical _ _ h := by obtain ⟨k,l,edge⟩ := h; exact ⟨k,l,edge,edge⟩
  detects := fun ⟨_,_,first,second⟩ => (T.reflects first).trans (T.reflects second).symm

variable [Finite X] [DecidableEq X] [∀ x, Finite (D x)]

def LinkedSite (P : Instance X D) (w : Operation D (Fin s)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (rect : RectangularAtoms P) : Prop :=
  ∃ c, let S := piece (relativeFork P w poly sd rect) c
    ∃ j : Node (subsystem P S), ∀ a b : D j.1, ∃ q : Paths.Pattern (subsystem P S) j.1 j.1,
      Paths.Realizes q a b

omit [Finite X] in
theorem linkedSiteLinear (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P)
    (rect : RectangularAtoms P) (each : ∀ c, CriticalIn P w c U)
    (linked : LinkedSite P w poly sd rect) : LinearOccurrence P w := by
  obtain ⟨c,j,paths⟩ := linked
  let S := piece (relativeFork P w poly sd rect) c
  let H := geometry poly sd rect (fun d => ⟨U,each d⟩) c
  have exp : ExpandedAtoms P id (subsystem P S) := fun d => Or.inr ⟨d.1,fun i => i.2,fun _ h => h⟩
  have hp : Preserves (subsystem P S) w := fun d => poly d.1
  have direct : SubdirectAtoms (subsystem P S) := fun d => sd d.1
  have cycles : ClosedPaths (subsystem P S) := exp.cycles inh cc
  have needs (d : (subsystem P S).C) : EssentialTuple ((subsystem P S).rel d) :=
    essentialOfOutside (J := P) (c := d.1) (outsideOfCriticalIn (each d.1)) poly (each d.1).essential
  obtain ⟨T⟩ := H.properTrace hp direct needs cycles j paths
  exact ⟨j.2.1.1,⟨j.1,j.2.2⟩,traceLayer T (hw _) (sp _),rect _ _,
    fun a b => (H.fork j.2.1 ⟨j.1,j.2.2⟩ a b).symm,T.proper⟩

omit [Finite X] [∀ x, Finite (D x)] in
private theorem hasPort (atoms : ∀ c, (P.rel c).Nonempty) {S : Set P.C} (z : X) (a : D z)
    (miss : ∀ f ∈ (subsystem P S).Sol, f z ≠ a) (inh : ∀ x, Nonempty (D x)) :
    Nonempty (Node (subsystem P S)) := by
  classical
  by_contra none
  let f : Assign D := Function.update (fun x => Classical.choice (inh x)) z a
  apply miss f _ (Function.update_self ..)
  intro c
  obtain ⟨t,legal⟩ := atoms c.1
  have eq : proj (P.scope c.1) f = t := funext fun i => (none ⟨node (subsystem P S) c i⟩).elim
  exact (congrArg (· ∈ P.rel c.1) eq).mpr legal

omit [∀ x, Finite (D x)] in
theorem missingComponentTrial (inh : ∀ x, Nonempty (D x)) (poly : Preserves P w)
    (atoms : ∀ c, (P.rel c).Nonempty) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (each : ∀ c, CriticalIn P w c U) (dead : ¬ TrialSol P U) (S : Set P.C)
    (H : ConnectedForks (subsystem P S) w) (z : X) (a : D z)
    (miss : ∀ f ∈ (subsystem P S).Sol, f z ≠ a) : Nonempty (TrialCover P w U) := by
  obtain ⟨j⟩ := hasPort atoms z a miss inh
  have linked := ActiveRows.linked S H inh cc irr z a miss
  exact ⟨{
    Y := X
    parent := id
    J := P
    expanded := fun c => Or.inr ⟨c,fun i => i.2,fun _ h => h⟩
    poly := poly
    dead := dead
    rows := S
    component := H
    c := j.2.1
    i := ⟨j.1,j.2.2⟩
    linked := linked j
    critical := fun d => each d.1
    everyRow := each
    linkedAt := linked
    missingSort := z
    value := a
    missing := miss }⟩

omit [Finite X] [DecidableEq X] [∀ x, Finite (D x)] in
theorem nonsingletonTrial (atoms : ∀ c, (P.rel c).Nonempty) (live : ∀ x, (U x).Nonempty)
    (oc : OneConsistent P U) (blocked : ¬ TrialSol P U) : ∃ x, ¬ (U x).Subsingleton := by
  classical
  by_contra! all
  choose a ha using live
  apply blocked
  refine ⟨a,?_,ha⟩
  intro c
  by_cases h : Nonempty (P.scope c)
  · obtain ⟨i⟩ := h
    obtain ⟨t,legal,_,within⟩ := oc c i _ (ha i.val)
    have eq : proj (P.scope c) a = t := funext fun j => all j.val (ha j.val) (within j)
    exact (congrArg (· ∈ P.rel c) eq).mpr legal
  · obtain ⟨t,legal⟩ := atoms c
    exact (congrArg (· ∈ P.rel c) (show proj (P.scope c) a = t from funext fun j => (h ⟨j⟩).elim)).mpr legal

/-- An unresolved rectangular terminal trial has subdirect solutions on
each canonical component. If the whole instance is also subdirect, none
of these components can have a linked incidence. -/
theorem terminalGeometry (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (atoms : ∀ c, (P.rel c).Nonempty)
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    (dead : ¬ TrialSol P U) (each : ∀ c, CriticalIn P w c U) :
    TrialOutcome P w U ∨ (¬ RectangularAtoms P ∨ ∃ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c))) ∧
      ¬ (SolutionSubdirect P ∧ LinkedSite P w poly sd rect)) := by
  classical
  by_cases rect : RectangularAtoms P
  · by_cases all : ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c))
    · by_cases yes : SolutionSubdirect P ∧ LinkedSite P w poly sd rect
      · exact Or.inl ⟨rect,Or.inl ⟨yes.1,linkedSiteLinear inh hw sp poly sd cc rect each yes.2⟩⟩
      · exact Or.inr (Or.inr ⟨rect,all,yes⟩)
    · obtain ⟨c,bad⟩ := Classical.not_forall.mp all
      obtain ⟨z,a,miss⟩ : ∃ z a, ∀ f ∈ (subsystem P (piece (relativeFork P w poly sd rect) c)).Sol, f z ≠ a := by
        simpa only [SolutionSubdirect,not_forall,not_exists,not_and] using bad
      exact Or.inl ⟨rect,Or.inr (missingComponentTrial inh poly atoms cc irr each dead _
        (geometry poly sd rect (fun d => ⟨_,each d⟩) c) z a miss)⟩
  · exact Or.inr (Or.inl rect)

end
end Question13.Geometry.LinearDescent.Fibres

