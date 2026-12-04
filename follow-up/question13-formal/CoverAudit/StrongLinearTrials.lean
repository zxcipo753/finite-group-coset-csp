import CoverAudit.StrongTraceAlgebra
import CoverAudit.DividingFibreTest
import CoverAudit.LinearMarkedDescent

/-! Serialize arbitrary coordinatewise strong chains. The general linear
child uses only the quotient intersection assertion of Lemma 78(d).
The absorbing/linear-divisor chain has its separate unconditional proof. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace CriticalRectangles TreeReduction
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

inductive CoordinateCut (w : Operation D (Fin s)) : Restriction D → Restriction D → Prop where
  | one (W : Restriction D) (y : X) (B : Set (D y)) (cut : StrongCut (w y) (W y) B) :
      CoordinateCut w W (Function.update W y B)

theorem serializeStrong [Finite X] {U : Restriction D} (each : ∀ x, Strong (w x) (U x)) :
    Relation.ReflTransGen (CoordinateCut w) (fun _ => Set.univ) U := by
  classical
  let _ := Fintype.ofFinite X
  have one (W : Restriction D) (y : X) {B : Set (D y)}
      (path : Relation.ReflTransGen (StrongCut (w y)) (W y) B) :
      Relation.ReflTransGen (CoordinateCut w) W (Function.update W y B) := by
    induction path with
    | refl => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (CoordinateCut w) W W)
    | @tail S T pre last ih =>
      have next := CoordinateCut.one (Function.update W y S) y T (by simpa using last)
      simpa only [Function.update_idem] using ih.tail next
  let mask (T : Finset X) (x : X) : Set (D x) := if x ∈ T then U x else Set.univ
  have sweep (T : Finset X) : Relation.ReflTransGen (CoordinateCut w) (fun _ => Set.univ) (mask T) := by
    induction T using Finset.induction_on with
    | empty => simpa [mask] using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (CoordinateCut w) (fun _ => Set.univ) (fun _ => Set.univ))
    | @insert y T hy prev =>
      have p := one (mask T) y (by simpa [mask,hy] using each y)
      have eq : Function.update (mask T) y (U y) = mask (insert y T) := by
        funext x; by_cases h : x = y
        · subst x; simp [mask]
        · simp [mask,h]
      exact eq ▸ prev.trans p
  simpa [mask] using sweep Finset.univ

private theorem updateAsRestrict (W : Restriction D) (y : X) (B : Set (D y)) :
    Function.update W y (W y ∩ B) = restrictAt W y B := by
  funext x; ext a; by_cases eq : x = y
  · subst x; simp [restrictAt]
  · simp [restrictAt,eq]

private theorem oneAbsorber {W : Restriction D} (closed : ClosedBox w W) (y : X) {B : Set (D y)}
    (cut : UnaryStep (w y) (W y) B) : AbsorbingStep w W (Function.update W y B) := by
  obtain ⟨m,t,term⟩ := cut.absorber
  refine ⟨?_,?_,⟨m,t,?_⟩⟩
  · intro x; by_cases e : x = y
    · subst x; simpa using cut.le
    · simp [Function.update_of_ne e]
  · intro x; by_cases e : x = y
    · subst x; simpa using cut.closed
    · simpa [Function.update_of_ne e] using closed x
  · intro x; by_cases e : x = y
    · subst x; simpa using term
    · simpa [Function.update_of_ne e] using
        (show UnaryAbsorbs (w x) t (W x) (W x) from fun a h _ _ => evalClosed t (closed x) h)

variable (c : P.C) (i : P.scope c) (L : DifferenceLayer (w i.val))

private theorem mapSpectrum {K : Type} {W U : Restriction D} (y : X) (label : D y → K) :
    label '' spectrum c i L W U y id = spectrum c i L W U y label := by
  ext a; constructor
  · rintro ⟨_,⟨p,h,rfl⟩,rfl⟩; exact ⟨p,h,rfl⟩
  · rintro ⟨p,h,rfl⟩; exact ⟨_,⟨p,h,rfl⟩,rfl⟩

theorem arbitraryStrongLinearTrial [Finite X] [∀ x, Finite (D x)]
    (divisorIntersection : DivisorIntersection)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    (rect : Rectangular (P.rel c) i) (fork : ∀ a b, Fork (P.rel c) i a b ↔ L.lower.r a b)
    (proper : ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b) (full : SolutionSubdirect P)
    {U V : Restriction D} (start : ∀ x, Strong (w x) (U x))
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) (crit : CriticalIn P w c V) (large : TrialSol P U) :
    TrialSol P V := by
  classical
  have big : ClosedBox w U := fun x => (start x).closed (hw x)
  have smallStep : AbsorbingStep w U V := .ofSorts (fun x => (each x).le) big
    (fun x => (each x).closed) (fun x => (each x).absorber)
  obtain ⟨f,b,hV,loose,block⟩ := criticalSplit c i L poly (full _) fork proper crit
  have sweep {W : Restriction D} (path : Relation.ReflTransGen (CoordinateCut w) (fun _ => Set.univ) W) :
      (∀ x, Strong (w x) (W x)) ∧ (U ≤ W → Coupled c i L W V) := by
    induction path with
    | refl =>
      refine ⟨fun _ => .refl, fun _ => ?_⟩
      obtain ⟨g,sol,hit⟩ := full i.val b
      exact ⟨⟨g,f,b⟩,⟨sol,loose,block,hit ▸ L.lower.refl _⟩,fun _ => trivial,hV⟩
    | @tail W N _ next ih =>
      cases next with
      | one y B cut =>
        have before : ClosedBox w W := fun x => (ih.1 x).closed (hw x)
        refine ⟨?_,fun below => ?_⟩
        · intro x; by_cases e : x = y
          · subst x; simpa using (ih.1 y).tail cut
          · simpa [Function.update_of_ne e] using ih.1 x
        have weaker : Function.update W y B ≤ W := by
          intro x; by_cases e : x = y
          · subst x; simpa using cut.le
          · simp [Function.update_of_ne e]
        have prior := le_trans below weaker
        have pair := ih.2 prior
        let H := spectrum c i L W U y id
        have ne : H.Nonempty := by
          obtain ⟨p,h,hW,hV'⟩ := pair
          exact ⟨_,p,⟨⟨h,hW⟩,fun x => (each x).le (hV' x)⟩,rfl⟩
        have projected : StrongImageTests := strongImageTests_of_intersections (strongIntersections_of_divisor divisorIntersection)
        have tested := spectrumTests c i L projected hw sp poly full ih.1 start y ne
        cases cut with
        | unary _ _ unary =>
          obtain ⟨p,good,hW,v⟩ := pair
          obtain ⟨g,sol,bounded,aligned⟩ := fixedRepair c i L (hw _) (sp _) poly rect
            (fun a b => (fork a b).mpr) (oneAbsorber before y unary) good.1 hW good.2.2.2
            good.2.1 (fun x => below x ((each x).le (v x))) good.2.2.1
          exact ⟨⟨g,p.loose,p.replacement⟩,⟨sol,good.2.1,good.2.2.1,aligned⟩,bounded,v⟩
        | intermediate properB _ C cne core cb =>
          have hit := tested.intermediate C core cne
          have eq := updateAsRestrict W y B
          rw [Set.inter_eq_self_of_subset_right properB.le] at eq
          exact eq.symm ▸ moveIntermediate c i L hw poly before big each pair y C B core cb hit
        | dividing _ _ δ divisor b eq =>
          have shape := tested.divisor δ divisor
          change (classMap δ '' spectrum c i L W U y id).Subsingleton ∨
            classMap δ '' spectrum c i L W U y id = classMap δ '' W y at shape
          rw [mapSpectrum c i L y (classMap δ)] at shape
          have sets : Function.update W y B = restrictAt W y {a | classMap δ a = classMap δ b} := by
            rw [eq]; exact updateAsRestrict _ _ _
          exact sets.symm ▸ moveFreeFibre c i L hw poly before big each large pair y (classMap δ)
            (classMap_op δ) divisor.free (classMap δ b) (sets ▸ below) shape
  obtain ⟨p,good,hU,hV'⟩ := (sweep (serializeStrong start)).2 le_rfl
  obtain ⟨g,sol,bounded,_⟩ := fixedRepair c i L (hw _) (sp _) poly rect (fun a b => (fork a b).mpr)
    smallStep good.1 hU good.2.2.2 good.2.1 hV' good.2.2.1
  exact ⟨g,sol,bounded⟩

/-- A single genuine assignment of the linear child realizes every pair
of final unary restrictions. Only the two-incomparable-divisor test is
supplied as an algebraic law. -/
theorem jointHitsOfFibreTest [Finite X] [∀ x, Finite (D x)] (test : DividingFibreTest)
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    (full : SolutionSubdirect P) (linear : LinearOccurrence P w) {U V : Restriction D}
    (start : ∀ x, Strong (w x) (U x)) (each : ∀ x, UnaryStep (w x) (U x) (V x))
    (crit : ∀ c, CriticalIn P w c V) (large : TrialSol P U) :
    ∃ g ∈ P.Sol, ∀ x y, g x ∈ V x ∧ g y ∈ V y := by
  obtain ⟨d,j,K,rect,fork,proper⟩ := linear
  obtain ⟨g,sol,inside⟩ := arbitraryStrongLinearTrial d j K (divisorIntersection_of_fibreTest test)
    hw sp poly rect fork proper full start each (crit d) large
  exact ⟨g,sol,fun x y => ⟨inside x,inside y⟩⟩

/-- Joint hits in the actual marked weakening, with the strictly smaller trial
supplying its own critical alternatives. A single solution works for every pair. -/
theorem strongMarkedPairs [Finite X] [∀ x, Finite (D x)]
    (divisorIntersection : DivisorIntersection) (inh : ∀ x, Nonempty (D x))
    (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w)
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P))
    {U V : Restriction D} (start : ∀ x, Strong (w x) (U x))
    (each : ∀ x, UnaryStep (w x) (U x) (V x)) (one : OneConsistent P V)
    {row : P.C} (old : CriticalIn P w row U)
    (smaller : ∀ J : Instance X D, Paths.Weaker P id J → Preserves J w → ClosedPaths J →
      ¬ Nonempty (ProjectedFailure J) → OneConsistent J V → ¬ TrialSol J V →
      (∀ d, CriticalIn J w d V) →
      (SolutionSubdirect J ∧ LinearOccurrence J w) ∨ Nonempty (RelativeLinkedExpansion J w V)) :
    ∃ g ∈ (marked P w row).Sol, ∀ x y, g x ∈ V x ∧ g y ∈ V y := by
  have cl : ClosedBox w U := fun x => (start x).closed (hw x)
  have step := AbsorbingStep.ofSorts (fun x => (each x).le) cl (fun x => (each x).closed)
    (fun x => (each x).absorber)
  have lin (J : Instance X D) (hp : Preserves J w) (full : SolutionSubdirect J)
      (linear : LinearOccurrence J w) (critical : ∀ d, CriticalIn J w d V) (large : TrialSol J U) :
      TrialSol J V := by
    obtain ⟨d,j,K,rect,fork,off⟩ := linear
    exact arbitraryStrongLinearTrial d j K divisorIntersection hw sp hp rect fork off full start each
      (critical d) large
  obtain ⟨g,sol,within⟩ := markedSolutionByLinearCase inh hw sp poly sd cc irr cl step one old lin smaller
  exact ⟨g,sol,fun x y => ⟨within x,within y⟩⟩

end
end Question13.Geometry.LinearDescent

