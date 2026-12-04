import CoverAudit.FullTracePrimeLabels
import CoverAudit.PrimeFibreHulls

/-! A prime-valued critical occurrence is preserved under a noncentral
root-class hull. This tests the labelled row in the weak instance where
it actually occurs, including rows absent from the original instance. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
  {F P : Instance X D} {w : Operation D (Fin s)} {U V : Restriction D} {z : X} {δ : Congruence (w z)}

omit [Fintype X] [∀ x, Finite (D x)] in
theorem linearOfPrimePort (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (port : PrimeLabelledPort F w) : LinearOccurrence F w := by
  obtain ⟨c,i,θ,rect,fork,p,_,_,⟨L⟩⟩ := port
  exact ⟨c,i,traceLayer L.properTrace (hw _) (sp _),rect,fork,L.properTrace.proper⟩

omit [Fintype X] in
theorem primePortOfLinkedSite (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (cc : ClosedPaths P) (rect : RectangularAtoms P)
    (each : ∀ c, CriticalIn P w c U) (linked : LinkedSite P w poly sd rect) : PrimeLabelledPort P w := by
  obtain ⟨c,j,paths⟩ := linked
  let S := piece (relativeFork P w poly sd rect) c
  let H := geometry poly sd rect (fun d => ⟨U,each d⟩) c
  have exp : ExpandedAtoms P id (subsystem P S) := fun d => Or.inr ⟨d.1,fun i => i.2,fun _ h => h⟩
  have hp : Preserves (subsystem P S) w := fun d => poly d.1
  have direct : SubdirectAtoms (subsystem P S) := fun d => sd d.1
  have needs (d : (subsystem P S).C) : EssentialTuple ((subsystem P S).rel d) :=
    essentialOfOutside (J := P) (c := d.1) (outsideOfCriticalIn (each d.1)) poly (each d.1).essential
  obtain ⟨T⟩ := H.properTrace hp direct needs (exp.cycles inh cc) j paths
  exact ⟨j.2.1.1,⟨j.1,j.2.2⟩,H.δ j,rect _ _,fun a b => (H.fork j.2.1 ⟨j.1,j.2.2⟩ a b).symm,
    primeLabelsOfFullTrace (hw _) (sp _) T⟩

private def labelled (w : Operation D (Fin s)) (r : (S : Finset X) × Set (Local D S)) : Prop :=
  ∃ (i : r.1) (θ : Congruence (w i.val)), Rectangular r.2 i ∧ (∀ a b, Fork r.2 i a b ↔ θ.r a b) ∧
    ∃ p : ℕ, p.Prime ∧ (s : ZMod p) = 1 ∧ Nonempty (FaithfulLabels (w i.val) θ (primeSum p s) 0)

omit [Fintype X] [∀ x, Finite (D x)] in
theorem parentPrimeOfBlockedWeak (wk : Paths.Weaker P id F) (poly : Preserves F w)
    (blocked : ¬ TrialSol F U) (rows : ∀ c, CriticalIn P w c U) (crit : ∀ c, CriticalIn F w c V)
    (full : SolutionSubdirect F) (port : PrimeLabelledPort F w) : SolutionSubdirect P ∧ PrimeLabelledPort P w := by
  have keep := fun c => retainedTypedRow wk poly blocked (rows c)
  constructor
  · intro x b
    obtain ⟨a,ok,atX⟩ := full x b
    refine ⟨a,fun c => ?_,atX⟩
    obtain ⟨d,same⟩ := keep c
    exact (congrArg (fun r : (S : Finset X) × Set (Local D S) => proj r.1 a ∈ r.2) same).mp (ok d)
  · obtain ⟨d,h⟩ := port
    obtain ⟨c,eq⟩ := reverseTypedRow wk keep (crit d)
    exact ⟨c,(congrArg (labelled w) eq).mp h⟩

theorem primeTrialInUnlabelledHull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (one : OneConsistent P U) (prior : ∀ x, Strong (w x) (U x))
    (d : Divides (w z) (U z) δ) (unlabelled : ¬ AmbientPrime (w z) δ)
    (b : D z) (hp : Preserves F w) (full : SolutionSubdirect F) (port : PrimeLabelledPort F w)
    (each : ∀ c, CriticalIn F w c (Hull P (inClass z δ.toSetoid U b))) (big : TrialSol F U) :
    TrialSol F (Hull P (inClass z δ.toSetoid U b)) := by
  classical
  obtain ⟨c,i,θ,rect,fork,p,pp,arity,⟨L⟩⟩ := port
  let _ : Fact p.Prime := ⟨pp⟩
  let H := Hull P (inClass z δ.toSetoid U b)
  let R (a : Assign D) (k : ZMod p) := ∃ v, SplitAt c i a v ∧ L.rel (a i.val) v k
  have real (f : Assign D) (h : f ∈ F.Sol) : R f 0 := by
    refine ⟨_,⟨fun j _ => h j,?_⟩,L.diagonal _⟩
    simpa [proj] using h c
  have restore {f : Assign D} : R f 0 → f ∈ F.Sol := by
    rintro ⟨v,split,hit⟩
    exact closeSplit (w := w) c i (traceLayer L.properTrace (hw _) (sp _)) rect
      (fun a b h => (fork a b).mpr h) split ((L.detects hit).mpr rfl)
  by_contra dead
  have stable (a : Fin s → Assign D) (k : Fin s → ZMod p) (h : ∀ n, R (a n) (k n)) :
      R (fun x => w x (fun n => a n x)) (∑ n, k n) := by
    choose v split hv using h
    exact ⟨_,splitMix c i w hp a v split,L.closed _ _ _ hv⟩
  obtain ⟨f,v,small,other,changed,anchor⟩ := commonCriticalSplit c i hp (fun v => by
    obtain ⟨u,sol,rfl⟩ := full i.val v; exact ⟨proj _ u,sol c,rfl⟩) fork (each c)
  let support : AnchorRelation θ := {
    rel a b := ∃ k, L.rel a b k
    closed a b h := by choose k ok using h; exact ⟨_,L.closed a b k ok⟩
    saturated := fun ⟨k,h⟩ l r => ⟨k,L.saturate h l r⟩
    diagonal := fun a => ⟨0,L.diagonal a⟩
    off := by obtain ⟨a,b,k,h,no⟩ := L.nonzero; exact ⟨a,b,⟨k,h⟩,fun eq => no ((L.detects h).mp eq)⟩ }
  obtain ⟨k,lab⟩ := anchor support
  have hit : R f k := ⟨v,⟨other,changed⟩,lab⟩
  have nz : k ≠ 0 := fun e => dead ⟨f,restore (e ▸ hit),small⟩
  obtain ⟨g,sol,bounds⟩ := big
  let S : Set (ZMod p) := {j | ∃ a, R a j}
  have closed : Closed (primeSum p s) S := by
    intro u h; choose a ok using h; exact ⟨_,stable a u ok⟩
  have all := (primeSumSubset (by have := (hw z).1; omega) arity closed).resolve_left
    (fun sing => nz (sing (show k ∈ S from ⟨f,hit⟩) (show 0 ∈ S from ⟨g,real g sol⟩)))
  obtain ⟨a,atZero,within⟩ := primeFibreInUnlabelledHull hw sp poly sd one prior d unlabelled b arity R stable
    (fun x v => by obtain ⟨a,h,e⟩ := full x v; exact ⟨a,real a h,e⟩) (fun k => all.ge (Set.mem_univ k))
    ⟨f,k,hit,small⟩ ⟨g,real g sol,bounds⟩
  exact dead ⟨a,restore atZero,within⟩

theorem primeTrialInNoncentralHull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (sd : SubdirectAtoms P) (one : OneConsistent P U) (prior : ∀ x, Strong (w x) (U x))
    (d : Divides (w z) (U z) δ) (nc : ¬ BlockCentral (w z) (U z) ((prior z).closed (hw z)) δ)
    (b : D z) (hp : Preserves F w) (full : SolutionSubdirect F) (port : PrimeLabelledPort F w)
    (each : ∀ c, CriticalIn F w c (Hull P (inClass z δ.toSetoid U b))) (big : TrialSol F U) :
    TrialSol F (Hull P (inClass z δ.toSetoid U b)) :=
  primeTrialInUnlabelledHull hw sp poly sd one prior d (fun tag => nc (centralOfAmbientPrime _ d tag))
    b hp full port each big

end
end Question13.Geometry.LinearDescent.Fibres
