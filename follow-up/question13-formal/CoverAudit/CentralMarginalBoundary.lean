import CoverAudit.CentralMarginalTrials
import CoverAudit.CentralPredecessorReduction
import CoverAudit.PinnedTreeWidth

/-! A necessary finite obstruction to a negative answer to Question 13.
It arises on a proper predecessor of the covering induction; the ambient
instance in this certificate need not itself refute the algorithm. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section

theorem commonMarginalIffAssembledSolution {X I : Type} [Finite I] {Y : I → Type} [∀ i, Finite (Y i)]
    {D : X → Type} {s : ℕ} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}
    (p : ∀ i, Y i → X) (J : ∀ i, Instance (Y i) (D ∘ p i))
    (hp : ∀ i, Preserves (J i) (fun y => w (p i y))) (hw : WNU (w z)) (sp : Special.IsSpecial (w z))
    (cl : ∀ x, Closed (w x) (U x)) (cen : BlockCentral (w z) (U z) (cl z) δ) (live : (U z).Nonempty) :
    (∃ ν : RootClasses δ U →₀ ℤ, ∀ i, CommonRootMarginal (p i) (J i) U z δ ν) ↔
      TrialSol (ClassGluing.assemble z p J δ.toSetoid) (fun y => U (ClassGluing.owner z p y)) := by
  rw [commonMarginalIffCommonClass p J hp hw sp cl cen live]
  constructor
  · rintro ⟨b,hit,each⟩
    obtain ⟨f,sol,_,within⟩ := (rootProjection z p J δ.toSetoid U b).mpr ⟨hit,each⟩
    exact ⟨f,sol,within⟩
  · rintro ⟨f,sol,within⟩
    exact ⟨f none,(rootProjection z p J δ.toSetoid U _).mp ⟨f,sol,rfl,within⟩⟩

structure CentralMarginalCountertrial where
  X : Type
  [finiteX : Fintype X]
  [decideX : DecidableEq X]
  D : X → Type
  [finiteD : ∀ x, Finite (D x)]
  s : ℕ
  w : Operation D (Fin s)
  P : Instance X D
  U : Restriction D
  hw : ∀ x, WNU (w x)
  sp : ∀ x, Special.IsSpecial (w x)
  trial : CoverTrial P w U
  proper : U ≠ (fun _ => Set.univ)
  free : ∀ x, Free (w x) (U x)
  z : X
  δ : Congruence (w z)
  div : Divides (w z) (U z) δ
  split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b
  central : BlockCentral (w z) (U z) ((trial.strong z).closed (hw z)) δ
  rect : RectangularAtoms P
  pieces : ∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w trial.poly trial.subdirect rect) c))
  lacksPort : ¬ (SolutionSubdirect P ∧ PrimeLabelledPort P w)
  lacksCover : ¬ Nonempty (MissingCover P w)
  I : Type
  [finiteI : Finite I]
  expansions : I → MarginalTrial P w U
  rejectsClass : ∀ b, ∃ i, ¬ TrialSol (expansions i).J
    (fun y => inClass z δ.toSetoid U b ((expansions i).parent y))
  rejectsMarginal : ∀ ν : RootClasses δ U →₀ ℤ, ∃ i,
    ¬ CommonRootMarginal (expansions i).parent (expansions i).J U z δ ν
  retains : ∀ c, ∃ i, (expansions i).retains c
  chartOrRejected : DividingPrimeChart (w z) (U z) ((trial.strong z).closed (hw z)) δ ∨
    (RootClassTreeFailures P U z δ.toSetoid ∧
      ∀ {r k : ℕ}, 1 ≤ r → 1+r ≤ k → P.Arity r → ¬ accepts (trialInstance P U) k)

theorem centralMarginalTrialOfQuestion13Failure (failure : ¬ Question13General) :
    Nonempty CentralMarginalCountertrial := by
  classical
  by_contra absent
  apply failure
  apply question13OfCentralPredecessors
  intro X fin dec D fd s w P U inh hw sp T proper free nonsingle rect pieces noPort roots
  by_contra noCover
  obtain ⟨z,nontrivial⟩ := nonsingle
  obtain ⟨δ,div,a,ha,b,hb,off⟩ := divisorOnFreeDomain (hw z) (sp z) (T.strong z) (free z) nontrivial
  have split := (show ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b from ⟨a,ha,b,hb,off⟩)
  obtain ⟨cen,family,alt⟩ := roots z δ div split
  obtain ⟨I,fi,A,reject,marginal,keeps⟩ := marginalTrialsOfCentralFamily T hw (sp z) cen family
  apply absent
  refine ⟨{
    X := X
    D := D
    s := s
    w := w
    P := P
    U := U
    hw := hw
    sp := sp
    trial := T
    proper := proper
    free := free
    z := z
    δ := δ
    div := div
    split := split
    central := cen
    rect := rect
    pieces := pieces
    lacksPort := noPort
    lacksCover := noCover
    I := I
    expansions := A
    rejectsClass := reject
    rejectsMarginal := marginal
    retains := keeps
    chartOrRejected := ?_ }⟩
  exact alt.imp_right (fun trees => ⟨trees,fun pos size arity =>
    treeFailuresRejectRestricted δ.toSetoid pos size arity trees⟩)

end
end Question13.Geometry.LinearDescent.Fibres
