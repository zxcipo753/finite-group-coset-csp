import CoverAudit.RootFamilyGluing
import CoverAudit.CriticalRetention

/-! Rigidity of a weakening which is blocked in its predecessor. Every
parent row is retained with its complete scope and relation. If the weak
rows have private witnesses in a second trial, every weak row is retained
in reverse as well. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction
noncomputable section
variable {X : Type} [DecidableEq X] {D : X → Type} {s : ℕ} {w : Operation D (Fin s)}
  {P J : Instance X D} {U V : Restriction D}

def typedRow (P : Instance X D) (c : P.C) : (S : Finset X) × Set (Local D S) :=
  ⟨P.scope c,P.rel c⟩

omit [DecidableEq X] in
private theorem sameRow {S T : Finset X} {R : Set (Local D S)} {L : Set (Local D T)}
    (e : S = T) (read : ∀ t : Local D T, (fun i : S => t ⟨i.val,e ▸ i.property⟩) ∈ R ↔ t ∈ L) :
    (⟨S,R⟩ : (K : Finset X) × Set (Local D K)) = ⟨T,L⟩ := by
  subst T
  exact congrArg (Sigma.mk S) (Set.ext read)

theorem retainedTypedRow (weak : Paths.Weaker P id J) (poly : Preserves J w)
    (dead : ¬ TrialSol J U) {c : P.C} (critical : CriticalIn P w c U) :
    ∃ d : J.C, typedRow J d = typedRow P c := by
  obtain ⟨d,inc,onto,eq⟩ := criticalPullback critical (fun k => Or.inr (weak k)) poly dead
  have same : J.scope d = P.scope c := by
    apply Finset.Subset.antisymm
    · intro x hx
      exact inc ⟨x,hx⟩
    · intro x hx
      obtain ⟨i,h⟩ := onto ⟨x,hx⟩
      have e : i.val = x := congrArg Subtype.val h
      exact e ▸ i.property
  exact ⟨d,sameRow same eq⟩

private def accepts (a : Assign D) (r : (S : Finset X) × Set (Local D S)) : Prop :=
  proj r.1 a ∈ r.2

/-- One witness violating a weak row and satisfying its peers identifies
that row with a full parent row whenever the parent rows are retained. -/
theorem reverseTypedRow (weak : Paths.Weaker P id J) (retained : ∀ c : P.C, ∃ d, typedRow J d = typedRow P c)
    {d : J.C} (critical : CriticalIn J w d V) : ∃ c : P.C, typedRow J d = typedRow P c := by
  classical
  obtain ⟨a,_,others,miss,_⟩ := critical.witness
  by_contra! no
  have good : a ∈ P.Sol := by
    intro c
    obtain ⟨j,h⟩ := retained c
    have ne : j ≠ d := fun e => no c (e ▸ h)
    exact (congrArg (accepts a) h).mp (others j ne)
  obtain ⟨c,inc,take⟩ := weak d
  exact miss (take _ (good c))

private def hasLayer (w : Operation D (Fin s)) (r : (S : Finset X) × Set (Local D S)) : Prop :=
  ∃ (i : r.1) (L : DifferenceLayer (w i.val)), Rectangular r.2 i ∧
    (∀ a b, Fork r.2 i a b ↔ L.lower.r a b) ∧ ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b

theorem parentLinearOfBlockedChild (weak : Paths.Weaker P id J) (poly : Preserves J w)
    (dead : ¬ TrialSol J U) (rows : ∀ c, CriticalIn P w c U) (critical : ∀ d, CriticalIn J w d V)
    (full : SolutionSubdirect J) (linear : LinearOccurrence J w) : SolutionSubdirect P ∧ LinearOccurrence P w := by
  have keep := fun c => retainedTypedRow weak poly dead (rows c)
  constructor
  · intro x a
    obtain ⟨f,sol,hits⟩ := full x a
    refine ⟨f,fun c => ?_,hits⟩
    obtain ⟨d,h⟩ := keep c
    exact (congrArg (accepts f) h).mp (sol d)
  · obtain ⟨d,h⟩ := linear
    obtain ⟨c,eq⟩ := reverseTypedRow weak keep (critical d)
    exact ⟨c,(congrArg (hasLayer w) eq).mp h⟩

/-- Every private weak piece has a real solution in the predecessor,
even when it is the sole member of the family. -/
theorem privateMemberSolvesPredecessor (rows : ∀ c, CriticalIn P w c U) (live : ∀ x, (U x).Nonempty)
    (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (weak : Paths.Weaker P id J)
    (poly : Preserves J w) (critical : ∀ d, CriticalIn J w d V) (full : SolutionSubdirect J)
    (linear : Nonempty J.C → LinearOccurrence J w) : TrialSol J U := by
  classical
  by_contra blocked
  have nc : Nonempty J.C := by
    by_contra none
    exact blocked ⟨fun x => (live x).choose,fun c => (none ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  exact residual (parentLinearOfBlockedChild weak poly blocked rows critical full (linear nc))

end
end Question13.Geometry.LinearDescent.Fibres
