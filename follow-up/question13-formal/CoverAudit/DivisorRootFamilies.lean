import CoverAudit.DivisorTrialHulls
import CoverAudit.RectangularCoverTrials

/-! Root trials with arbitrary ambient dividing congruences. When a
missing cover is absent, the actual weak instances that obstruct all
root classes are solution-subdirect, and each nonempty one has a
linear occurrence. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents ClassGluing
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P J : Instance X D} {U V : Restriction D}

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
theorem weakOneConsistent (weak : Paths.Weaker P id J) (one : OneConsistent P U) : OneConsistent J U := by
  intro c i b hb
  obtain ⟨d,inc,read⟩ := weak c
  obtain ⟨r,hr,eq,rt⟩ := one d ⟨i.val,inc i⟩ b hb
  exact ⟨_,read _ hr,eq,fun j => rt ⟨j.val,inc j⟩⟩

omit [DecidableEq X] in
theorem TrialCover.missingCoverAtParent (E : TrialCover P w V) (inh : ∀ x, Nonempty (D x))
    (sd : SubdirectAtoms P) (cc : ClosedPaths P) (irr : ¬ Nonempty (ProjectedFailure P)) :
    Nonempty (MissingCover P w) :=
  inheritedRelativeCover E.expanded inh sd cc irr E.poly E.rows E.component
    (fun c => ⟨_,E.critical c⟩) E.missingSort E.value E.missing

/-- All root classes are tested on one finite family. Each member
has a private class on which weakening it strictly matters. -/
def SubdirectRootFamily (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) : Prop :=
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  ∃ (I : Type) (_ : Finite I) (F : I → Instance X D),
    (∀ i, Paths.Weaker P id (F i) ∧ Preserves (F i) w ∧ SolutionSubdirect (F i) ∧
      (Nonempty (F i).C → LinearOccurrence (F i) w)) ∧
    (∀ b, ∃ i, ¬ TrialSol (F i) (H b)) ∧
    ∀ i, ∃ b, ¬ TrialSol (F i) (H b) ∧ (∀ c, CriticalIn (F i) w c (H b)) ∧
      ∀ j, j ≠ i → TrialSol (F j) (H b)

theorem subdirectRootFamilyOfSmaller (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (absent : ¬ Nonempty (MissingCover P w))
    (smaller : ∀ J : Instance X D, ∀ V, domainSize V < domainSize U → Paths.Weaker P id J →
      CoverTrial J w V → TrialOutcome J w V) (z : X) (δ : Congruence (w z)) (d : Divides (w z) (U z) δ)
    (splits : ∃ u ∈ U z, ∃ v ∈ U z, ¬ δ.r u v) : SubdirectRootFamily P w U z δ := by
  classical
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  have blocked (b : D z) : ¬ TrialSol P (H b) :=
    fun ⟨f,sol,good⟩ => T.blocked ⟨f,sol,fun x => (hull_le P _ x (good x)).1⟩
  obtain ⟨I,fin,F,props,dead,privateClass⟩ := simultaneousCrucialWeakening P w inh T.poly H blocked
  refine ⟨I,fin,F,fun i => ?_,dead,privateClass⟩
  obtain ⟨weak,poly⟩ := props i
  obtain ⟨b,no,rows,_⟩ := privateClass i
  refine ⟨weak,poly,?_⟩
  by_cases live : ∀ x, (H b x).Nonempty
  · obtain ⟨strong,one,lt⟩ := rootDivisorHullTrial hw sp T.poly T.subdirect T.strong free T.one z δ d splits b live
    have trial := T.weaken inh weak poly strong live (weakOneConsistent weak one) no rows
    rcases (smaller (F i) (H b) lt weak trial).2 with yes | cover
    · exact ⟨yes.1,fun _ => yes.2⟩
    · obtain ⟨M⟩ := cover.some.missingCoverAtParent inh trial.subdirect trial.cycles trial.irreducible
      exact (absent ⟨M.overExpansion (p := id) (fun c => Or.inr (weak c))⟩).elim
  · have empty (c : (F i).C) : False := by
      obtain ⟨a,inside,_⟩ := (rows c).witness
      exact live (fun x => ⟨a x,inside x⟩)
    exact ⟨fun x a => ⟨Function.update (fun y => Classical.choice (inh y)) x a,
      fun c => (empty c).elim,Function.update_self ..⟩,fun ⟨c⟩ => (empty c).elim⟩

end
end Question13.Geometry.LinearDescent.Fibres
