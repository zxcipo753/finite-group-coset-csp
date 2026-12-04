import CoverAudit.PrimePortTrials

/-! Retain the prime-valued incidence of every nonempty weak member as
part of the smaller-trial conclusion. Its private class is tested on
the same member. This removes noncentral dividing roots from the joint
induction. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
  {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

def PrimeSuccess (P : Instance X D) (w : Operation D (Fin s)) : Prop :=
  RectangularAtoms P ∧ SolutionSubdirect P ∧ PrimeLabelledPort P w

def PrimeRootFamily (P : Instance X D) (w : Operation D (Fin s)) (U : Restriction D)
    (z : X) (δ : Congruence (w z)) : Prop :=
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  ∃ (I : Type) (_ : Finite I) (F : I → Instance X D),
    (∀ i, Paths.Weaker P id (F i) ∧ Preserves (F i) w ∧ SolutionSubdirect (F i) ∧ TrialSol (F i) U ∧
      (Nonempty (F i).C → PrimeLabelledPort (F i) w)) ∧
    (∀ b, ∃ i, ¬ TrialSol (F i) (H b)) ∧
    ∀ i, ∃ b, ¬ TrialSol (F i) (H b) ∧ (∀ c, CriticalIn (F i) w c (H b)) ∧
      ∀ j, j ≠ i → TrialSol (F j) (H b)

omit [Fintype X] [∀ x, Finite (D x)] in
theorem PrimeRootFamily.subdirect (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (h : PrimeRootFamily P w U z δ) : SubdirectRootFamily P w U z δ := by
  obtain ⟨I,fin,F,info,kills,privateClass⟩ := h
  exact ⟨I,fin,F,fun i => ⟨(info i).1,(info i).2.1,(info i).2.2.1,
    fun nonempty => linearOfPrimePort hw sp ((info i).2.2.2.2 nonempty)⟩,kills,privateClass⟩

theorem primeFamilyOfSmaller (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (notDone : ¬ (SolutionSubdirect P ∧ PrimeLabelledPort P w))
    (smaller : ∀ J : Instance X D, ∀ V, domainSize V < domainSize U → Paths.Weaker P id J →
      CoverTrial J w V → PrimeSuccess J w) (d : Divides (w z) (U z) δ)
    (split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) : PrimeRootFamily P w U z δ := by
  classical
  let H := fun b => Hull P (inClass z δ.toSetoid U b)
  have blocked (b : D z) : ¬ TrialSol P (H b) :=
    fun ⟨f,sol,within⟩ => T.blocked ⟨f,sol,fun x => (hull_le P _ x (within x)).1⟩
  obtain ⟨I,fin,F,data,kills,priv⟩ := simultaneousCrucialWeakening P w inh T.poly H blocked
  refine ⟨I,fin,F,fun i => ?_,kills,priv⟩
  obtain ⟨wk,hp⟩ := data i
  obtain ⟨b,no,rows,_⟩ := priv i
  refine ⟨wk,hp,?_⟩
  by_cases live : ∀ x, (H b x).Nonempty
  · obtain ⟨strong,one,lt⟩ := rootDivisorHullTrial hw sp T.poly T.subdirect T.strong free T.one z δ d split b live
    have child := T.weaken inh wk hp strong live (weakOneConsistent wk one) no rows
    obtain ⟨_,sd,prime⟩ := smaller (F i) (H b) lt wk child
    have base : TrialSol (F i) U := by
      by_contra dead
      exact notDone (parentPrimeOfBlockedWeak wk hp dead T.rows rows sd prime)
    exact ⟨sd,base,fun _ => prime⟩
  · have empty (c : (F i).C) : False := by
      obtain ⟨a,legal,_⟩ := (rows c).witness
      exact live (fun x => ⟨a x,legal x⟩)
    exact ⟨fun x a => ⟨Function.update (fun y => Classical.choice (inh y)) x a,
      fun c => (empty c).elim,Function.update_self ..⟩,
      ⟨fun x => (T.live x).choose,fun c => (empty c).elim,fun x => (T.live x).choose_spec⟩,
      fun ⟨c⟩ => (empty c).elim⟩

theorem centralOfPrimeFamily (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (d : Divides (w z) (U z) δ) (family : PrimeRootFamily P w U z δ) :
    BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ := by
  classical
  by_contra nc
  obtain ⟨b,hb⟩ := T.live z
  let H (a : D z) := Hull P (inClass z δ.toSetoid U a)
  have live (x : X) : (H b x).Nonempty :=
    noncentralClassHullLive hw sp T.poly T.subdirect T.cycles T.one T.strong T.live δ d nc b hb x
  obtain ⟨I,fin,F,info,kills,privateClass⟩ := family
  obtain ⟨j,reject⟩ := kills b
  have has : Nonempty (F j).C := by
    by_contra empty
    exact reject ⟨fun x => (live x).choose,fun c => (empty ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  obtain ⟨a,blocked,critical,_⟩ := privateClass j
  obtain ⟨_,poly,sd,base,tag⟩ := info j
  exact blocked (primeTrialInNoncentralHull hw sp T.poly T.subdirect T.one T.strong d nc a poly sd (tag has) critical base)

end
end Question13.Geometry.LinearDescent.Fibres
