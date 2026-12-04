import CoverAudit.RootQuotientPermutation

/-! At a noncentral dividing root of a full predecessor, the weak
family yields a quotient automorphism moving each prescribed class.
A common fixed class therefore already forces a missing cover. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction CriticalRectangles
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {z : X} {δ : Congruence (w z)}

def MovableClasses (δ : Congruence (w z)) : Prop :=
  ∀ q : Quotient δ.toSetoid, ∃ e : Quotient δ.toSetoid ≃ Quotient δ.toSetoid,
    OpHom e (classOperation δ) (classOperation δ) ∧ e q ≠ q

theorem movableAtFull (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w (fun _ => Set.univ)) (fam : SubdirectRootFamily P w (fun _ => Set.univ) z δ)
    (d : Divides (w z) Set.univ δ) (nc : ¬ BlockCentral (w z) Set.univ (fun _ _ => trivial) δ) :
    MovableClasses δ := by
  classical
  intro q
  let U : Restriction D := fun _ => Set.univ
  let V := inClass z δ.toSetoid U q.out
  obtain ⟨I,finiteI,F,data,blocked,_⟩ := fam
  obtain ⟨i,dead⟩ := blocked q.out
  obtain ⟨weak,poly,sd,_⟩ := data i
  obtain ⟨tree,_,_,test⟩ := attachUniversalTrees P id (F i) (fun k => Or.inr (weak k))
  let Q (x : X) := Query.compile (tree x)
  let Y := Attachment.Vertex Q
  let p : Y → X := Attachment.parent Q
  let J := Attachment.instanceOf Q (F i)
  let finY : Finite Y := inferInstanceAs (Finite (Attachment.Vertex Q))
  have jp : Preserves J (fun y => w (p y)) := Attachment.preserves Q (F i) w T.poly poly
  have full : SolutionSubdirect J := Attachment.subdirect Q (F i) sd (fun x => Query.fullTreeVertex T.subdirect (tree x))
  have live : TrialSol J (fun y => U (p y)) := by
    obtain ⟨f,hf,_⟩ := full (Attachment.base Q z) q.out
    exact ⟨f,hf,fun _ => trivial⟩
  have no : ¬ TrialSol J (fun y => V (p y)) := by
    rintro ⟨f,ok,bounded⟩
    let a (x : X) := f (Attachment.base Q x)
    have recov := (test V a).mpr ⟨f,ok,fun _ => rfl,bounded⟩
    exact dead ⟨a,recov.1,recov.2⟩
  obtain ⟨K⟩ := minimalRootPins (U := U) (z := z) (δ := δ) q.out live no
  obtain ⟨_,_,_,_,_,e,hom,off,_⟩ := movingPairOfConflict hw sp d nc jp full K
  exact ⟨e,hom,by simpa only [classMap,Quotient.out_eq] using off⟩

theorem missingCoverOfFixedClass (inh : ∀ x, Nonempty (D x)) (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (T : CoverTrial P w (fun _ => Set.univ))
    (rect : RectangularAtoms P) (families : ObstructedRootDivisors P w (fun _ => Set.univ))
    (d : Divides (w z) Set.univ δ) (splits : ∃ a b, ¬ δ.r a b)
    (fixedClass : ∃ q : Quotient δ.toSetoid, ∀ e : Quotient δ.toSetoid ≃ Quotient δ.toSetoid,
      OpHom e (classOperation δ) (classOperation δ) → e q = q) : Nonempty (MissingCover P w) := by
  classical
  by_cases cen : BlockCentral (w z) Set.univ (fun _ _ => trivial) δ
  · exact missingCoverOfFullPrimeFamily inh hw T rect families (fullPrimeOfBlockCentral (hw z) (sp z) d splits cen)
  obtain ⟨a,b,apart⟩ := splits
  obtain ⟨q,fixed⟩ := fixedClass
  obtain ⟨e,hom,off⟩ := movableAtFull hw sp T (families z δ d ⟨a,trivial,b,trivial,apart⟩) d cen q
  exact (off (fixed e hom)).elim

end
end Question13.Geometry.LinearDescent.Fibres
