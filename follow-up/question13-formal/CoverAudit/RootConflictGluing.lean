import CoverAudit.CentralRootCharacters
import CoverAudit.RootFixedClasses
import CoverAudit.ParentPrimeObstruction

/-! Classify the concrete data at each splitting dividing root of a
terminal rectangular trial. A cover construction from these data would
suffice for the unrestricted, possibly non-idempotent Question 13. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing CriticalRectangles ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
  {s : ℕ} {w : Operation D (Fin s)} {P : Instance X D} {U : Restriction D} {z : X} {δ : Congruence (w z)}

def SmallerLinearRootTrial (P : Instance X D) (w : Operation D (Fin s)) (U H : Restriction D) : Prop :=
  (∀ x, (H x).Nonempty) ∧ (∀ x, Strong (w x) (H x)) ∧ OneConsistent P H ∧ domainSize H < domainSize U ∧
    ∃ F : Instance X D, Paths.Weaker P id F ∧ Preserves F w ∧ SolutionSubdirect F ∧
      LinearOccurrence F w ∧ TrialSol F U ∧ ¬ TrialSol F H

theorem linearTrialForEveryNoncentralClass (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (d : Divides (w z) (U z) δ) (split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b)
    (nc : ¬ BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ) (b : D z) (hb : b ∈ U z) :
    SmallerLinearRootTrial P w U (Hull P (inClass z δ.toSetoid U b)) := by
  classical
  let H := Hull P (inClass z δ.toSetoid U b)
  have live (x) : (H x).Nonempty :=
    noncentralClassHullLive hw sp T.poly T.subdirect T.cycles T.one T.strong T.live δ d nc b hb x
  obtain ⟨strong,one,lt⟩ := rootDivisorHullTrial hw sp T.poly T.subdirect T.strong free T.one z δ d split b live
  obtain ⟨I,_,F,data,kill,priv⟩ := family
  obtain ⟨i,no⟩ := kill b
  obtain ⟨weak,poly,sd,linear⟩ := data i
  obtain ⟨_,_,critical,_⟩ := priv i
  have has : Nonempty (F i).C := by
    by_contra none
    exact no ⟨fun x => (live x).choose,fun c => (none ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  exact ⟨live,strong,one,lt,F i,weak,poly,sd,linear has,
    privateMemberSolvesPredecessor T.rows T.live residual weak poly critical sd linear,no⟩

def ClassifiedRoot (T : CoverTrial P w U) (hw : ∀ x, WNU (w x)) (z : X) (δ : Congruence (w z)) : Prop :=
  let cl := (T.strong z).closed (hw z)
  SubdirectRootFamily P w U z δ ∧
    ((BlockCentral (w z) (U z) cl δ ∧ U ≠ (fun _ => Set.univ) ∧
      ∀ c : P.C, ∃ A : RootRowTrial P w U z δ c, Nonempty (RootCharacterRow A cl)) ∨
     (¬ BlockCentral (w z) (U z) cl δ ∧ ¬ PrimeLabelledPort P w ∧
      (∀ b ∈ U z, SmallerLinearRootTrial P w U (Hull P (inClass z δ.toSetoid U b))) ∧
      (U = (fun _ => Set.univ) → MovableClasses δ) ∧
      ∀ c : P.C, ∃ A : RootRowTrial P w U z δ c, RootPathGap A ∧
        (U = (fun _ => Set.univ) → MovingRootPair A)))

theorem classifyRoot (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (free : ∀ x, Free (w x) (U x))
    (residual : ¬ (SolutionSubdirect P ∧ LinearOccurrence P w)) (family : SubdirectRootFamily P w U z δ)
    (noPrime : ¬ FullPrimeDivisor w U) (d : Divides (w z) (U z) δ)
    (split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) : ClassifiedRoot T hw z δ := by
  classical
  refine ⟨family,?_⟩
  by_cases cen : BlockCentral (w z) (U z) ((T.strong z).closed (hw z)) δ
  · refine Or.inl ⟨cen,?_,fun c => ?_⟩
    · rintro rfl
      obtain ⟨a,_,b,_,off⟩ := split
      exact noPrime (fullPrimeOfBlockCentral (hw z) (sp z) d ⟨a,b,off⟩ cen)
    · obtain ⟨A⟩ := rootRowTrial T residual z δ family c
      exact ⟨A,characterRowOfCentral hw sp (fun x => (T.strong x).closed (hw x)) cen A⟩
  · refine Or.inr ⟨cen,noPrimeLabelledParent hw sp T residual family d cen,linearTrialForEveryNoncentralClass hw sp T free residual family d split cen,?_,fun c => ?_⟩
    · rintro rfl
      exact movableAtFull hw sp T family d cen
    · obtain ⟨A⟩ := rootRowTrial T residual z δ family c
      refine ⟨A,rootPathGapOfNoncentral hw sp T d cen A,?_⟩
      rintro rfl
      exact movingPairAtFull hw sp d cen A

/-- The remaining cover construction on classified actual root trials. -/
def RemainingRootConflicts : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
    (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → ∀ hw : ∀ x, WNU (w x), (∀ x, Special.IsSpecial (w x)) →
    ∀ T : CoverTrial P w U, (∀ x, Free (w x) (U x)) → (∃ x, ¬ (U x).Subsingleton) →
    ∀ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w T.poly T.subdirect rect) c))) →
      ¬ (SolutionSubdirect P ∧ LinearOccurrence P w) →
      (∀ z (δ : Congruence (w z)), Divides (w z) (U z) δ →
        (∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b) → ClassifiedRoot T hw z δ) → Nonempty (MissingCover P w)

theorem rootGluingOfRootConflicts (h : RemainingRootConflicts) : RemainingRootGluing := by
  intro X _ _ D _ s w P U inh hw sp T free nontrivial rect pieces residual families noPrime
  exact h w P U inh hw sp T free nontrivial rect pieces residual (fun z δ d split =>
    classifyRoot hw sp T free residual (families z δ d split) noPrime d split)

theorem question13OfRootConflicts (h : RemainingRootConflicts) : Question13General :=
  question13OfRootGluing (rootGluingOfRootConflicts h)

end
end Question13.Geometry.LinearDescent.Fibres
