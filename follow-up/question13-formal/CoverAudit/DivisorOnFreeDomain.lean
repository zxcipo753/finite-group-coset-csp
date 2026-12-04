import CoverAudit.LinkedFreeBlock
import CoverAudit.FreeTerminalTrials

/-! A maximal congruence which still separates two points of a strong
unary-free subdomain is a dividing congruence of the ambient algebra. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction CriticalRectangles ForkComponents
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem divisorOnFreeDomain [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {U : Set A} (strong : Strong w U) (free : Free w U) (nontrivial : ¬ U.Subsingleton) :
    ∃ δ : Congruence w, Divides w U δ ∧ ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b := by
  classical
  let Z : Set (Congruence w) := {δ | ∃ a ∈ U, ∃ b ∈ U, ¬ δ.r a b}
  have seed : Z.Nonempty := by
    refine ⟨Congruence.equality w,?_⟩
    by_contra! no
    apply nontrivial
    intro x hx y hy
    by_contra neq
    exact no ⟨x,hx,y,hy,neq⟩
  obtain ⟨δ,hδ,maximal⟩ := Set.Finite.exists_maximalFor Congruence.toSetoid Z (Set.toFinite _) seed
  obtain ⟨a,ha,b,hb,off⟩ := hδ
  have square (L : AnchorRelation δ) : ∀ x ∈ U, ∀ y ∈ U, L.rel x y := by
    apply linkedFreeBlock hw sp strong ⟨a,ha⟩ free L.rel L.diagonal L.closed
    intro x hx y hy
    let γ := linkCongruence L.rel L.diagonal L.closed
    by_contra omitted
    have sep : γ ∈ Z := ⟨x,hx,y,hy,omitted⟩
    have le : δ.toSetoid ≤ γ.toSetoid := fun {r t} same =>
      ⟨0,L.saturated (L.diagonal r) (δ.refl r) same⟩
    obtain ⟨r,t,edge,out⟩ := L.off
    exact out (maximal sep le (show γ.r r t from ⟨0,edge⟩))
  refine ⟨δ,⟨fun L R => ⟨a,b,square L a ha b hb,square R a ha b hb,off⟩,
    fun x hx y hy L => square L x hx y hy,freeImage (classMap_op δ) (strong.closed hw) free⟩,
    a,ha,b,hb,off⟩

/-- The divisor lives on the original sort. The chosen class really is a
nonempty, strict strong step on the current domain. -/
theorem strictDividingClass [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {U : Set A} (strong : Strong w U) (free : Free w U) (nontrivial : ¬ U.Subsingleton) :
    ∃ (δ : Congruence w) (a : A), Divides w U δ ∧ a ∈ U ∧ cutClass U δ a ⊂ U ∧
      StrongCut w U (cutClass U δ a) := by
  obtain ⟨δ,div,a,ha,b,hb,off⟩ := divisorOnFreeDomain hw sp strong free nontrivial
  have proper : cutClass U δ a ⊂ U := ⟨Set.inter_subset_left,fun le => off (δ.symm (Quotient.exact (le hb).2))⟩
  exact ⟨δ,a,div,ha,proper,.dividing proper ⟨a,ha,rfl⟩ δ div a rfl⟩

/-- Terminal cases after finding an actual proper dividing class on every
nontrivial current domain. The remaining implication is the structural
alternative for the constraints and the expansion. -/
def DividingForkCases : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (w : Operation D (Fin s)) (P : Instance X D) (U : Restriction D),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    ∀ poly : Preserves P w, (∀ c, (P.rel c).Nonempty) → ∀ sd : SubdirectAtoms P,
    ClosedPaths P → ¬ Nonempty (ProjectedFailure P) → (∀ x, Strong (w x) (U x)) →
    (∀ x, (U x).Nonempty) → OneConsistent P U → ¬ TrialSol P U → (∀ c, CriticalIn P w c U) →
    (∃ x, ¬ (U x).Subsingleton) → (∀ x, Free (w x) (U x)) →
    (∀ x, ¬ (U x).Subsingleton → ∃ (δ : Congruence (w x)) (a : D x), Divides (w x) (U x) δ ∧
      a ∈ U x ∧ cutClass (U x) δ a ⊂ U x ∧ StrongCut (w x) (U x) (cutClass (U x) δ a)) →
    (¬ RectangularAtoms P ∨ ∃ rect : RectangularAtoms P,
      (∀ c, SolutionSubdirect (subsystem P (piece (relativeFork P w poly sd rect) c))) ∧
      ¬ (SolutionSubdirect P ∧ LinkedSite P w poly sd rect)) → TrialOutcome P w U

theorem freeForksOfDividing (remaining : DividingForkCases) : FreeForkCases := by
  intro X _ _ D _ s w P U inh hw sp poly rows sd cc irr prior live one blocked critical nontrivial free forks
  exact remaining w P U inh hw sp poly rows sd cc irr prior live one blocked critical nontrivial free
    (fun x n => strictDividingClass (hw x) (sp x) (prior x) (free x) n) forks

theorem remainingCoverOfDividingForks (h : DividingForkCases) : RemainingCover41 :=
  remainingCoverOfFreeForks (freeForksOfDividing h)

theorem question13OfDividingForks (h : DividingForkCases) : Question13General :=
  question13OfFreeForks (freeForksOfDividing h)

end
end Question13.Geometry.LinearDescent.Fibres

