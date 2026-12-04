import CoverAudit.PrimeFamilyDescent
import CoverAudit.DividingPrimeChart

/-! A live root-class hull forces a prime coordinate chart on the
whole predecessor, with differences labelled on the ambient sort.
The complementary case has a finite family of explicit tree tests
rejecting every root class. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)] {s : ℕ}
  {P : Instance X D} {w : Operation D (Fin s)} {U : Restriction D} {z : X} {δ : Congruence (w z)}

def RootClassTreeFailures (P : Instance X D) (U : Restriction D) (z : X) (ρ : Setoid (D z)) : Prop :=
  ∃ T : ∀ x, Tree P x, ∀ b : D z, ∃ x, ∀ a : D x, ¬ Realizes (inClass z ρ U b) (T x) a

theorem primeOnLiveRoot (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (d : Divides (w z) (U z) δ) (family : PrimeRootFamily P w U z δ)
    (b : D z) (live : ∀ x, (Hull P (inClass z δ.toSetoid U b) x).Nonempty) : AmbientPrime (w z) δ := by
  classical
  by_contra unlabelled
  obtain ⟨I,fin,F,info,kills,privateClass⟩ := family
  obtain ⟨j,reject⟩ := kills b
  have has : Nonempty (F j).C := by
    by_contra empty
    exact reject ⟨fun x => (live x).choose,fun c => (empty ⟨c⟩).elim,fun x => (live x).choose_spec⟩
  obtain ⟨a,blocked,critical,_⟩ := privateClass j
  obtain ⟨_,poly,sd,base,tag⟩ := info j
  exact blocked (primeTrialInUnlabelledHull hw sp T.poly T.subdirect T.one T.strong d unlabelled a
    poly sd (tag has) critical base)

theorem chartOrRootTrees (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (d : Divides (w z) (U z) δ) (split : ∃ a ∈ U z, ∃ b ∈ U z, ¬ δ.r a b)
    (family : PrimeRootFamily P w U z δ) :
    DividingPrimeChart (w z) (U z) ((T.strong z).closed (hw z)) δ ∨ RootClassTreeFailures P U z δ.toSetoid := by
  classical
  by_cases any : ∃ b : D z, ∀ x, (Hull P (inClass z δ.toSetoid U b) x).Nonempty
  · obtain ⟨b,live⟩ := any
    exact Or.inl (chartOfAmbientPrime (hw z) (sp z) _ d split (primeOnLiveRoot hw sp T d family b live))
  · choose test good using fun x => treeForAllDomains P x
    refine Or.inr ⟨test,fun b => ?_⟩
    obtain ⟨x,empty⟩ := Classical.not_forall.mp (fun live => any ⟨b,live⟩)
    exact ⟨x,fun a fit => empty ⟨a,((good x _).1 a).mp fit⟩⟩

end
end Question13.Geometry.LinearDescent.Fibres
