import CommonTerms
import SpecialWNU
import BridgeTrace

/-! Special-WNU reduction for the route through a common Mal'tsev term.
The remaining structural hypothesis only takes already-special WNU instances. -/
namespace Question13.Induction
open Coh Relational
noncomputable section

def SpecialStructuralAlternatives : Prop :=
  ∀ n s r : ℕ, 3 ≤ s → ∃ t a : ℕ, 1 ≤ a ∧ ∀ q c : ℕ, ∃ k : ℕ,
    ∀ I : Obstruction (n+1) s r k, (∀ x, Special.IsSpecial (I.w x)) →
      Nonempty (Obstruction n t a q) ∨ Nonempty (CentralObstruction (n+1) t a c)

theorem structural_of_special (special : SpecialStructuralAlternatives) : StructuralAlternatives := by
  intro n s r
  by_cases hs : 3 ≤ s
  · obtain ⟨v,hv,prepare⟩ := Special.preprocess (n+1) s hs
    obtain ⟨t,a,ha,step⟩ := special n v r hv
    refine ⟨t,a,ha,?_⟩
    intro q c
    obtain ⟨k,red⟩ := step q c
    refine ⟨k,?_⟩
    intro I
    obtain ⟨f,fs,hf⟩ := prepare I.P I.w I.size I.wnu I.poly
    let J : Obstruction (n+1) v r k :=
      ⟨I.X,I.D,I.P,f,I.size,fun x => (fs x).1,hf,I.arity,I.stable,I.empty⟩
    exact red J (fun x => (fs x).2)
  · refine ⟨3,1,le_rfl,fun _ _ => ⟨max 1 r,?_⟩⟩
    intro I
    letI (x : I.X) : Subsingleton (I.D x) := (hs (I.wnu x).1).elim
    exact (I.empty ((subsingleton_decides I.P (le_max_left _ _)
      (fun c => (I.arity c).trans (le_max_right _ _))).mp
      ((accepts_iff _ _).mpr ⟨I.stable⟩))).elim

theorem question13_of_special_reduction (groups : GroupInterface.DecisionStatement)
    (standard : FiniteMalcevTermTheorem) (structural : SpecialStructuralAlternatives) :
    Question13Statement :=
  question13_of_finite_algebra_inputs groups standard (structural_of_special structural)

end
end Question13.Induction
