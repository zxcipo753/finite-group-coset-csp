import Result
import CentralMinor
import SubdirectQuotients

/-! The remaining structural conclusion is expressible in the original
special-WNU signature. A central residual instance supplies congruences.
All difference operations, quotient operations, size decrease and decision
calls are derived in this file and its imports. -/
namespace Question13.Induction
open Coh Relational Retraction Descent
noncomputable section

structure CentralResidual (n s r k : ℕ) extends Obstruction n s r k where
  arityW : 3 ≤ s
  special : ∀ x, Special.IsSpecial (w x)
  full : ∀ x (a : D x), ∃ h : ({x} : Finset X).card ≤ k, ∃ t : Local D {x},
    t ∈ stable.kept ⟨{x},h⟩ ∧ t ⟨x,Finset.mem_singleton_self _⟩ = a
  η : ∀ x, Congruence (w x)
  central : ∀ x, CentralMod (w x) (η x).toSetoid ⊥
  nonzero : ∀ x, Nat.card (D x) = n → ∃ a b : D x, a ≠ b ∧ (η x).r a b

/-- The unsupplied preprocessing theorem. Both outputs are ordinary WNU
instances. In the second output every maximum-size sort carries a nonzero
central congruence. No affine chart, difference term, or quotient solver is
required of the producer. -/
def WNUStructuralReduction : Prop :=
  ∀ n s r : ℕ, 3 ≤ s → ∃ t a : ℕ, 1 ≤ a ∧ ∀ q c : ℕ, ∃ k : ℕ,
    ∀ I : Obstruction (n+1) s r k, (∀ x, Special.IsSpecial (I.w x)) →
      Nonempty (Obstruction n t a q) ∨ Nonempty (CentralResidual (n+1) t a c)

theorem centralResidual_suffices {n s r k : ℕ} (R : CentralResidual n s r k) :
    Nonempty (CentralObstruction n s r k) := by
  classical
  obtain ⟨L,eq,poly⟩ := Special.commonLayers R.P R.w R.arityW R.wnu R.special R.poly R.η R.central
  have nonzero : NonzeroAt L n := by
    intro x h
    obtain ⟨a,b,ne,he⟩ := R.nonzero x h
    exact ⟨a,b,ne,by rw [eq]; exact he⟩
  let γ (x : R.X) : Congruence (R.w x) :=
    ⟨(L x).η,by rw [eq]; exact (R.η x).stable⟩
  have hom (x : R.X) (t : Fin s → R.D x) :
      π L x (R.w x t) = (γ x).onQuotient (π L x ∘ t) := (γ x).map_op t
  have law (x : R.X) : WNU (γ x).onQuotient :=
    imageWNU _ _ _ (show Function.Surjective (π L x) from Quotient.exists_rep) (hom x) (R.wnu x)
  have small (x : R.X) : Nat.card (Quotient (L x).η) < n := by
    have onto : Function.Surjective (π L x) := Quotient.exists_rep
    by_cases h : Nat.card (R.D x) = n
    · obtain ⟨a,b,ne,hab⟩ := nonzero x h
      apply lt_of_not_ge
      intro le
      exact ne ((onto.bijective_of_nat_card_le (h.symm ▸ le)).1 (Quotient.sound hab))
    · exact (Nat.card_le_card_of_surjective _ onto).trans_lt (lt_of_le_of_ne (R.size x) h)
  refine ⟨⟨R.X,R.D,R.P,L,R.size,nonzero,poly,R.arity,R.stable,R.full,R.empty,small,
    fun x => (γ x).onQuotient,law,?_⟩⟩
  intro c t ht
  choose a ha h using ht
  refine ⟨onScope R.w a,R.poly c a ha,?_⟩
  funext i
  apply (hom i.1 (fun j => a j i)).trans
  exact congrArg (γ i.1).onQuotient (funext fun j => congrFun (h j) i)

theorem special_of_wnuReduction (reduce : WNUStructuralReduction) : SpecialStructuralAlternatives := by
  intro n s r hs
  obtain ⟨t,a,ha,step⟩ := reduce n s r hs
  refine ⟨t,a,ha,?_⟩
  intro q c
  obtain ⟨k,h⟩ := step q c
  refine ⟨k,fun I sp => ?_⟩
  rcases h I sp with small | central
  · exact Or.inl small
  · exact Or.inr (central.elim centralResidual_suffices)

theorem question13_of_wnu_reduction (groups : GroupInterface.DecisionStatement)
    (finiteTerm : FiniteMalcevTermTheorem) (reduce : WNUStructuralReduction) :
    Question13Statement :=
  question13_of_special_reduction groups finiteTerm (special_of_wnuReduction reduce)

end
end Question13.Induction
