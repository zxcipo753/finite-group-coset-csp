import CoverAudit.PrimeObservation
import CoverAudit.PrimeRoot

/-! The mixed two-sort case for a polynomially complete divisor and a
prime affine coordinate. A full affine fibre is binary absorbing. In its
absence the relation is the graph of an additive quotient, which cannot
interpret multiplication as a polynomial on a nontrivial field. -/
namespace Question13.Geometry
open Descent.AbsorbingTrace Relational
open scoped BigOperators
noncomputable section
variable {A : Type} {s p : ℕ} [Fact p.Prime] {w : (Fin s → A) → A}

def polynomialArgs (a b : A) : A ⊕ Bool → A
  | .inl c => c
  | .inr false => a
  | .inr true => b

/-- Binary polynomial completeness, allowing parameters from the algebra. -/
def BinaryPolynomialComplete (w : (Fin s → A) → A) : Prop :=
  ∀ f : A → A → A, ∃ t : WTerm s (A ⊕ Bool), ∀ a b, t.eval w (polynomialArgs a b) = f a b

theorem noPolynomiallyCompleteAffineQuotient (complete : BinaryPolynomialComplete w)
    (π : A → ZMod p) (onto : Function.Surjective π)
    (hom : ∀ u, π (w u) = ∑ n, π (u n)) : False := by
  classical
  let lift := Function.surjInv onto
  have right (a : ZMod p) : π (lift a) = a := Function.rightInverse_surjInv onto a
  obtain ⟨t,reps⟩ := complete (fun a b => lift (π a * π b))
  let a := lift 0
  let b := lift 1
  have rectangle (u : WTerm s (A ⊕ Bool)) :
      π (u.eval w (polynomialArgs a a)) + π (u.eval w (polynomialArgs b b)) =
      π (u.eval w (polynomialArgs a b)) + π (u.eval w (polynomialArgs b a)) := by
    induction u with
    | var k => rcases k with c | (_ | _) <;> simp [WTerm.eval,polynomialArgs,add_comm]
    | node args ih =>
      simp only [WTerm.eval,hom,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n _ => ih n)
  have fail := rectangle t
  simp only [reps,right,show π a = 0 from right _,show π b = 1 from right _,zero_mul,mul_zero,
    one_mul,add_zero,zero_add] at fail
  exact one_ne_zero fail

/-- The finite WNU free of binary absorption has this property in
particular for its displayed binary minor. The subalgebra condition is
included, so absorption is tested only on nonempty compatible subsets. -/
def NoProperMinorAbsorber (w : (Fin s → A) → A) (i : Fin s) : Prop :=
  ∀ B : Set A, B.Nonempty → (∀ u, (∀ n, u n ∈ B) → w u ∈ B) →
    (∀ a b, a ∈ B ∨ b ∈ B → w (fun n => if n = i then a else b) ∈ B) → B = Set.univ

/-- In a compatible subdirect relation the affine coordinate is either
independent of the first sort, or is a surjective affine quotient of it. -/
theorem primeSubdirectGraph (hw : WNU w) (arity : (s : ZMod p) = 1) (i j : Fin s) (different : i ≠ j)
    (free : NoProperMinorAbsorber w i) (R : A → ZMod p → Prop)
    (closed : ∀ (a : Fin s → A) (v : Fin s → ZMod p), (∀ n, R (a n) (v n)) → R (w a) (∑ n, v n))
    (left : ∀ a, ∃ v, R a v) (right : ∀ v, ∃ a, R a v) :
    (∀ a v, R a v) ∨ ∃ π : A → ZMod p, Function.Surjective π ∧
      (∀ a v, R a v ↔ π a = v) ∧ ∀ a, π (w a) = ∑ n, π (a n) := by
  classical
  let B : Set A := {a | ∀ v, R a v}
  have spread (u : Fin s → A) (k : Fin s) (has : u k ∈ B) : w u ∈ B := by
    choose values supports using fun n => left (u n)
    intro b
    let other := ∑ n ∈ Finset.univ.erase k, values n
    let v := Function.update values k (b-other)
    have agrees (n : Fin s) (ne : n ≠ k) : v n = values n := Function.update_of_ne ne _ _
    have rest : (∑ n ∈ Finset.univ.erase k, v n) = other :=
      Finset.sum_congr rfl (fun n h => agrees n (Finset.mem_erase.mp h).1)
    have sum : ∑ n, v n = b := by
      rw [← Finset.sum_erase_add _ v (Finset.mem_univ k),rest,show v k = b-other from Function.update_self ..]
      abel
    apply (congrArg (R (w u)) sum).mp (closed u v ?_)
    intro n
    by_cases e : n = k
    · subst n; exact has _
    · exact (agrees n e).symm ▸ supports n
  by_cases full : B.Nonempty
  · left
    have all := free B full (fun u inside => spread u i (inside i)) (fun a b h => by
      rcases h with ha | hb
      · exact spread _ i (by simpa using ha)
      · exact spread _ j (by simpa [different.symm] using hb))
    exact fun a => (Set.ext_iff.mp all a).mpr trivial
  right
  have unique (a : A) {b c : ZMod p} (hb : R a b) (hc : R a c) : b = c := by
    have shape := ClassGluing.primeAffineSubset (L := {v | R a v}) (by
      intro x hx z hz y hy
      let v (n : Fin s) := if n = i then x else if n = j then y else z
      have h := closed (fun _ => a) v (fun n => by dsimp [v]; split_ifs <;> assumption)
      have sum : ∑ n, v n = x + (y-z) := (sumTwoExceptions arity i j different x z y).trans (by abel)
      exact (congrArg₂ R (hw.2.1 a) sum).mp h)
    rcases shape with one | all
    · exact one hb hc
    · exact (full ⟨a,fun v => (Set.ext_iff.mp all v).mpr trivial⟩).elim
  choose π hπ using left
  refine ⟨π,fun v => ?_,fun a v => ⟨fun h => unique a (hπ a) h,fun e => e ▸ hπ a⟩,?_⟩
  · obtain ⟨a,ha⟩ := right v
    exact ⟨a,unique a (hπ a) ha⟩
  · exact fun a => unique _ (hπ _) (closed a (fun n => π (a n)) (fun n => hπ _))

theorem pcPrimeProduct (hw : WNU w) (arity : (s : ZMod p) = 1) (i j : Fin s) (ne : i ≠ j)
    (complete : BinaryPolynomialComplete w) (free : NoProperMinorAbsorber w i) (R : A → ZMod p → Prop)
    (closed : ∀ (a : Fin s → A) (v : Fin s → ZMod p), (∀ n, R (a n) (v n)) → R (w a) (∑ n, v n))
    (left : ∀ a, ∃ v, R a v) (right : ∀ v, ∃ a, R a v) : ∀ a v, R a v := by
  rcases primeSubdirectGraph hw arity i j ne free R closed left right with all | ⟨π,onto,_,hom⟩
  · exact all
  · exact (noPolynomiallyCompleteAffineQuotient complete π onto hom).elim
end
end Question13.Geometry
