import CoverAudit.FiniteCharacterSeparation
import CoverAudit.AffineAbsorption

/-! For the idempotent sum on a prime cyclic sort, equality is a
dividing congruence on the full sort and has a proper difference layer. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace Special
open scoped BigOperators
noncomputable section
variable {p s : ℕ} [Fact p.Prime]

def primeSum (p s : ℕ) (u : Fin s → ZMod p) : ZMod p := ∑ i, u i

theorem primeSumLaws (hs : 3 ≤ s) (arity : (s : ZMod p) = 1) :
    WNU (primeSum p s) ∧ IsSpecial (primeSum p s) := by
  classical
  have idemp (a : ZMod p) : primeSum p s (fun _ => a) = a := by
    simp [primeSum,nsmul_eq_mul,arity]
  have exception (a b : ZMod p) (i : Fin s) :
      primeSum p s (Function.update (fun _ => a) i b) = b := by
    have form (j : Fin s) : Function.update (fun _ => a) i b j = a+(if j=i then b-a else 0) := by
      by_cases eq : j = i <;> simp [eq]
    simp [primeSum,form,Finset.sum_add_distrib,nsmul_eq_mul,arity]
  exact ⟨⟨hs,idemp,fun a b i j => (exception a b i).trans (exception a b j).symm⟩,
    fun a b i => by simp only [except_eq,exception]⟩

theorem primeSumSubset (hs : 2 ≤ s) (arity : (s : ZMod p) = 1) {K : Set (ZMod p)}
    (cl : Closed (primeSum p s) K) : K.Subsingleton ∨ K = Set.univ := by
  apply ClassGluing.primeAffineSubset
  intro x hx a ha b hb
  have eq (g : ZMod p) : s • g = g := by simp [nsmul_eq_mul,arity]
  exact (show x-a+b = x+(b-a) by abel) ▸ heapOfIdempotentSum hs eq K cl hx ha hb

theorem primeSumDivisor (hs : 3 ≤ s) (arity : (s : ZMod p) = 1) :
    Divides (primeSum p s) Set.univ (Congruence.equality (primeSum p s)) := by
  classical
  let v := primeSum p s
  obtain ⟨hw,sp⟩ := primeSumLaws hs arity
  let sum : (Fin s → ZMod p) →+ ZMod p := {
    toFun := v
    map_zero' := by simp [v,primeSum]
    map_add' := fun x y => Finset.sum_add_distrib }
  have free : Free v Set.univ := by
    intro C ne cut
    obtain ⟨m,t,absorb⟩ := cut.absorber
    have idem (t : WTerm s (Fin m)) (a : ZMod p) : t.eval v (fun _ => a) = a := by
      induction t with
      | var => rfl
      | node args ih => exact (congrArg v (funext ih)).trans (hw.2.1 a)
    exact affineAbsorberFull (termHom sum t) (idem t) ne (fun u i small => absorb u (fun _ => trivial) i small)
  have nt : ¬ (Set.univ : Set (ZMod p)).Subsingleton := fun h => zero_ne_one (h trivial trivial)
  obtain ⟨γ,d,a,_,b,_,off⟩ := divisorOnFreeDomain hw sp .refl free nt
  have detects (x y : ZMod p) : γ.r x y ↔ x = y := by
    constructor
    · intro xy
      let K := {u | γ.r x u}
      have closed : Closed v K := by
        intro u h
        change γ.r x (v u)
        exact (hw.2.1 x) ▸ (γ.stable (a := fun _ => x) (b := u) h)
      rcases primeSumSubset (by omega) arity closed with one | all
      · exact one (γ.refl _) xy
      · exact (off (γ.trans (γ.symm (show a ∈ K from all.ge trivial)) (show b ∈ K from all.ge trivial))).elim
    · rintro rfl; exact γ.refl _
  have eq : γ = Congruence.equality v := by
    have sets : γ.toSetoid = (Congruence.equality v).toSetoid := Setoid.ext (fun {x y} => detects x y)
    cases γ
    congr
  exact eq ▸ d

def primeDifference (p s : ℕ) : DifferenceLayer (primeSum p s) where
  lower := Congruence.equality _
  upper := {toSetoid := ⊤,stable := fun _ => trivial}
  le := le_top
  diff a b c d := a-b = c-d
  stable a b c d h := by
    change (∑ i, a i) - (∑ i, b i) = (∑ i, c i) - (∑ i, d i)
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => h i)
  diagonals := fun a b _ => (sub_self a).trans (sub_self b).symm
  identical := fun _ _ _ => rfl
  detects := fun h => sub_eq_zero.symm.trans ((congrArg (· = 0) h).to_iff.trans sub_eq_zero)

end
end Question13.Geometry.LinearDescent.Fibres
