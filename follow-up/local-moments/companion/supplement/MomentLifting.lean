import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Basic

namespace CohMomentLifting

open scoped BigOperators

/-- Level i represents tables at the i-th iterate of the prime-field width
bound above a chosen target arity. Each restriction is additive. -/
def descend {T : ℕ → Type*} [∀ i, AddCommGroup (T i)]
    (restrict : ∀ i, T (i + 1) →+ T i) (i : ℕ) :
    (n : ℕ) → T (i + n) →+ T i
  | 0 => AddMonoidHom.id _
  | n + 1 => (descend restrict i n).comp (restrict (i + n))

theorem descendGlobal {T : ℕ → Type*} [∀ i, AddCommGroup (T i)]
    {W : Type*} [AddCommGroup W] (restrict : ∀ i, T (i + 1) →+ T i)
    (marginal : ∀ i, W →+ T i)
    (consistent : ∀ i w, restrict i (marginal (i + 1) w) = marginal i w)
    (i n : ℕ) (w : W) :
    descend restrict i n (marginal (i + n) w) = marginal i w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change descend restrict i n (restrict (i+n) (marginal ((i+n)+1) w)) = _
    rw [consistent, ih]

/-- A single level of prime matching gives a p-divisible compatible
residual. Taking n levels gives one global measure modulo p^n. -/
theorem liftPrimePowers {T : ℕ → Type*} [∀ i, AddCommGroup (T i)]
    {W : Type*} [AddCommGroup W] (p : ℕ)
    (restrict : ∀ i, T (i + 1) →+ T i) (marginal : ∀ i, W →+ T i)
    (consistent : ∀ i w, restrict i (marginal (i + 1) w) = marginal i w)
    (matchDigit : ∀ i (v : T (i+1)), ∃ (w : W) (b : T i),
      restrict i v = marginal i w + p • b)
    (i n : ℕ) (v : T (i + n)) :
    ∃ (w : W) (b : T i), descend restrict i n v = marginal i w + p^n • b := by
  induction n with
  | zero =>
    exact ⟨0, v, by simp [descend]⟩
  | succ n ih =>
    obtain ⟨w₀, b₀, digit⟩ := matchDigit (i+n) v
    obtain ⟨w, b, rest⟩ := ih b₀
    refine ⟨w₀ + p • w, b, ?_⟩
    change descend restrict i n (restrict (i+n) v) = _
    rw [digit, map_add, map_nsmul, descendGlobal restrict marginal consistent, rest]
    simp only [map_add, map_nsmul, nsmul_add, smul_smul, pow_succ', add_assoc]

/-- Global field measures satisfying the conditional row identities
cannot coexist with a normalized row certificate. The matrix can depend
on the genuine quotient solution q in every entry. -/
theorem weightedRowContradiction {K Q R I : Type*} [Field K]
    [Fintype Q] [Fintype R] [Fintype I]
    (y : R → Q → K) (matrix : R → I → Q → K) (rhs : R → Q → K)
    (μ : Q → K) (fiberMass : I → Q → K)
    (mass : ∑ q, μ q = 1)
    (left : ∀ q i, ∑ j, y j q * matrix j i q = 0)
    (unit : ∀ q, ∑ j, y j q * rhs j q = 1)
    (tested : ∀ j, ∑ q, y j q * (∑ i, matrix j i q * fiberMass i q) =
      ∑ q, y j q * (rhs j q * μ q)) : False := by
  classical
  have vanishes (q : Q) : ∑ j, y j q * (∑ i, matrix j i q * fiberMass i q) = 0 := by
    calc
      _ = ∑ j, ∑ i, (y j q * matrix j i q) * fiberMass i q := by
        simp [Finset.mul_sum, mul_assoc]
      _ = ∑ i, (∑ j, y j q * matrix j i q) * fiberMass i q := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp [left]
  have remains (q : Q) : ∑ j, y j q * (rhs j q * μ q) = μ q := by
    simpa [Finset.sum_mul, mul_assoc] using congrArg (fun a : K => a * μ q) (unit q)
  apply zero_ne_one (α := K)
  calc
    0 = ∑ q, ∑ j, y j q * (∑ i, matrix j i q * fiberMass i q) := by simp [vanishes]
    _ = ∑ j, ∑ q, y j q * (∑ i, matrix j i q * fiberMass i q) := Finset.sum_comm
    _ = ∑ j, ∑ q, y j q * (rhs j q * μ q) := Finset.sum_congr rfl (fun j _ => tested j)
    _ = ∑ q, ∑ j, y j q * (rhs j q * μ q) := Finset.sum_comm
    _ = 1 := by simpa only [remains] using mass

#print axioms liftPrimePowers
#print axioms weightedRowContradiction

end CohMomentLifting
