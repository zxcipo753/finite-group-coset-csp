import Std

/- The quotient by a normalized fibre direction is an abelian group.
The coefficient identities below use no invertibility assumption on 2 or 3. -/
namespace CohRowCancellation

open Lean.Grind

/-- Eliminate the unobserved common output of the ternary and
quaternary minors. The equation holds in groups with torsion. -/
theorem threeFourCancellation {G : Type} [IntModule G]
    (delta h t₃ t₄ : G)
    (fromThree : delta + t₃ = h + h + h)
    (fromFour : delta + t₄ = h + h + h + h) :
    delta = (t₄ + t₄ + t₄) - (t₃ + t₃ + t₃ + t₃) := by
  grind

/-- The seven terms lie above the same quotient tuple. Their linear
contributions in each arity sum to the difference between the two input
classes. Their twists determine the target class of the transported tuple. -/
theorem transportFromSevenMinors {G : Type} [IntModule G]
    (src dst out a₁ a₂ a₃ b₁ b₂ b₃ b₄ t₁ t₂ t₃ u₁ u₂ u₃ u₄ : G)
    (sumThree : a₁ + a₂ + a₃ = dst - src)
    (sumFour : b₁ + b₂ + b₃ + b₄ = dst - src)
    (m₁ : src + a₁ + t₁ = out) (m₂ : src + a₂ + t₂ = out)
    (m₃ : src + a₃ + t₃ = out) (n₁ : src + b₁ + u₁ = out)
    (n₂ : src + b₂ + u₂ = out) (n₃ : src + b₃ + u₃ = out)
    (n₄ : src + b₄ + u₄ = out) :
    let ternary := t₁ + t₂ + t₃
    let quaternary := u₁ + u₂ + u₃ + u₄
    src + ((quaternary + quaternary + quaternary) -
      (ternary + ternary + ternary + ternary)) = dst := by
  dsimp
  grind

#print axioms threeFourCancellation
#print axioms transportFromSevenMinors

end CohRowCancellation
