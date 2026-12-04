import GroupInterface
import CosetAll.Completeness

/-! Central lifting with the finite-group proof term from the same Lean environment. -/
namespace Question13
open Coh Central Central.Encoding

/-- A uniform group width for order bound `N` and scope bound `r`, obtained
from the finite-group decision theorem. -/
noncomputable def finiteGroupWidth (N r : ℕ) (hr : 1 ≤ r) : ℕ :=
  (GroupInterface.groupWidth_of_decides CosetCSP.AllGroups.decides N r hr).choose

theorem finiteGroupWidth_spec (N r : ℕ) (hr : 1 ≤ r) :
    r ≤ finiteGroupWidth N r hr ∧ GroupWidth N r (finiteGroupWidth N r hr) :=
  (GroupInterface.groupWidth_of_decides CosetCSP.AllGroups.decides N r hr).choose_spec

/-- Theorem 2.2. The width for the finite-group calculation is fixed before
the choice of input. The quotient test is the hypothesis of central lifting. -/
theorem centralLifting_linked {X : Type} {A : X → Type} [Finite X] [∀ x, Finite (A x)]
    [DecidableEq X] (P : Instance X A) (alg : ∀ x, Algebra (A x))
    (hc : Compatible P alg) {n r kQ : ℕ} (hr : 1 ≤ r)
    (hn : ∀ x, Nat.card (A x) ≤ n) (arity : P.Arity r)
    (quotientSolver : ∀ (T : Finset X) (_ : T.card ≤ r) (u : Local (QuotDom alg) T),
      accepts ((quotient P alg).pin T u) kQ → ((quotient P alg).pin T u).Sol.Nonempty) :
    accepts P (max (kQ + r) (finiteGroupWidth n.factorial r hr)) ↔ P.Sol.Nonempty :=
  centralLifting P alg hc hr hn arity quotientSolver (finiteGroupWidth_spec n.factorial r hr).2

end Question13
