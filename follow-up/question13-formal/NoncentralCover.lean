import QuotientSupport
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Setoid.Basic

/-! The finite-arity term-matrix argument for a noncentral monolith, and
the transfer of a missing value from a folded cover to an actual quotient
pin. The existence of the cover is a distinct structural assertion. -/
namespace Question13.Descent
open Coh
noncomputable section

structure Congruence {A : Type} {s : ℕ} (w : (Fin s → A) → A) extends Setoid A where
  stable : ∀ {a b : Fin s → A}, (∀ i, r (a i) (b i)) → r (w a) (w b)

inductive Square {A : Type} {s : ℕ} (w : (Fin s → A) → A) (θ : Setoid A) :
    A → A → A → A → Prop
  | row (a c : A) : Square w θ a a c c
  | col {a b : A} : θ.r a b → Square w θ a b a b
  | op {a b c d : Fin s → A} : (∀ i, Square w θ (a i) (b i) (c i) (d i)) →
      Square w θ (w a) (w b) (w c) (w d)

def CentralMod {A : Type} {s : ℕ} (w : (Fin s → A) → A) (θ δ : Setoid A) : Prop :=
  ∀ {a b c d}, Square w θ a b c d → δ.r a b → δ.r c d

private theorem widen {A : Type} {s : ℕ} {w : (Fin s → A) → A} {θ ν : Setoid A}
    (h : θ ≤ ν) {a b c d : A} (sq : Square w θ a b c d) : Square w ν a b c d := by
  induction sq with
  | row => exact Square.row _ _
  | col h' => exact Square.col (h h')
  | op _ ih => exact Square.op ih

structure Monolith {A : Type} {s : ℕ} {w : (Fin s → A) → A} (θ : Congruence w) : Prop where
  nonzero : θ.toSetoid ≠ ⊥
  least : ∀ δ : Congruence w, δ.toSetoid ≠ ⊥ → θ.toSetoid ≤ δ.toSetoid

theorem noncentralMonolith {A : Type} {s : ℕ} {w : (Fin s → A) → A}
    (θ δ successor : Congruence w) (mono : Monolith θ)
    (nc : ¬ CentralMod w θ.toSetoid ⊥) (step : δ.toSetoid < successor.toSetoid)
    (coverCentral : CentralMod w successor.toSetoid δ.toSetoid) :
    θ.toSetoid ≤ δ.toSetoid := by
  by_cases e : δ.toSetoid = ⊥
  · have hn : successor.toSetoid ≠ ⊥ := by rw [e] at step; exact ne_of_gt step
    have incl := mono.least successor hn
    rw [e] at coverCentral
    exact (nc (fun sq h => coverCentral (widen incl sq) h)).elim
  · exact mono.least δ e

/-- Saturation by single-coordinate changes implies saturation of the whole
tuple, including when distinct children have the same parent. -/
theorem saturate {I : Type} [Fintype I] [DecidableEq I] {D : I → Type} (a b : (i : I) → D i)
    (R : Set ((i : I) → D i)) (θ : (i : I) → Setoid (D i)) (ha : a ∈ R)
    (rel : ∀ i, (θ i).r (a i) (b i))
    (one : ∀ (v : (i : I) → D i), v ∈ R → ∀ i u, (θ i).r (v i) u →
      Function.update v i u ∈ R) : b ∈ R := by
  classical
  let t (S : Finset I) (i : I) := if i ∈ S then b i else a i
  have all (S : Finset I) : t S ∈ R := by
    induction S using Finset.induction_on with
    | empty => simpa [t] using ha
    | @insert i S hi ih =>
      have e : t (insert i S) = Function.update (t S) i (b i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [t]
        · simp [t,h,Function.update_of_ne]
      rw [e]
      exact one (t S) ih i _ (by simpa [t,hi] using rel i)
  simpa [t] using all Finset.univ

variable {X Y : Type} {D : X → Type} (P : Instance X D) (p : Y → X)
variable (J : Instance Y (fun y => D (p y))) (θ : ∀ x, Setoid (D x))
abbrev π (x : X) : D x → Quotient (θ x) := Quotient.mk _

/-- A child atom either accepts every consistent assignment on its parents
(in particular, every constant diagonal for a single parent), or is a
consequence of an original atom and is saturated in the selected congruences.
The map on occurrences only has to respect parents. -/
def Folded : Prop := ∀ c : J.C,
  (∀ a : (x : X) → D x, proj (J.scope c) (fun y => a (p y)) ∈ J.rel c) ∨
  ∃ orig : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope orig,
    (∀ t ∈ P.rel orig, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c) ∧
    (∀ (a b : Local (fun y => D (p y)) (J.scope c)), a ∈ J.rel c →
      (∀ i, (θ (p i.1)).r (a i) (b i)) → b ∈ J.rel c)

theorem liftFolded (folded : Folded P p J θ) (q : ∀ x, Quotient (θ x))
    (sol : q ∈ (P.image (π θ)).Sol) (a : ∀ x, D x) (rep : ∀ x, π θ x (a x) = q x) :
    (fun y => a (p y)) ∈ J.Sol := by
  intro c
  rcases folded c with diag | ⟨d,inc,weak,sat⟩
  · exact diag a
  · obtain ⟨t,ht,eq⟩ := sol d
    apply sat _ _ (weak t ht)
    intro i
    exact Quotient.exact ((congrFun eq ⟨p i.1,inc i⟩).trans (rep (p i.1)).symm)

theorem missingLabel (folded : Folded P p J θ) (y : Y) (a : D (p y))
    (missing : ∀ t ∈ J.Sol, t y ≠ a) :
    ∀ q ∈ (P.image (π θ)).Sol, q (p y) ≠ π θ (p y) a := by
  classical
  intro q hq h
  let b := Function.update (fun x => (q x).out) (p y) a
  have hrep (x : X) : π θ x (b x) = q x := by
    by_cases e : x = p y
    · subst x; simpa [b] using h.symm
    · simp [b,Function.update_of_ne e,π]
  exact missing _ (liftFolded P p J θ folded q hq b hrep) (Function.update_self _ _ _)

theorem missingPin [DecidableEq X] (folded : Folded P p J θ) (y : Y) (a : D (p y))
    (missing : ∀ t ∈ J.Sol, t y ≠ a) {k l : ℕ} (bound : 1 + l ≤ k)
    (F : Family P k) (s : Local D {p y}) (at_y : s ⟨p y,Finset.mem_singleton_self _⟩ = a)
    (hs : s ∈ F.kept ⟨{p y},by simp; omega⟩) :
    accepts ((P.image (π θ)).pin {p y} (point (π θ) s)) l ∧
      ¬ ((P.image (π θ)).pin {p y} (point (π θ) s)).Sol.Nonempty := by
  refine ⟨projectedPin _ F _ (by simpa using bound) s hs,?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨ok,eq⟩ := Instance.sol_pin.mp hq
  apply missingLabel P p J θ folded y a missing q ok
  exact (congrFun eq ⟨p y,Finset.mem_singleton_self _⟩).trans (congrArg (π θ (p y)) at_y)
end
end Question13.Descent
