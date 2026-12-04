import CentralStep
import RelationalQuestion
import Mathlib.Data.Finite.Card

/-! The finite-term interface needed to use the cardinal induction on the
terminal Mal'tsev quotient catalogue. The same word and arity must work on
all small sorts, before the finite input is chosen. -/
namespace Question13.Induction
open Coh Central Retraction Relational
noncomputable section

def Width (n s r k : ℕ) : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    (P : Instance X D) (w : Operation D (Fin s)), (∀ x, Nat.card (D x) ≤ n) →
    (∀ x, WNU (w x)) → Preserves P w → P.Arity r → accepts P k → P.Sol.Nonempty

def CommonTerm (n : ℕ) (s : ℕ) (t : Term (Fin s)) : Prop :=
  ∀ (A : Type) [Finite A] (m : A → A → A → A), Nat.card A ≤ n →
    (∀ a b, m a a b = b) → (∀ a b, m a b b = a) → WNU (t.eval m)

theorem termPreserves {X : Type} {D : X → Type} (P : Instance X D)
    (m : ∀ x, D x → D x → D x → D x)
    (h : ∀ c (a b e : Local D (P.scope c)), a ∈ P.rel c → b ∈ P.rel c → e ∈ P.rel c →
      P.rel c (fun i => m i.1 (a i) (b i) (e i))) {s : ℕ} (t : Term (Fin s)) :
    Preserves P (fun x => t.eval (m x)) := by
  intro c a ha
  induction t with
  | var j => exact ha j
  | node p q t hp hq ht => exact h c _ _ _ hp hq ht

theorem smaller_of_commonTerm {n s r k : ℕ} (t : Term (Fin s)) (term : CommonTerm n s t)
    (hyp : Width n s r k) : SmallerMalcev (n+1) r k := by
  classical
  intro X _ D _ P hn ar hm accepted
  obtain ⟨m,ml,mr,closed⟩ := hm
  exact hyp P (fun x => t.eval (m x)) (fun x => Nat.lt_succ_iff.mp (hn x))
    (fun x => term _ _ (Nat.lt_succ_iff.mp (hn x)) (ml x) (mr x))
    (termPreserves P m closed t) ar accepted

theorem size_one (s r : ℕ) : Width 1 s r (max 1 r) := by
  intro X _ _ D _ P _ size _ _ ar h
  letI (x : X) : Subsingleton (D x) := (Finite.card_le_one_iff_subsingleton.mp (size x))
  exact (subsingleton_decides P (le_max_left _ _) (fun c => (ar c).trans (le_max_right _ _))).mp h

/-- A quantified multisorted width theorem implies the original fixed-template statement. -/
theorem fixedTemplate (widths : ∀ n s r, ∃ k, Width n s r k) : Question13Statement := by
  apply of_uniform_width
  intro n s r
  obtain ⟨k,H⟩ := widths n s r
  exact ⟨k,fun P w size hw hf ar => H P (fun _ => w) (fun _ => size) (fun _ => hw) hf ar⟩
end
end Question13.Induction
