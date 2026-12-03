import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace MaltsevGrid

/-- Prefixes in a rectangle with two distinguished choices per input. -/
def prefixRow {n : ℕ} {A : Fin n → Type*} (lo hi : (t : Fin n) → A t)
    (j : Fin (n + 1)) (t : Fin n) : A t :=
  if t.val < j.val then lo t else hi t

/-- If a bounded output of a compatible relation recognizes exactly the
all-high grid point, any choices of outputs for the prefixRow inputs are distinct. -/
theorem prefix_injective {n : ℕ} {A : Fin n → Type*} {Y : Type*}
    (m : (t : Fin n) → A t → A t → A t → A t) (o : Y → Y → Y → Y)
    (left : ∀ t a b, m t a a b = b) (right : ∀ t a b, m t a b b = a)
    (outLeft : ∀ u v, o u u v = v)
    (lo hi : (t : Fin n) → A t) (R : ((t : Fin n) → A t) → Y → Prop)
    (closed : ∀ x y z u v w, R x u → R y v → R z w →
      R (fun t => m t (x t) (y t) (z t)) (o u v w))
    (good : Y → Prop) (base : Y) (hbase : R hi base) (accept : good base)
    (reject : ∀ x u, R x u → (∀ t, x t = lo t ∨ x t = hi t) →
      (∃ t, x t = lo t) → ¬ good u)
    (code : Fin (n + 1) → Y) (valid : ∀ j, R (prefixRow lo hi j) (code j)) :
    Function.Injective code := by
  have different (i j : Fin (n + 1)) (lt : i.val < j.val) : code i ≠ code j := by
    intro eqij
    let row := fun t => m t (prefixRow lo hi j t) (prefixRow lo hi i t) (hi t)
    have rr : R row base := by
      have hc := closed _ _ _ _ _ _ (valid j) (valid i) hbase
      rw [← eqij, outLeft] at hc
      exact hc
    have at_t (t : Fin n) :
        row t = if t.val < i.val then hi t else if t.val < j.val then lo t else hi t := by
      by_cases ti : t.val < i.val
      · have tj : t.val < j.val := lt_trans ti lt
        simp [row, prefixRow, ti, tj, left]
      · by_cases tj : t.val < j.val
        · simp [row, prefixRow, ti, tj, right]
        · simp [row, prefixRow, ti, tj, left]
    have grid : ∀ t, row t = lo t ∨ row t = hi t := by
      intro t
      rw [at_t]
      split_ifs <;> simp
    have bound := j.isLt
    let t : Fin n := ⟨i.val, by omega⟩
    have low : row t = lo t := by simpa [t, lt] using at_t t
    exact reject row base rr grid ⟨t, low⟩ accept
  intro i j eqij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (different i j h eqij).elim
  · exact Fin.ext h
  · exact (different j i h eqij.symm).elim

theorem output_card {n : ℕ} {Y : Type*} [Fintype Y] (code : Fin (n + 1) → Y)
    (inj : Function.Injective code) : n + 1 ≤ Fintype.card Y := by
  simpa using Fintype.card_le_of_injective code inj

#print axioms prefix_injective
#print axioms output_card

end MaltsevGrid
