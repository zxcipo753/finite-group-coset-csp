import Mathlib.Order.Atoms

/- The missing lattice step for a named abelian atom. The prohibition below is
   supplied by Kearnes–Kiss, Theorem 5.1(3); it is an explicit hypothesis. -/
namespace NoncentralAtom

/-- For an atom, an omitted congruence intersects it trivially. -/
theorem meet_eq_bot {L : Type*} [Lattice L] [OrderBot L] {θ d : L}
    (atom : IsAtom θ) (avoids : ¬ θ ≤ d) : θ ⊓ d = ⊥ := by
  rcases atom.le_iff.mp (inf_le_left : θ ⊓ d ≤ θ) with h | h
  · exact h
  · exact (avoids (h.symm.le.trans inf_le_right)).elim

/-- The join of an abelian atom with a meet-irreducible which omits it is
   the unique cover. The lattice need not be modular. -/
theorem join_eq_cover {L : Type*} [Lattice L] [OrderBot L] {θ δ up : L}
    (atom : IsAtom θ) (avoids : ¬ θ ≤ δ)
    (above : δ < up) (least : ∀ t, δ < t → up ≤ t)
    (noPentagon : ∀ (d u : L), ⊥ < d → d < u → u < d ⊔ θ → θ ⊓ u = ⊥ → False) :
    δ ⊔ θ = up := by
  have ltJoin : δ < δ ⊔ θ := lt_of_le_of_ne le_sup_left fun heq =>
    avoids (heq.symm ▸ (le_sup_right : θ ≤ δ ⊔ θ))
  have hle := least _ ltJoin
  by_contra hne
  have hstrict : up < δ ⊔ θ := lt_of_le_of_ne hle (Ne.symm hne)
  have omitUp : ¬ θ ≤ up := fun h => (not_le_of_gt hstrict) (sup_le above.le h)
  by_cases hd : δ = ⊥
  · have hu : up < θ := by simpa [hd] using hstrict
    have hup := atom.lt_iff.mp hu
    simp [hd, hup] at above
  · exact noPentagon δ up (bot_lt_iff_ne_bot.mpr hd) above hstrict (meet_eq_bot atom omitUp)

/-- The two second-row entries of a θ-matrix remain θ-related by
   compatibility. Centrality modulo a disjoint relation therefore gives actual
   equality whenever the first row is equal. Matrices can index every term
   and all choices of its arguments. -/
theorem centrality_of_disjoint {A M : Type*} (θ δ : A → A → Prop)
    (reflδ : ∀ a, δ a a) (meetZero : ∀ x y, θ x y → δ x y → x = y)
    (t₁ t₂ b₁ b₂ : M → A)
    (compat : ∀ m, θ (b₁ m) (b₂ m))
    (centralMod : ∀ m, δ (t₁ m) (t₂ m) → δ (b₁ m) (b₂ m)) :
    ∀ m, t₁ m = t₂ m → b₁ m = b₂ m := by
  intro m ht
  exact meetZero _ _ (compat m) (centralMod m (ht ▸ reflδ _))

#print axioms join_eq_cover
#print axioms centrality_of_disjoint

end NoncentralAtom
