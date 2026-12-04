import Pinning

namespace Question13.Coh
noncomputable section
variable {X : Type} {D E : X → Type} [DecidableEq X]

def Instance.image (P : Instance X D) (f : ∀ x, D x → E x) : Instance X E where
  C := P.C
  scope := P.scope
  rel c := point f '' P.rel c

theorem projectedPin {P : Instance X D} (f : ∀ x, D x → E x) {k l : ℕ}
    (F : Family P k) (T : Finset X) (bound : T.card + l ≤ k) (s : Local D T)
    (hs : s ∈ F.kept ⟨T,(Nat.le_add_right _ _).trans bound⟩) :
    accepts ((P.image f).pin T (point f s)) l := by
  let G := F.slice T bound s hs
  apply (accepts_iff _ _).mpr
  refine ⟨G.push _ (fun _ => point f) (fun _ _ _ _ => rfl) ?_⟩
  rintro U t ht (c | i) h
  · exact ⟨_,G.legal U t ht (.inl c) h,rfl⟩
  · exact congrArg (f i.1) (G.legal U t ht (.inr i) h)

/-- A quotient decision procedure with singleton pins supplies a genuine
quotient solution through the projection of each surviving joint pin. -/
theorem trueProjection {P : Instance X D} (f : ∀ x, D x → E x) {k l r : ℕ}
    (solver : ∀ (T : Finset X) (_ : T.card ≤ r) (s : Local E T),
      accepts ((P.image f).pin T s) l → ((P.image f).pin T s).Sol.Nonempty)
    (F : Family P k) (T : Finset X) (hT : T.card ≤ r) (bound : T.card + l ≤ k)
    (s : Local D T) (hs : s ∈ F.kept ⟨T,(Nat.le_add_right _ _).trans bound⟩) :
    ∃ q ∈ (P.image f).Sol, proj T q = point f s := by
  obtain ⟨q,hq⟩ := solver T hT _ (projectedPin f F T bound s hs)
  exact ⟨q,(Instance.sol_pin.mp hq).1,(Instance.sol_pin.mp hq).2⟩
end
end Question13.Coh
