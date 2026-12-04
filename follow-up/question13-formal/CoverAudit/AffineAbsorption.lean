import CoverAudit.CriticalAbsorption
import Mathlib.Algebra.BigOperators.Pi

/-! The affine side of the type interaction in Zhuk's reduction.
An idempotent additive operation has no nonempty proper absorbing subset.
This also applies to the projection of an absorbing restriction of a
subdirect relation, for any arity of the common absorption term. -/
namespace Question13.Descent.AbsorbingTrace
open scoped BigOperators
noncomputable section
variable {A G : Type} [AddCommGroup G] {m s : ℕ}

theorem affineAbsorberFull (f : (Fin m → G) →+ G) (idem : ∀ a, f (fun _ => a) = a)
    {C : Set G} (nonempty : C.Nonempty)
    (absorbs : ∀ u i, (∀ j, j ≠ i → u j ∈ C) → f u ∈ C) : C = Set.univ := by
  obtain ⟨c,hc⟩ := nonempty
  apply Set.eq_univ_of_forall
  intro g
  let h := g - c
  have step (i : Fin m) {a : G} (ha : a ∈ C) : a + f (Pi.single i h) ∈ C := by
    have ok := absorbs ((fun _ : Fin m => a) + Pi.single i h) i (fun j ne => by
      simpa [Pi.single_eq_of_ne ne] using ha)
    simpa only [map_add,idem] using ok
  have sums (U : Finset (Fin m)) : c + ∑ i ∈ U, f (Pi.single i h) ∈ C := by
    induction U using Finset.induction_on with
    | empty => simpa using hc
    | @insert i U outside ih =>
      simpa [Finset.sum_insert outside,add_comm,add_left_comm,add_assoc] using step i ih
  have total : ∑ i : Fin m, f (Pi.single i h) = h := by
    rw [← map_sum]
    apply Eq.trans _ (idem h)
    apply congrArg f
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have got := sums Finset.univ
  simpa [total,h] using got

/-- Projecting a nonempty absorbing restriction of a compatible relation
onto a subdirect affine coordinate leaves that coordinate unrestricted. -/
theorem affineImageOfAbsorbing (f : (Fin m → G) →+ G) (idem : ∀ a, f (fun _ => a) = a)
    (g : (Fin m → A) → A) (S : Set (A × G)) (C : Set A)
    (closed : ∀ a b, (∀ i, (a i,b i) ∈ S) → (g a,f b) ∈ S)
    (surjective : ∀ b, ∃ a, (a,b) ∈ S) (small : ∃ a ∈ C, ∃ b, (a,b) ∈ S)
    (absorbs : ∀ a i, (∀ j, j ≠ i → a j ∈ C) → g a ∈ C) :
    ∀ b, ∃ a ∈ C, (a,b) ∈ S := by
  classical
  let B : Set G := {b | ∃ a ∈ C, (a,b) ∈ S}
  obtain ⟨a,ha,b,p⟩ := small
  have eq : B = Set.univ := affineAbsorberFull f idem ⟨b,a,ha,p⟩ (by
    intro u i h
    choose v smallV row using fun j (ne : j ≠ i) => h j ne
    obtain ⟨z,hz⟩ := surjective (u i)
    let t (j : Fin m) := if h' : j = i then z else v j h'
    have rows (j : Fin m) : (t j,u j) ∈ S := by
      by_cases e : j = i
      · subst j; simpa [t] using hz
      · simpa [t,e] using row j e
    exact ⟨g t,absorbs t i (fun j ne => by simpa [t,ne] using smallV j ne),closed t u rows⟩)
  exact fun b => (Set.ext_iff.mp eq b).mpr trivial

/-- A term of a one-operation additive algebra is itself additive.
In particular the previous two lemmas apply to derived absorbers. -/
def termHom (w : (Fin s → G) →+ G) (t : WTerm s (Fin m)) : (Fin m → G) →+ G where
  toFun := t.eval w
  map_zero' := by
    induction t with
    | var => rfl
    | node a ih =>
      exact (congrArg w (funext ih)).trans w.map_zero
  map_add' u v := by
    induction t with
    | var => rfl
    | node a ih => exact (congrArg w (funext ih)).trans (w.map_add _ _)

end
end Question13.Descent.AbsorbingTrace
