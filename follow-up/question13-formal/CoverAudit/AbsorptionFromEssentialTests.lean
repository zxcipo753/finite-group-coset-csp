import CoverAudit.EssentialCenterRelations

/-! A failed uniform absorbing term produces an essential relation of the
same arity on the original domain. The proof uses all assignments with
at most one exception, then a minimal set of those tests. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section

theorem absorbingOfNoEssential {A : Type} [Finite A] {s n : ℕ} {w : (Fin s → A) → A}
    {C U : Set A} (cu : Closed w U) (cc : Closed w C)
    (no : ¬ Nonempty (EssentialPower w C U (Fin n))) :
    ∃ t : WTerm s (Fin n), UnaryAbsorbs w t C U := by
  classical
  let Test := {u : Fin n → A // (∀ j, u j ∈ U) ∧ ∃ k, ∀ j, j ≠ k → u j ∈ C}
  let _ := Fintype.ofFinite Test
  let works (t : WTerm s (Fin n)) (u : Test) := t.eval w u.val ∈ C
  let bad (F : Finset Test) := ¬ ∃ t, ∀ u ∈ F, works t u
  by_contra none
  have initial : bad Finset.univ := by
    rintro ⟨t,all⟩
    exact none ⟨t,fun u hu k rest => all ⟨u,hu,k,rest⟩ (Finset.mem_univ _)⟩
  obtain ⟨F,minimal⟩ := exists_minimalFor_of_wellFoundedLT bad id ⟨Finset.univ,initial⟩
  have blocked : bad F := minimal.prop
  let pin (u : Test) := u.property.2.choose
  have arity : n ≤ F.card := by
    by_contra! small
    have spare : ∃ j : Fin n, j ∉ F.image pin := by
      by_contra! all
      have le : (Finset.univ : Finset (Fin n)).card ≤ (F.image pin).card :=
        Finset.card_le_card (fun j _ => all j)
      have bound := Finset.card_image_le (f := pin) (s := F)
      simp at le
      omega
    obtain ⟨j,free⟩ := spare
    apply blocked
    exact ⟨.var j,fun u hu => u.property.2.choose_spec j (fun eq => free (eq ▸ Finset.mem_image_of_mem pin hu))⟩
  have useful (i : ↥F) : ¬ bad (F.erase i.val) := by
    intro h
    have within : id F ≤ id (F.erase i.val) := minimal.le_of_le h (Finset.erase_subset _ _)
    exact Finset.notMem_erase i.val F (within i.property)
  let R : Set (↥F → A) := {f | ∃ t : WTerm s (Fin n), ∀ i, t.eval w i.val.val = f i}
  have clR : Closed (powerOp w) R := by
    intro a h
    choose t ht using h
    exact ⟨.node t,fun i => congrArg w (funext fun j => ht j i)⟩
  let E : EssentialPower w C U ↥F := {
    rows := R
    closed := clR
    bounded := fun _ ⟨t,eq⟩ i => eq i ▸ evalClosed t cu i.val.property.1
    avoids := by
      rintro f ⟨t,eq⟩ good
      apply blocked
      refine ⟨t,fun u hu => ?_⟩
      change t.eval w u.val ∈ C
      rw [show t.eval w u.val = f ⟨u,hu⟩ from eq ⟨u,hu⟩]
      exact good ⟨u,hu⟩
    privateRow := by
      intro i
      have ok : ∃ t, ∀ u ∈ F.erase i.val, works t u := Classical.not_not.mp (useful i)
      obtain ⟨t,good⟩ := ok
      exact ⟨fun j => t.eval w j.val.val,⟨t,fun _ => rfl⟩,fun j ne => good j.val
        (Finset.mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),j.property⟩)⟩ }
  have enough : Fintype.card (Fin n) ≤ Fintype.card ↥F := by simpa using arity
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  exact no (E.restrict cc e)

end
end Question13.Geometry.LinearDescent.Fibres
