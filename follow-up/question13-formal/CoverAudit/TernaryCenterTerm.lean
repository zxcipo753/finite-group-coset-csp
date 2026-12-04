import CoverAudit.EssentialCenterRelations

/-! A central subuniverse, given in the absorbing plus separating form,
has a ternary absorbing term. The term is uniform on the whole domain. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A} {C U : Set A}

theorem ternaryCenterTerm [Finite A] (hw : WNU w) (cu : Closed w U) (cc : Closed w C)
    (inc : C ⊆ U) (sep : Separated w C U)
    (absorbs : ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs w t C U) :
    ∃ t : WTerm s (Fin 3), UnaryAbsorbs w t C U := by
  classical
  let Test := {u : Fin 3 → A // (∀ j, u j ∈ U) ∧ ∃ k, ∀ j, j ≠ k → u j ∈ C}
  let _ := Fintype.ofFinite Test
  let works (t : WTerm s (Fin 3)) (u : Test) := t.eval w u.val ∈ C
  let bad (F : Finset Test) := ¬ ∃ t, ∀ u ∈ F, works t u
  by_contra none
  have initial : bad Finset.univ := by
    rintro ⟨t,all⟩
    exact none ⟨t,fun u hu k rest => all ⟨u,hu,k,rest⟩ (Finset.mem_univ _)⟩
  obtain ⟨F,minimal⟩ := exists_minimalFor_of_wellFoundedLT bad id ⟨Finset.univ,initial⟩
  have blocked : bad F := minimal.prop
  let pin (u : Test) := u.property.2.choose
  have arity : 3 ≤ F.card := by
    by_contra! small
    have spare : ∃ j : Fin 3, j ∉ F.image pin := by
      by_contra! all
      have le : (Finset.univ : Finset (Fin 3)).card ≤ (F.image pin).card :=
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
  let R : Set (↥F → A) := {f | ∃ t : WTerm s (Fin 3), ∀ i, t.eval w i.val.val = f i}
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
  obtain ⟨m,t,absorb⟩ := absorbs
  let equiv := Fintype.equivFin ↥F
  apply noLargeCenterPower hw cu cc inc sep t absorb (n := Fintype.card ↥F) (by simpa using arity)
  exact E.restrict cc equiv.symm.toEmbedding

end
end Question13.Geometry.LinearDescent.Fibres

