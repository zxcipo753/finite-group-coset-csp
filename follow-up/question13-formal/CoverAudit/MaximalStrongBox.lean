import CoverAudit.MixedDivisorConflicts

/-! Enlarge a failed box along the strong histories while preserving
failure on the same ambient relation. Every nontrivial final side then
has an individual repair in its immediate predecessor. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {I : Type} {D : I → Type} {s : ℕ} {w : Operation D (Fin s)}

structure LastBox (R : Set (Assign D)) (w : Operation D (Fin s)) (U V : Restriction D) where
  small : Restriction D
  prior : Restriction D
  contains : V ≤ small
  strong : ∀ i, Strong (w i) (prior i)
  step : ∀ i, small i ≠ Set.univ → StrongCut (w i) (prior i) (small i)
  idle : ∀ i, small i = Set.univ → prior i = small i
  marked : ∀ i, ¬ U i ⊆ small i → small i = V i ∧ prior i = U i
  dead : ¬ ∃ f ∈ R, ∀ i, f i ∈ small i
  repair : ∀ i, small i ≠ Set.univ → ∃ f ∈ R, f i ∈ prior i ∧ ∀ j, j ≠ i → f j ∈ small j

theorem maximalStrongBox [Finite I] [∀ i, Finite (D i)] (R : Set (Assign D)) (U V : Restriction D)
    (prior : ∀ i, Strong (w i) (U i)) (steps : ∀ i, V i = U i ∨ StrongCut (w i) (U i) (V i))
    (dead : ¬ ∃ f ∈ R, ∀ i, f i ∈ V i) : Nonempty (LastBox R w U V) := by
  classical
  let allowed (i : I) (S : Set (D i)) := (Strong (w i) S ∧ U i ⊆ S) ∨ (S = V i ∧ V i ⊂ U i)
  have cut (i) (lt : V i ⊂ U i) := (steps i).resolve_left (ne_of_lt lt)
  have le (i) : V i ⊆ U i := (steps i).elim Eq.le StrongCut.le
  have base (i) : allowed i (V i) := by
    by_cases eq : V i = U i
    · exact Or.inl ⟨eq ▸ prior i,eq.ge⟩
    · exact Or.inr ⟨rfl,(le i).ssubset_of_ne eq⟩
  let bad : Set (Restriction D) := {W | (∀ i, allowed i (W i)) ∧ ¬ ∃ f ∈ R, ∀ i, f i ∈ W i}
  obtain ⟨W,⟨ok,absent⟩,maxW⟩ := Set.Finite.exists_maximalFor id bad (Set.toFinite _) ⟨V,base,dead⟩
  have last (i : I) : ∃ B, Strong (w i) B ∧ allowed i B ∧
      (W i = Set.univ → B = W i) ∧ (W i ≠ Set.univ → StrongCut (w i) B (W i)) ∧
      (¬ U i ⊆ W i → W i = V i ∧ B = U i) := by
    by_cases up : U i ⊆ W i
    · have p : Strong (w i) (W i) := (ok i).elim And.left
        (fun ⟨e,small⟩ => (small.not_ge (e ▸ up)).elim)
      by_cases full : W i = Set.univ
      · exact ⟨W i,p,ok i,fun _ => rfl,fun h => (h full).elim,fun h => (h up).elim⟩
      have predecessor {S : Set (D i)} (h : Strong (w i) S) (ne : S ≠ Set.univ) :
          ∃ B, Strong (w i) B ∧ StrongCut (w i) B S := by
        cases h with
        | refl => exact (ne rfl).elim
        | tail path last => exact ⟨_,path,last⟩
      obtain ⟨B,strong,last⟩ := predecessor p full
      exact ⟨B,strong,Or.inl ⟨strong,up.trans last.le⟩,fun h => (full h).elim,fun _ => last,fun h => (h up).elim⟩
    · obtain ⟨eq,lt⟩ := (ok i).resolve_left (fun h => up h.2)
      have nf : W i ≠ Set.univ := fun e => up (e ▸ Set.subset_univ _)
      exact ⟨U i,prior i,Or.inl ⟨prior i,Set.Subset.rfl⟩,fun e => (nf e).elim,
        fun _ => eq ▸ cut i lt,fun _ => ⟨eq,rfl⟩⟩
  choose B strong permit idle next marked using last
  refine ⟨⟨W,B,fun i => (ok i).elim (fun h => (le i).trans h.2) (fun h => h.1.ge),
    strong,next,idle,marked,absent,?_⟩⟩
  intro i active
  let W' := Function.update W i (B i)
  have larger : W ≤ W' := by
    intro j
    by_cases eq : j = i
    · subst j; simpa [W'] using (next i active).le
    · simp [W',eq]
  have feasible : ∃ f ∈ R, ∀ j, f j ∈ W' j := by
    by_contra none
    have fail : W' ∈ bad := by
      refine ⟨fun j => ?_,none⟩
      by_cases eq : j = i
      · subst j; simpa [W'] using permit i
      · simpa [W',eq] using ok j
    have back := maxW fail larger
    have strict : W i ⊂ B i := by cases next i active <;> assumption
    exact strict.not_ge (show B i ⊆ W i from by simpa [W'] using back i)
  obtain ⟨f,hf,each⟩ := feasible
  exact ⟨f,hf,by simpa [W'] using each i,fun j ne => by simpa [W',ne] using each j⟩

end
end Question13.Geometry.LinearDescent.Fibres
