import CoverAudit.MinimalCentralConflict
import CoverAudit.NestedBinaryDomain

/-! Pairwise feasibility of additional central cuts on arbitrary strong
predecessors implies their simultaneous feasibility. Pairwise tests take
place in the full ambient algebra. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {I A : Type} {s : ℕ} {w : (Fin s → A) → A}

theorem centralBoxIntersection [Finite A] [Finite I] (hw : WNU w) (sp : Special.IsSpecial w)
    (U V : I → Set A) (strong : ∀ i, Strong w (U i))
    (steps : ∀ i, V i = U i ∨ CentralCut w (U i) (V i)) (base : ∃ a, ∀ i, a ∈ U i)
    (pairs : ∀ i j, (V i ∩ V j).Nonempty) : ∃ a, ∀ i, a ∈ V i := by
  classical
  let _ := Fintype.ofFinite I
  let allowed (i : I) (B : Set A) := (Strong w B ∧ U i ⊆ B) ∨
    (B = V i ∧ V i ⊂ U i ∧ CentralCut w (U i) (V i))
  have inc (i : I) : V i ⊆ U i := (steps i).elim (fun h => h.le) (fun c => c.le)
  have keep (i) : allowed i (V i) := by
    by_cases eq : V i = U i
    · exact Or.inl ⟨eq ▸ strong i,eq.ge⟩
    · exact Or.inr ⟨rfl,(inc i).ssubset_of_ne eq,(steps i).resolve_left eq⟩
  have below {i B} (h : allowed i B) : V i ⊆ B :=
    h.elim (fun h => (inc i).trans h.2) (fun h => h.1.ge)
  let bad (W : I → Set A) := (∀ i, allowed i (W i)) ∧ ¬ ∃ a, ∀ i, a ∈ W i
  let size (W : I → Set A) := domainSize (fun i => (W i)ᶜ)
  by_contra no
  obtain ⟨W,minimal⟩ := exists_minimalFor_of_wellFoundedLT bad size ⟨V,keep,no⟩
  obtain ⟨permit,empty⟩ := minimal.prop
  have marked : ∃ i, ¬ U i ⊆ W i := by
    by_contra! all
    obtain ⟨a,ha⟩ := base
    exact empty ⟨a,fun i => all i (ha i)⟩
  obtain ⟨k,out⟩ := marked
  let J := {i : I // W i ≠ Set.univ}
  have active : W k ≠ Set.univ := fun eq => out (eq ▸ Set.subset_univ _)
  let z : J := ⟨k,active⟩
  have last (i : J) : ∃ B, Strong w B ∧ StrongCut w B (W i.val) ∧ allowed i B ∧
      (¬ U i ⊆ W i.val → CentralCut w B (W i.val)) := by
    rcases permit i with ⟨path,up⟩ | ⟨eq,proper,center⟩
    · have pred {F : Set A} (p : Strong w F) (off : F ≠ Set.univ) : ∃ B, Strong w B ∧ StrongCut w B F := by
        cases p with
        | refl => exact (off rfl).elim
        | tail prev c => exact ⟨_,prev,c⟩
      obtain ⟨B,prev,c⟩ := pred path i.property
      exact ⟨B,prev,c,Or.inl ⟨prev,up.trans c.le⟩,fun n => (n up).elim⟩
    · exact ⟨U i,strong i,eq ▸ StrongCut.unary proper ((pairs i i).mono Set.inter_subset_left) center.unary,
        Or.inl ⟨strong i,Set.Subset.rfl⟩,fun _ => eq ▸ center⟩
  choose B hs cut admissible central using last
  have priv (i : J) : ∃ a ∈ B i, ∀ j : J, j ≠ i → a ∈ W j.val := by
    let W' := Function.update W i.val (B i)
    have larger (j : I) : W j ⊆ W' j := by
      by_cases eq : j = i.val
      · simpa [W',eq] using (cut i).le
      · simp [W',eq]
    have atI : W i.val ⊂ W' i.val := by
      have h := cut i
      have proper : W i.val ⊂ B i := by cases h <;> assumption
      simpa [W'] using proper
    have lt : size W' < size W := strictSize (U := fun j => (W j)ᶜ) (V := fun j => (W' j)ᶜ)
      (fun j => compl_le_compl (larger j)) i.val (compl_lt_compl_iff_lt.mpr atI)
    have existsRow : ∃ a, ∀ j, a ∈ W' j := by
      by_contra none
      have failed : bad W' := by
        refine ⟨fun j => ?_,none⟩
        by_cases eq : j = i.val
        · simpa [W',eq] using admissible i
        · simpa [W',eq] using permit j
      exact (not_le.mpr lt) (minimal.le_of_le failed lt.le)
    obtain ⟨a,h⟩ := existsRow
    refine ⟨a,by simpa [W'] using h i.val,fun j ne => ?_⟩
    have eq : W' j.val = W j.val := Function.update_of_ne (fun e => ne (Subtype.ext e)) ..
    exact eq ▸ h j.val
  obtain ⟨a,hit⟩ := centralConflictPair hw sp B (fun i : J => W i.val) hs cut z (central z out) priv
    (fun i j => (pairs i j).mono (Set.inter_subset_inter (below (permit i)) (below (permit j))))
  refine empty ⟨a,fun i => ?_⟩
  by_cases eq : W i = Set.univ
  · exact eq ▸ trivial
  · exact hit ⟨i,eq⟩

end
end Question13.Geometry.LinearDescent.Fibres

