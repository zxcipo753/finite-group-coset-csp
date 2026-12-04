import CoverAudit.ProjectedDivisorFamily
import CoverAudit.SingletonDivisorHistories

/-! Keep track of a common kernel while intersecting strong predecessors.
For two coordinate blocks, their kernels need agree only on the
coordinates of their own block. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A I : Type} {s : ℕ} {w : (Fin s → A) → A}

def KernelHistory (κ : Congruence w) (U : Set A) : Prop :=
  ∃ L, History w U L ∧ κ.toSetoid ≤ (historyCong L).toSetoid

theorem KernelHistory.strong {κ : Congruence w} {U : Set A} (h : KernelHistory κ U) : Strong w U :=
  h.choose_spec.1.strong

theorem KernelHistory.cut {κ δ : Congruence w} {U : Set A} (h : KernelHistory κ U) (d : Divides w U δ)
    (refines : κ.toSetoid ≤ δ.toSetoid) {a : A} (live : (cutClass U δ a).Nonempty) :
    KernelHistory κ (cutClass U δ a) := by
  classical
  by_cases same : cutClass U δ a = U
  · rw [same]; exact h
  obtain ⟨L,p,prior⟩ := h
  refine ⟨_,p.dividing δ d a (Set.inter_subset_left.ssubset_of_ne same) live,fun {x y} edge e mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact refines edge
  · exact prior edge e earlier

theorem KernelHistory.intersect [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    {κ : Congruence w} {B T : Set A} (left : KernelHistory κ B) (right : KernelHistory κ T)
    (live : (B ∩ T).Nonempty) : KernelHistory κ (B ∩ T) := by
  classical
  have walk {L V} (t : History w V L) : κ.toSetoid ≤ (historyCong L).toSetoid →
      (B ∩ V).Nonempty → KernelHistory κ (B ∩ V) := by
    induction t with
    | root => intro _ _; simpa using left
    | @unary U V L prev proper _ step ih =>
      intro ref ne
      have inc : B ∩ V ⊆ B ∩ U := Set.inter_subset_inter_right B proper.le
      obtain ⟨M,h,km⟩ := ih ref (ne.mono inc)
      by_cases same : B ∩ V = B ∩ U
      · exact same ▸ (show KernelHistory κ (B ∩ U) from ⟨M,h,km⟩)
      have cut := filterIntersection (B := B) (h.strong.closed hw) step
      exact ⟨M,h.unary (inc.ssubset_of_ne same) ne cut,km⟩
    | @intermediate U V L prev proper cl C cn core into ih =>
      intro ref ne
      have inc : B ∩ V ⊆ B ∩ U := Set.inter_subset_inter_right B proper.le
      obtain ⟨M,h,km⟩ := ih ref (ne.mono inc)
      by_cases same : B ∩ V = B ∩ U
      · exact same ▸ (show KernelHistory κ (B ∩ U) from ⟨M,h,km⟩)
      have hc := h.strong.closed hw
      have ct := (strongIntersections_of_divisor divisorIntersection).intermediate hw sp prev.strong h.strong
        Set.inter_subset_right (ne.mono inc) core cn
      exact ⟨M,h.intermediate (inc.ssubset_of_ne same)
        (fun a ha => ⟨left.strong.closed hw a (fun j => (ha j).1),cl a (fun j => (ha j).2)⟩)
        (C ∩ (B ∩ U)) ct (restrictCore core Set.inter_subset_right hc) (fun _ h => ⟨h.2.1,into h.1⟩),km⟩
    | @dividing U L prev δ d a _ _ ih =>
      intro ref ne
      have inc : B ∩ cutClass U δ a ⊆ B ∩ U := Set.inter_subset_inter_right B Set.inter_subset_left
      have ph := ih (fun {x y} edge e m => ref edge e (List.mem_cons_of_mem _ m)) (ne.mono inc)
      have div := dividesOnStrongSubset hw sp prev.strong ph.strong Set.inter_subset_right (ne.mono inc) d
      have eq : B ∩ cutClass U δ a = cutClass (B ∩ U) δ a := (Set.inter_assoc ..).symm
      exact eq ▸ ph.cut div (fun {x y} edge => ref edge _ (List.mem_cons_self ..)) (eq ▸ ne)
  obtain ⟨L,t,k⟩ := right
  exact walk t k live

theorem KernelHistory.finiteIntersection [Finite A] [Finite I] (hw : WNU w) (sp : Special.IsSpecial w)
    {κ : Congruence w} (D : I → Set A) (each : ∀ i, KernelHistory κ (D i)) (live : (⋂ i, D i).Nonempty) :
    KernelHistory κ (⋂ i, D i) := by
  classical
  let _ := Fintype.ofFinite I
  let U (S : Finset I) := {x | ∀ i ∈ S, x ∈ D i}
  obtain ⟨p,hp⟩ := live
  have all (S : Finset I) : KernelHistory κ (U S) := by
    induction S using Finset.induction_on with
    | empty =>
      have start : KernelHistory κ Set.univ := ⟨[],.root,by intro x y h e he; simp at he⟩
      simpa [U] using start
    | @insert i S _ ih =>
      have eq : U (insert i S) = D i ∩ U S := by ext x; simp [U]
      exact eq ▸ (each i).intersect hw sp ih
        ⟨p,Set.mem_iInter.mp hp i,fun j _ => Set.mem_iInter.mp hp j⟩
  simpa [U,Set.ofPred_forall] using all Finset.univ

end
end Question13.Geometry.LinearDescent.Fibres
