import CoverAudit.GeneralDividingFibre
import CoverAudit.TernaryCenterTerm

/-! In a minimal failed intersection, a central final cut can conflict
only with another central final cut. The two cuts may have different
strong predecessors. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A} {B U V C H : Set A}

structure CentralCut (w : (Fin s → A) → A) (U V : Set A) : Prop where
  le : V ⊆ U
  closed : Closed w V
  term : ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs w t V U
  separated : Separated w V U

theorem CentralCut.unary (c : CentralCut w U V) : UnaryStep w U V :=
  ⟨c.le,c.closed,Or.inr ⟨c.term,c.separated⟩⟩

theorem CentralCut.restrict (c : CentralCut w U V) (below : H ⊆ U) (closed : Closed w H) :
    CentralCut w H (V ∩ H) := by
  obtain ⟨m,t,ht⟩ := c.term
  refine ⟨Set.inter_subset_right,interClosed c.closed closed,⟨m,t,?_⟩,?_⟩
  · intro a ha j rest
    exact ⟨ht a (fun i => below (ha i)) j (fun i ne => (rest i ne).1),evalClosed t closed ha⟩
  · intro a ha missing
    obtain ⟨R,mix,cross,off⟩ := c.separated a (below ha) (fun hv => missing ⟨hv,ha⟩)
    exact ⟨R,mix,fun b hb => cross b hb.1,off⟩

theorem conflictingCutCentral [Finite A] (hw : WNU w) (sp : Special.IsSpecial w)
    (prior : Strong w B) (strong : Strong w H) (inc : H ⊆ B) (cut : StrongCut w B V)
    (central : CentralCut w H C) (nonempty : C.Nonempty) (hit : (V ∩ H).Nonempty)
    (miss : ∀ a ∈ C, a ∉ V) : CentralCut w B V := by
  have closed := strong.closed hw
  have tests := strongIntersections_of_divisor divisorIntersection
  have clash {S : Set A} (sub : S ⊆ H) (into : S ⊆ V) (small : Closed w S) (ne : S.Nonempty)
      (t : WTerm s (Fin 2)) (term : UnaryAbsorbs w t S H) : False := by
    obtain ⟨a,hs,hc⟩ := binaryMeetsCentral hw.2.1 closed small sub central.le ne nonempty central.separated t term
    exact miss a hc (into hs)
  cases cut with
  | unary _ _ step =>
    rcases step.kind with ⟨t,term⟩ | ⟨term,sep⟩
    · apply False.elim
      apply clash (S := V ∩ H) Set.inter_subset_right Set.inter_subset_left (interClosed step.closed closed) hit t
      intro a ha j rest
      exact ⟨term a (fun i => inc (ha i)) j (fun i ne => (rest i ne).1),evalClosed t closed ha⟩
    · exact ⟨step.le,step.closed,term,sep⟩
  | intermediate _ _ K live core into =>
    obtain ⟨t,term⟩ := (restrictCore core inc closed).binary
    exact False.elim (clash Set.inter_subset_right (Set.inter_subset_left.trans into)
      (interClosed core.closed closed) (tests.intermediate hw sp prior strong inc (hit.mono Set.inter_subset_right) core live) t term)
  | dividing _ _ δ d b eq =>
    have shape := tests.divisor hw sp prior strong inc (hit.mono Set.inter_subset_right) δ d
    have mapped := central.unary.image hw.2.1 (classMap δ) (classMap_op δ) closed
    have all := freeChain d.free shape (Relation.ReflTransGen.single mapped) (nonempty.image _)
    obtain ⟨a,hv,hh⟩ := hit
    obtain ⟨q,hq,comp⟩ := all.symm ▸ (show classMap δ a ∈ classMap δ '' H from ⟨a,hh,rfl⟩)
    rw [eq] at hv
    exact False.elim (miss q hq (eq ▸ ⟨inc (central.le hq),comp.trans hv.2⟩))

end
end Question13.Geometry.LinearDescent.Fibres

