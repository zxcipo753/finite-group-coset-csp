import CoverAudit.UniformCoverCuts
import CoverAudit.DividingHistories

namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace
noncomputable section
variable {A : Type} {s : ℕ} {w : (Fin s → A) → A}

abbrev Shape {Q : Type} (U K : Set Q) := U.Subsingleton ∨ U = K

theorem interClosed {V W : Set A} (cv : Closed w V) (cw : Closed w W) : Closed w (V ∩ W) :=
  fun a h => ⟨cv a (fun i => (h i).1),cw a (fun i => (h i).2)⟩

/-- Follow a recorded strong chain with a fixed left restriction. At a
division only the active predecessor projection is used. Intermediate
cuts need a core point with an allowed label. -/
theorem coverSweep [Finite A] (hw : WNU w) (κ δ : Congruence w) {K : Set (Quotient δ.toSetoid)}
    (ck : Closed (classOperation δ) K) (fk : Free (classOperation δ) K)
    (F : Set A) (cf : Closed w F) (initial : SameClassCover κ δ F K)
    {H L} (p : History w H L) (refines : ∀ e ∈ L, κ.toSetoid ≤ e.γ.toSetoid)
    (shapes : ∀ e ∈ L, Shape (activeClasses δ e.γ (F ∩ e.domain) K) (classMap e.γ '' e.domain))
    (live : ∃ x ∈ F ∩ H, classMap δ x ∈ K)
    (cores : ∀ U : Set A, Strong w U → H ⊂ U → Relation.ReflTransGen (StrongCut w) U H →
      ∀ C : Set A, CommonCore w C U → C.Nonempty → ∃ x ∈ F ∩ C, classMap δ x ∈ K) :
    SameClassCover κ δ (F ∩ H) K := by
  induction p with
  | root => simpa using initial
  | @unary U V L p proper ne step ih =>
    have last : StrongCut w U V := .unary proper ne step
    have prev := ih refines shapes (by obtain ⟨x,h,q⟩ := live; exact ⟨x,⟨h.1,proper.le h.2⟩,q⟩)
      (fun M sm lt path => cores M sm (proper.trans lt) (path.tail last))
    exact unaryCover hw κ δ ck fk (interClosed cf (p.strong.closed hw))
      (filterIntersection (interClosed cf (p.strong.closed hw)) step) prev live
  | @intermediate U V L p proper cl C ne core into ih =>
    have last : StrongCut w U V := .intermediate proper cl C ne core into
    have seed := cores U p.strong proper (.single last) C core ne
    have prev := ih refines shapes (by obtain ⟨x,h,q⟩ := live; exact ⟨x,⟨h.1,proper.le h.2⟩,q⟩)
      (fun M sm lt path => cores M sm (proper.trans lt) (path.tail last))
    have small := unaryCover hw κ δ ck fk (interClosed cf (p.strong.closed hw))
      (filterIntersection (interClosed cf (p.strong.closed hw)) (coreUnary core)) prev seed
    exact small.mono (Set.inter_subset_inter_right _ into)
  | @dividing U L p γ d b proper ne ih =>
    let e : Site w := ⟨U,γ,b,d⟩
    have last : StrongCut w U (cutClass U γ b) := .dividing proper ne γ d b rfl
    have prev := ih (fun z m => refines z (List.mem_cons_of_mem _ m))
      (fun z m => shapes z (List.mem_cons_of_mem _ m))
      (by obtain ⟨x,h,q⟩ := live; exact ⟨x,⟨h.1,h.2.1⟩,q⟩)
      (fun M sm lt path => cores M sm (proper.trans lt) (path.tail last))
    obtain ⟨x,h,q⟩ := live
    have stay := dividingCover hw κ δ γ (refines e List.mem_cons_self) ck fk
      (interClosed cf (p.strong.closed hw)) d (shapes e List.mem_cons_self) prev b
      ⟨x,⟨⟨h.1,h.2.1⟩,q⟩,h.2.2⟩
    exact stay.mono (fun _ m => ⟨m.1.1,m.1.2,m.2⟩)

end
end Question13.Geometry.LinearDescent.Fibres

