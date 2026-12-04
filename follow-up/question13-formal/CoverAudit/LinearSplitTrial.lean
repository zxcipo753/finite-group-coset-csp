import CoverAudit.LinearBlockProjection
import CoverAudit.ScoredOccurrence
import CoverAudit.PrimeTrials

/-! A critical linear occurrence is split at one coordinate. Restricting
the other copy keeps every original row, and the fourth-corner rule
closes the split when both values have the same fork class. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace TreeReduction
noncomputable section
variable {X E : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

abbrev Inside (U : Restriction D) (f : Assign D) := ∀ x, f x ∈ U x
abbrev ClosedBox (w : Operation D (Fin s)) (U : Restriction D) :=
  ∀ x a, (∀ j, a j ∈ U x) → w x a ∈ U x

structure AbsorbingStep (w : Operation D (Fin s)) (U V : Restriction D) : Prop where
  le : V ≤ U
  closed : ClosedBox w V
  term : ∃ m, ∃ t : WTerm s (Fin m), ∀ x, UnaryAbsorbs (w x) t (V x) (U x)

theorem AbsorbingStep.ofSorts [Finite X] {U V : Restriction D} (inc : V ≤ U)
    (big : ClosedBox w U) (small : ClosedBox w V)
    (each : ∀ x, ∃ m, ∃ t : WTerm s (Fin m), UnaryAbsorbs (w x) t (V x) (U x)) :
    AbsorbingStep w U V := ⟨inc,small,commonAbsorber small big each⟩

/-- Project actual witnesses after one absorbing step on their selected
assignment. The remaining data are kept together in the relation R. -/
theorem AbsorbingStep.projectAt {U V : Restriction D} (step : AbsorbingStep w U V)
    (op : (Fin s → E) → E) (R : Set E) (closed : ∀ v, (∀ j, v j ∈ R) → op v ∈ R)
    (pick : E → Assign D) (natural : ∀ v x, pick (op v) x = w x (fun j => pick (v j) x))
    {z : X} (L : DifferenceLayer (w z)) (hw : WNU (w z)) (sp : Special.IsSpecial (w z))
    (port : E → D z) (portMap : ∀ v, port (op v) = w z (fun j => port (v j)))
    {g : E} (good : g ∈ R) (inside : Inside U (pick g))
    (other : ∃ e ∈ R, Inside V (pick e) ∧ L.upper.r (port g) (port e)) :
    ∃ e ∈ R, Inside V (pick e) ∧ L.lower.r (port e) (port g) := by
  let box (W : Restriction D) : Set E := {e | e ∈ R ∧ Inside W (pick e)}
  obtain ⟨m,t,absorb⟩ := step.term
  have sub : box V ⊆ box U := fun e he => ⟨he.1,fun x => step.le x (he.2 x)⟩
  have stable (a : Fin s → E) (h : ∀ j, a j ∈ box V) : op a ∈ box V := by
    refine ⟨closed a (fun j => (h j).1),fun x => ?_⟩
    rw [natural]
    exact step.closed x _ (fun j => (h j).2 x)
  have absorbBox : UnaryAbsorbs op t (box V) (box U) := by
    intro a large j small
    refine ⟨evalClosed t closed (fun k => (large k).1),fun x => ?_⟩
    rw [evalMap (fun e => pick e x) (fun v => natural v x) t a]
    exact absorb x _ (fun k => (large k).2 x) j (fun k ne => (small k ne).2 x)
  obtain ⟨b,hb,eq⟩ := L.project hw sp port portMap sub stable t absorbBox
    (show g ∈ box U from ⟨good,inside⟩) (by
      obtain ⟨e,h,short,rel⟩ := other
      exact ⟨e,⟨h,short⟩,rel⟩)
  exact ⟨b,hb.1,hb.2,eq⟩

variable (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)]

def SplitAt (f : Assign D) (b : D i.val) : Prop :=
  (∀ d, d ≠ c → proj (P.scope d) f ∈ P.rel d) ∧ Function.update (proj (P.scope c) f) i b ∈ P.rel c

def blend {I : Type} (op : Operation D I) (a : I → Assign D) : Assign D :=
  fun x => op x (fun j => a j x)

theorem splitMix {I : Type} (op : Operation D I) (poly : Preserves P op)
    (a : I → Assign D) (b : I → D i.val) (h : ∀ j, SplitAt c i (a j) (b j)) :
    SplitAt c i (blend op a) (op i.val b) := by
  refine ⟨fun d ne => poly d (fun j => proj _ (a j)) (fun j => (h j).1 d ne),?_⟩
  let rows (j : I) := Function.update (proj (P.scope c) (a j)) i (b j)
  have eq : onScope op rows = Function.update (proj (P.scope c) (blend op a)) i (op i.val b) := by
    funext k
    by_cases e : k = i
    · subst k; simp [onScope,rows]
    · simp [onScope,rows,Function.update_of_ne e,blend,proj]
  exact eq ▸ poly c rows (fun j => (h j).2)

variable (L : DifferenceLayer (w i.val))

private theorem putValue (rect : Rectangular (P.rel c) i)
    (fork : ∀ a b, L.lower.r a b → Fork (P.rel c) i a b)
    {t : Local D (P.scope c)} (row : t ∈ P.rel c) {b : D i.val} (change : L.lower.r (t i) b) :
    Function.update t i b ∈ P.rel c := by
  obtain ⟨u,hu,v,hv,ue,ve,away⟩ := fork _ _ change
  exact ve ▸ rect t row u hu v hv ue.symm away

theorem makeSplit (rect : Rectangular (P.rel c) i) (fork : ∀ a b, L.lower.r a b → Fork (P.rel c) i a b)
    {g : Assign D} (sol : g ∈ P.Sol) {b : D i.val} (eq : L.lower.r (g i.val) b) :
    SplitAt c i g b := ⟨fun d _ => sol d,putValue c i L rect fork (sol c) eq⟩

theorem closeSplit (rect : Rectangular (P.rel c) i) (fork : ∀ a b, L.lower.r a b → Fork (P.rel c) i a b)
    {g : Assign D} {b : D i.val} (split : SplitAt c i g b) (eq : L.lower.r (g i.val) b) : g ∈ P.Sol := by
  intro d
  by_cases same : d = c
  · subst d
    have back := putValue c i L rect fork split.2 (b := g i.val) (by
      rw [Function.update_self]; exact L.lower.symm eq)
    simpa [Function.update_idem,proj] using back
  · exact split.1 d same

/-- Fix the replacement value b. A large solution in its fork class and
a small split witness in its upper class give a real small solution
which stays in the original fork class of b. -/
theorem fixedRepair (hw : WNU (w i.val)) (sp : Special.IsSpecial (w i.val)) (poly : Preserves P w)
    (rect : Rectangular (P.rel c) i) (fork : ∀ a b, L.lower.r a b → Fork (P.rel c) i a b)
    {U V : Restriction D} (step : AbsorbingStep w U V) {b : D i.val}
    {g f : Assign D} (sol : g ∈ P.Sol) (big : Inside U g) (aligned : L.lower.r (g i.val) b)
    (relaxed : SplitAt c i f b) (inside : Inside V f) (block : L.upper.r (f i.val) b) :
    ∃ h ∈ P.Sol, Inside V h ∧ L.lower.r (h i.val) b := by
  let R : Set (Assign D) := {a | SplitAt c i a b}
  have stable (a : Fin s → Assign D) (ha : ∀ j, a j ∈ R) : blend w a ∈ R := by
    change SplitAt c i (blend w a) b
    simpa only [hw.2.1] using splitMix c i w poly a (fun _ => b) ha
  obtain ⟨h,row,hV,eq⟩ := step.projectAt (blend w) R stable id (fun _ _ => rfl)
    L hw sp (fun a => a i.val) (fun _ => rfl) (makeSplit c i L rect fork sol aligned) big
    ⟨f,relaxed,inside,L.upper.trans (L.le aligned) (L.upper.symm block)⟩
  have same := L.lower.trans eq aligned
  exact ⟨h,closeSplit c i L rect fork row same,hV,same⟩

/-- The gap between the two occurrence values is in the upper class
automatically when the fork has a proper upper congruence. -/
theorem criticalSplit (poly : Preserves P w) (sd : ∀ b : D i.val, ∃ g ∈ P.Sol, g i.val = b)
    (fork : ∀ a b, Fork (P.rel c) i a b ↔ L.lower.r a b)
    (proper : ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b)
    {V : Restriction D} (critical : CriticalIn P w c V) :
    ∃ (f : Assign D) (b : D i.val), Inside V f ∧ SplitAt c i f b ∧ L.upper.r (f i.val) b := by
  let bigger : AnchorRelation L.lower := {
    rel := L.upper.r
    closed := fun _ _ h => L.upper.stable h
    saturated := fun edge left right => L.upper.trans (L.upper.symm (L.le left)) (L.upper.trans edge (L.le right))
    diagonal := L.upper.refl
    off := proper }
  obtain ⟨f,b,inside,others,row,common⟩ := commonCriticalSplit c i poly (fun a => by
    obtain ⟨g,h,e⟩ := sd a; exact ⟨proj _ g,h c,e⟩) fork critical
  exact ⟨f,b,inside,⟨others,row⟩,common bigger⟩

end
end Question13.Geometry.LinearDescent

