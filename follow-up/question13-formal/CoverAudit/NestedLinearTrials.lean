import CoverAudit.LinearSplitTrial

/-! Solution preservation for an arbitrary interleaving of absorbing
reductions and linear divisor classes, before one final absorbing cut.
In a divisor step the two witnesses move together. In an absorbing step
the replacement value stays fixed. -/
namespace Question13.Geometry.LinearDescent
open Coh Descent Relational AbsorbingTrace TreeReduction
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def fibre (W : Restriction D) (y : X) (δ : Congruence (w y)) (b : D y) : Restriction D :=
  fun x => {a | a ∈ W x ∧ ∀ e : x = y, δ.r (e ▸ a) b}

theorem insideFibre {W : Restriction D} {y : X} {δ : Congruence (w y)} {b : D y} {f : Assign D} :
    Inside (fibre W y δ b) f ↔ Inside W f ∧ δ.r (f y) b := by
  constructor
  · intro h; exact ⟨fun x => (h x).1,(h y).2 rfl⟩
  · rintro ⟨h,eq⟩ x; exact ⟨h x,fun e => by subst x; exact eq⟩

inductive Step (w : Operation D (Fin s)) : Restriction D → Restriction D → Prop where
  | absorb {W N} : AbsorbingStep w W N → Step w W N
  | divide (W : Restriction D) (y : X) (L : DifferenceLayer (w y)) (b : D y)
      (block : ∀ a ∈ W y, L.upper.r b a) : Step w W (fibre W y L.lower b)

abbrev Chain (w : Operation D (Fin s)) := Relation.ReflTransGen (Step w)

theorem Step.le {W N : Restriction D} (h : Step w W N) : N ≤ W := by
  cases h with
  | absorb step => exact step.le
  | divide => exact fun _ _ h => h.1

theorem Step.closed {W N : Restriction D} (hw : ∀ x, WNU (w x)) (h : Step w W N)
    (closed : ClosedBox w W) : ClosedBox w N := by
  cases h with
  | absorb step => exact step.closed
  | divide y L b block =>
    intro x a h
    refine ⟨closed x a (fun j => (h j).1),fun e => ?_⟩
    subst x
    have same := L.lower.stable (fun j => (h j).2 rfl)
    exact (hw y).2.1 b ▸ same

structure WitnessPair (D : X → Type) (z : X) where
  whole : Assign D
  loose : Assign D
  replacement : D z

def WitnessPair.mix {z : X} (w : Operation D (Fin s)) (a : Fin s → WitnessPair D z) :
    WitnessPair D z :=
  ⟨blend w (fun j => (a j).whole),blend w (fun j => (a j).loose),w z (fun j => (a j).replacement)⟩

variable (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] (L : DifferenceLayer (w i.val))

def Joined (a : WitnessPair D i.val) : Prop :=
  a.whole ∈ P.Sol ∧ SplitAt c i a.loose a.replacement ∧
    L.upper.r (a.loose i.val) a.replacement ∧ L.lower.r (a.whole i.val) a.replacement

theorem joinedMix (poly : Preserves P w) (a : Fin s → WitnessPair D i.val)
    (h : ∀ j, Joined c i L (a j)) : Joined c i L (WitnessPair.mix w a) :=
  ⟨fun d => poly d (fun j => proj _ (a j).whole) (fun j => (h j).1 d),
   splitMix c i w poly _ _ (fun j => (h j).2.1),
   L.upper.stable (fun j => (h j).2.2.1),L.lower.stable (fun j => (h j).2.2.2)⟩

def Coupled (W V : Restriction D) : Prop :=
  ∃ a : WitnessPair D i.val, Joined c i L a ∧ Inside W a.whole ∧ Inside V a.loose

theorem moveDivisor (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) {W U V : Restriction D} (closed : ClosedBox w W) (step : AbsorbingStep w U V)
    (large : TrialSol P U) (pair : Coupled c i L W V)
    (y : X) (K : DifferenceLayer (w y)) (b : D y) (block : ∀ a ∈ W y, K.upper.r b a)
    (below : U ≤ fibre W y K.lower b) : Coupled c i L (fibre W y K.lower b) V := by
  let R : Set (WitnessPair D i.val) := {a | Joined c i L a ∧ Inside W a.whole}
  have stable (a : Fin s → WitnessPair D i.val) (h : ∀ j, a j ∈ R) : WitnessPair.mix w a ∈ R :=
    ⟨joinedMix c i L poly a (fun j => (h j).1),fun x => closed x _ (fun j => (h j).2 x)⟩
  obtain ⟨f,sol,hU⟩ := large
  obtain ⟨hW,eq⟩ := insideFibre.mp (show Inside (fibre W y K.lower b) f from fun x => below x (hU x))
  let both : WitnessPair D i.val := ⟨f,f,f i.val⟩
  have same : both ∈ R := by
    refine ⟨⟨sol,⟨fun d _ => sol d,?_⟩,L.upper.refl _,L.lower.refl _⟩,hW⟩
    simpa [both,proj] using sol c
  obtain ⟨a,h,hReal,hLoose⟩ := pair
  obtain ⟨a',good,bounded,sameClass⟩ := step.projectAt (WitnessPair.mix w) R stable WitnessPair.loose
    (fun _ _ => rfl) K (hw y) (sp y) (fun p => p.whole y) (fun _ => rfl) same hU
    ⟨a,⟨h,hReal⟩,hLoose,K.upper.trans (K.upper.symm (block _ (hW y))) (block _ (hReal y))⟩
  exact ⟨a',good.1,insideFibre.mpr ⟨good.2,K.lower.trans sameClass eq⟩,bounded⟩

/-- A small split witness can be re-aligned with a genuine solution
through every prefix of the chain. All its earlier restrictions on
other variables remain in force. -/
theorem alignThroughChain (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (rect : Rectangular (P.rel c) i)
    (fork : ∀ a b, L.lower.r a b → Fork (P.rel c) i a b)
    (sd : ∀ b : D i.val, ∃ f ∈ P.Sol, f i.val = b)
    {U V : Restriction D} (step : AbsorbingStep w U V) (large : TrialSol P U)
    (split : ∃ (f : Assign D) (b : D i.val), Inside V f ∧ SplitAt c i f b ∧ L.upper.r (f i.val) b)
    {W : Restriction D} (chain : Chain w (fun _ => Set.univ) W) :
    ClosedBox w W ∧ (U ≤ W → Coupled c i L W V) := by
  induction chain with
  | refl =>
    refine ⟨fun _ _ _ => trivial,fun _ => ?_⟩
    obtain ⟨f,b,small,h,block⟩ := split
    obtain ⟨g,real,eq⟩ := sd b
    exact ⟨⟨g,f,b⟩,⟨real,h,block,eq ▸ L.lower.refl _⟩,fun _ => trivial,small⟩
  | tail pre cut ih =>
    refine ⟨cut.closed hw ih.1,fun below => ?_⟩
    have pair := ih.2 (le_trans below cut.le)
    cases cut with
    | divide y K b block => exact moveDivisor c i L hw sp poly ih.1 step large pair y K b block below
    | absorb shrink =>
      obtain ⟨a,ok,real,small⟩ := pair
      obtain ⟨g,sol,bounded,eq⟩ := fixedRepair c i L (hw _) (sp _) poly rect fork shrink ok.1 real
        ok.2.2.2 ok.2.1 (fun x => below x (step.le x (small x))) ok.2.2.1
      exact ⟨⟨g,a.loose,a.replacement⟩,⟨sol,ok.2.1,ok.2.2.1,eq⟩,bounded,small⟩

/-- The linear alternative of solution preservation on these nested
predecessors. One rectangular linear critical occurrence is sufficient.
The class of the split witness is constructed from criticality. -/
theorem linearTrialSol (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (poly : Preserves P w) (rect : Rectangular (P.rel c) i)
    (fork : ∀ a b, Fork (P.rel c) i a b ↔ L.lower.r a b)
    (proper : ∃ a b, L.upper.r a b ∧ ¬ L.lower.r a b)
    (sd : ∀ b : D i.val, ∃ g ∈ P.Sol, g i.val = b)
    {U V : Restriction D} (chain : Chain w (fun _ => Set.univ) U)
    (step : AbsorbingStep w U V) (critical : CriticalIn P w c V) (large : TrialSol P U) :
    TrialSol P V := by
  have split := criticalSplit c i L poly sd fork proper critical
  obtain ⟨_,push⟩ := alignThroughChain c i L hw sp poly rect (fun a b => (fork a b).mpr) sd step large split chain
  obtain ⟨a,ok,real,small⟩ := push le_rfl
  obtain ⟨g,sol,inside,_⟩ := fixedRepair c i L (hw _) (sp _) poly rect (fun a b => (fork a b).mpr)
    step ok.1 real ok.2.2.2 ok.2.1 small ok.2.2.1
  exact ⟨g,sol,inside⟩

end
end Question13.Geometry.LinearDescent

