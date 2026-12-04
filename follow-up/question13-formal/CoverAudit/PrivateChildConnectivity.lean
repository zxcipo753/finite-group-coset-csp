import CoverAudit.ForkPathTransport

/-! In a private weak member of a dividing-root trial, the same
indispensable copy yields bridges to every rectangular base row.
Surjectivity of the unrestricted solution set then gives a common
root value at each shared sort. -/
namespace Question13.Geometry.LinearDescent.Fibres
open Coh Descent Relational AbsorbingTrace TreeReduction ClassGluing Induction ForkComponents
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} {P F : Instance X D} {w : Operation D (Fin s)} {U : Restriction D}
    {z : X} {δ : Congruence (w z)} {b : D z}

omit [Fintype X] [DecidableEq X] [∀ x, Finite (D x)] in
theorem atomsOfSolutions (full : SolutionSubdirect F) : SubdirectAtoms F := by
  intro c i a
  obtain ⟨g,sol,hit⟩ := full i.val a
  exact ⟨proj _ g,sol c,hit⟩

/-- This applies before any path from the root to a selected incidence
has been chosen. Empty class hulls are allowed in the statement. -/
theorem privateChildConnected (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x))
    (T : CoverTrial P w U) (div : Divides (w z) (U z) δ) (weak : Paths.Weaker P id F)
    (poly : Preserves F w) (full : SolutionSubdirect F) (rect : RectangularAtoms F) (large : TrialSol F U)
    (dead : ¬ TrialSol F (Hull P (inClass z δ.toSetoid U b)))
    (critical : ∀ c, CriticalIn F w c (Hull P (inClass z δ.toSetoid U b))) : Nonempty (ConnectedForks F w) := by
  classical
  let V := inClass z δ.toSetoid U b
  let θ := relativeFork F w poly (atomsOfSolutions full) rect
  obtain ⟨trees,_,_,test⟩ := attachUniversalTrees P id F (fun c => Or.inr (weak c))
  let Q (x : X) := Query.compile (trees x)
  let Y := Attachment.Vertex Q
  let p := Attachment.parent (p := id) Q
  let A := Attachment.instanceOf (p := id) Q F
  let instE (y : Y) : Finite ((D ∘ p) y) := inferInstanceAs (Finite (D (p y)))
  have ap : Preserves A (fun y => w (p y)) := Attachment.preserves Q F w T.poly poly
  have all : SolutionSubdirect A := Attachment.subdirect Q F full (fun x => Query.fullTreeVertex T.subdirect (trees x))
  have parentLive : TrialSol A (fun y => U (p y)) := by
    obtain ⟨g,sol,within⟩ := large
    obtain ⟨f,ok,_,small⟩ := (test U g).mp ⟨sol,fun x => le_hull_of_consistent le_rfl T.one x (within x)⟩
    exact ⟨f,ok,small⟩
  have pinFails : ¬ TrialSol A (fun y => V (p y)) := by
    rintro ⟨f,sol,within⟩
    let g (x : X) := f (Attachment.base (p := id) Q x)
    obtain ⟨legal,small⟩ := (test V g).mpr ⟨f,sol,fun _ => rfl,within⟩
    exact dead ⟨g,legal,small⟩
  obtain ⟨K⟩ := minimalRootPins b parentLive pinFails
  obtain ⟨y,hy⟩ := K.nonempty
  let k : K.sites := ⟨y,hy⟩
  let ρ := copyDivisor (K.owned k) δ
  have bridges (c : F.C) (i : F.scope c) :
      ∃ B : Bridge ρ (θ (node F c i)), ∀ g ∈ A.Sol, B.trace (g k.val) (g (Attachment.base Q i.val)) := by
    let γ := θ (node F c i)
    let d := Attachment.markedRow Q F c
    let j := Attachment.markedPort Q F c i
    obtain ⟨h,v,within,other,row,anchor⟩ := commonCriticalSplit c i poly
      (fun v => atomsOfSolutions full c i v) (show ∀ a b, Fork (F.rel c) i a b ↔ γ.r a b from fun _ _ => Iff.rfl) (critical c)
    have accepts (x : X) : (Q x).acceptsRoot V (h x) := by
      have inHull := within x (trees x)
      exact (Query.accepts_compile (trees x) V (h x)).mpr inHull
    obtain ⟨l,small,base,split⟩ := Attachment.liftSplit Q F c i V h v ⟨other,row⟩ accepts
    obtain ⟨g,ok,hit⟩ := all (Attachment.base (p := id) Q i.val) v
    have seed : SplitProfiles.realizes (w := fun y => w (p y)) d j γ (fun _ => Set.univ) (fun y => V (p y)) := by
      refine ⟨SplitProfiles.pack g l v,⟨ok,split,?_,?_⟩,?_⟩
      · change commonAnchor γ (l (Attachment.base Q i.val)) v
        rw [base i.val]; exact anchor
      · change γ.r (g (Attachment.base Q i.val)) v
        exact hit ▸ γ.refl v
      · rintro (x | x)
        · trivial
        · cases x with
          | none => trivial
          | some y => exact small y
    obtain ⟨B,_,trace⟩ := K.toMarkedFork k hw sp T.strong div ap all d j γ
      (fun h same => Attachment.healsAfterAttachment Q F c i γ
        (fun cut rel => repairRect c i γ (rect c i) (fun _ _ => Iff.rfl) cut rel) h same) seed
    exact ⟨B,trace⟩
  have step {c d : F.C} (meet : RowMeeting F c d) : Adjacent θ c d := by
    obtain ⟨x,hc,hd⟩ := meet
    obtain ⟨L,left⟩ := bridges c ⟨x,hc⟩
    obtain ⟨R,right⟩ := bridges d ⟨x,hd⟩
    have irr := (copyDivides (K.owned k) div).irreducible
    refine ⟨x,hc,hd,L.flip.comp R irr,fun a => ?_⟩
    obtain ⟨g,sol,e⟩ := all (Attachment.base (p := id) Q x) a
    exact e ▸ L.flip.joinTrace R irr (left g sol) (right g sol)
  refine ⟨{ δ := θ,rect := rect,fork := fun _ _ _ _ => Iff.rfl,
            irreducible := fun i => irreducibleOfOutside poly (atomsOfSolutions full) i.2.1 ⟨i.1,i.2.2⟩
              (rect _ _) (outsideOfCriticalIn (critical _)),connected := ?_ }⟩
  intro c d
  have path := relativeRowsConnected dead critical c d
  induction path with
  | refl => exact .refl
  | tail _ meet ih => exact ih.tail (step meet)

end
end Question13.Geometry.LinearDescent.Fibres
