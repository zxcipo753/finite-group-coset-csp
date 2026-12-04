import CoverAudit.ReachableStrongClasses

/-! Keep both genuine and split assignments as coordinates of one
compatible relation. A critical split can always be paired at the
unrestricted predecessor. In every viable strong box one common fork
class is strongly attainable on the quotient and on the original sort. -/
namespace Question13.Geometry.LinearDescent.Fibres.SplitProfiles
open Coh Descent Relational AbsorbingTrace Induction
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

abbrev Slots (X : Type) := X ⊕ Option X
def owner (z : X) : Slots X → X
  | .inl x => x
  | .inr none => z
  | .inr (some x) => x

def pack {z : X} (g f : Assign D) (b : D z) : Assign (D ∘ owner z)
  | .inl x => g x
  | .inr none => b
  | .inr (some x) => f x

def bounds (z : X) (W V : Restriction D) : Restriction (D ∘ owner z)
  | .inl x => W x
  | .inr none => Set.univ
  | .inr (some x) => V x

variable (c : P.C) (i : P.scope c) [DecidableEq (P.scope c)] (γ : Congruence (w i.val))

def rows : Set (Assign (D ∘ owner i.val)) :=
  {a | (fun x => a (.inl x)) ∈ P.Sol ∧
    SplitAt c i (fun x => a (.inr (some x))) (a (.inr none)) ∧
    commonAnchor γ (a (.inr (some i.val))) (a (.inr none)) ∧ γ.r (a (.inl i.val)) (a (.inr none))}

def realizes (W V : Restriction D) : Prop :=
  ∃ a ∈ rows c i γ, Inside (bounds i.val W V) a

theorem stable (poly : Preserves P w) : GloballyClosed (fun x => w (owner i.val x)) (rows c i γ) := by
  intro a hit
  refine ⟨fun d => poly d (fun j => proj _ (fun x => a j (.inl x))) (fun j => (hit j).1 d),
    splitMix c i w poly _ _ (fun j => (hit j).2.1),fun R => R.closed _ _ (fun j => (hit j).2.2.1 R),
    γ.stable (fun j => (hit j).2.2.2)⟩

theorem diagonal {g : Assign D} (sol : g ∈ P.Sol) : pack g g (g i.val) ∈ rows c i γ := by
  refine ⟨sol,⟨fun d _ => sol d,?_⟩,fun R => R.diagonal _,γ.refl _⟩
  simpa [pack,proj] using sol c

theorem onto (sd : SolutionSubdirect P) (x : Slots X) (b : D (owner i.val x)) :
    ∃ a ∈ rows c i γ, a x = b := by
  obtain ⟨g,sol,eq⟩ := sd (owner i.val x) b
  refine ⟨_,diagonal c i γ sol,?_⟩
  cases x with
  | inl y => exact eq
  | inr y => cases y <;> exact eq

theorem initial (poly : Preserves P w) (sd : SolutionSubdirect P)
    (fork : ∀ a b, Fork (P.rel c) i a b ↔ γ.r a b) {V : Restriction D} (crit : CriticalIn P w c V) :
    realizes c i γ (fun _ => Set.univ) V := by
  obtain ⟨f,b,within,other,marked,anchor⟩ := commonCriticalSplit c i poly (fun d => by
    obtain ⟨g,sol,eq⟩ := sd i.val d
    exact ⟨proj _ g,sol c,eq⟩) fork crit
  obtain ⟨g,sol,eq⟩ := sd i.val b
  refine ⟨pack g f b,⟨sol,⟨other,marked⟩,anchor,eq ▸ γ.refl _⟩,?_⟩
  rintro (x | x)
  · trivial
  · cases x with
    | none => trivial
    | some y => exact within y

theorem reachableCommonClass [Finite X] [∀ x, Finite (D x)] (hw : ∀ x, WNU (w x))
    (sp : ∀ x, Special.IsSpecial (w x)) (poly : Preserves P w) (sd : SolutionSubdirect P)
    {W V : Restriction D} (sw : ∀ x, Strong (w x) (W x)) (sv : ∀ x, Strong (w x) (V x))
    (pair : realizes c i γ W V) :
    ∃ (g f : Assign D) (b : D i.val), g ∈ P.Sol ∧ Inside W g ∧ Inside V f ∧
      SplitAt c i f b ∧ commonAnchor γ (f i.val) b ∧ γ.r (g i.val) b ∧
      Strong (classOperation γ) {classMap γ b} ∧ Strong (w i.val) {a | γ.r a b} := by
  let h := owner i.val
  let x : Slots X := .inr none
  let B := bounds i.val W V
  have strong (j : Slots X) : Strong (w (h j)) (B j) := by
    cases j with
    | inl y => exact sw y
    | inr q => cases q with
      | none => exact .refl
      | some y => exact sv y
  let H := (fun a : Assign (D ∘ h) => a x) '' {a | a ∈ rows c i γ ∧ Inside B a}
  have path : Strong (w i.val) H := trueCoordinateStrong (fun j => hw (h j)) (fun j => sp (h j))
    (stable c i γ poly) (onto c i γ sd) B strong pair x
  obtain ⟨a,ha,au⟩ := pair
  have live : H.Nonempty := ⟨a x,a,⟨ha,au⟩,rfl⟩
  obtain ⟨b,⟨p,⟨hp,limits⟩,rfl⟩,one,fibre⟩ := strongObservedClass (f := id) (fun _ => rfl)
    Function.surjective_id (hw i.val) (sp i.val) (hw i.val) (sp i.val) path live γ
  exact ⟨fun j => p (.inl j),fun j => p (.inr (some j)),p x,hp.1,fun j => limits (.inl j),
    fun j => limits (.inr (some j)),hp.2.1,hp.2.2.1,hp.2.2.2,one,fibre⟩

end
end Question13.Geometry.LinearDescent.Fibres.SplitProfiles
