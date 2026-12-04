import CoverAudit.ComponentQuotients

/-! Project the genuine solutions of each canonical component onto its
shared boundary. This produces an ordinary finite CSP on quotient sorts.
The primitive arity of this new instance is its component boundary size. -/
namespace Question13.Geometry.ForkComponents
open Coh Descent ComponentAssembly
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ} {P : Instance X D} {w : Operation D (Fin s)}

def Shared (δ : (i : Node P) → Congruence (w i.1)) (x : X) : Prop :=
  ∃ S T : Pieces δ, S ≠ T ∧ Active P S.1 x ∧ Active P T.1 x

private def boundary [Finite X] (δ : (i : Node P) → Congruence (w i.1)) (S : Pieces δ) : Finset X := by
  classical
  let _ := Fintype.ofFinite X
  exact Finset.univ.filter (fun x => Active P S.1 x ∧ Shared δ x)

private theorem memBoundary [Finite X] (δ : (i : Node P) → Congruence (w i.1)) (S : Pieces δ) (x : X) :
    x ∈ boundary δ S ↔ Active P S.1 x ∧ Shared δ x := by classical simp [boundary]

def quotientProblem [Finite X] (δ : (i : Node P) → Congruence (w i.1)) (θ : (x : X) → Congruence (w x)) :
    Instance X (fun x => Quotient (θ x).toSetoid) where
  C := Pieces δ
  scope := boundary δ
  rel S := {t | ∃ g ∈ (subsystem P S.1).Sol, ∀ i, (θ i.1).label (g i.1) = t i}

theorem quotientScope [Finite X] (δ : (i : Node P) → Congruence (w i.1)) (θ : (x : X) → Congruence (w x))
    (S : Pieces δ) (x : X) : x ∈ (quotientProblem δ θ).scope S ↔ Active P S.1 x ∧ Shared δ x :=
  memBoundary δ S x

theorem quotientPreserves [Finite X] (δ : (i : Node P) → Congruence (w i.1)) (θ : (x : X) → Congruence (w x))
    (poly : Preserves P w) : Preserves (quotientProblem δ θ) (fun x => (θ x).onQuotient) := by
  intro S t holds
  choose g legal reads using holds
  refine ⟨fun x => w x (fun j => g j x),fun c => poly c.1 (fun j => proj _ (g j)) (fun j => legal j c),?_⟩
  intro i
  exact ((θ i.1).map_op _).trans (congrArg (θ i.1).onQuotient (funext fun j => reads j i))

variable [Finite X] [DecidableEq X]

/-- Given a solution of the quotient instance, realize its entire shared
boundary in one solution of the original instance. -/
theorem liftSharedBoundary (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (essential : ∀ c, EssentialTuple (P.rel c)) (θ : (x : X) → Congruence (w x))
    (chosen : ∀ x, (θ x).toSetoid = ⊥ ∨ Monolith (θ x)) (q : (x : X) → Quotient (θ x).toSetoid)
    (legal : q ∈ (quotientProblem (relativeFork P w poly sd rect) θ).Sol) :
    ∃ f ∈ P.Sol, ∀ x, Shared (relativeFork P w poly sd rect) x → (θ x).label (f x) = q x := by
  classical
  let δ := relativeFork P w poly sd rect
  choose g live reads using legal
  let used (x : X) := ∃ S : Pieces δ, Active P S.1 x
  let complete (x : X) := if Shared δ x then q x else
    if h : used x then (θ x).label (g h.choose x) else q x
  have pieceSol (S : Pieces δ) : ∃ f ∈ (subsystem P S.1).Sol, ∀ x, Active P S.1 x → (θ x).label (f x) = complete x := by
    refine ⟨g S,live S,fun x active => ?_⟩
    by_cases shared : Shared δ x
    · have mem := (memBoundary δ S x).mpr ⟨active,shared⟩
      simpa [complete,shared,proj] using reads S ⟨x,mem⟩
    · have somePiece : used x := ⟨S,active⟩
      have same : S = somePiece.choose := Classical.byContradiction fun ne =>
        shared ⟨S,somePiece.choose,ne,active,somePiece.choose_spec⟩
      simpa [complete,shared,somePiece] using congrArg (fun U => (θ x).label (g U x)) same
  obtain ⟨f,hf,h⟩ := (liftComponentQuotients poly sd rect essential θ chosen complete).mpr pieceSol
  refine ⟨f,hf,fun x shared => ?_⟩
  have here : Shared δ x := shared
  simpa [complete,here] using h x

theorem quotientProblemEquisatisfiable (poly : Preserves P w) (sd : SubdirectAtoms P) (rect : RectangularAtoms P)
    (essential : ∀ c, EssentialTuple (P.rel c)) (θ : (x : X) → Congruence (w x))
    (chosen : ∀ x, (θ x).toSetoid = ⊥ ∨ Monolith (θ x)) :
    (quotientProblem (relativeFork P w poly sd rect) θ).Sol.Nonempty ↔ P.Sol.Nonempty := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨f,hf,_⟩ := liftSharedBoundary poly sd rect essential θ chosen q hq
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨fun x => (θ x).label (f x),fun S => ⟨f,fun c => hf c.1,fun _ => rfl⟩⟩

end
end Question13.Geometry.ForkComponents
