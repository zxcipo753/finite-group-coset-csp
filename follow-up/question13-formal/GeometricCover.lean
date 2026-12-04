import WNUBridgeAnchor
import ProjectedSubsystem

/-! The finite incidence statement used in the noncentral branch. It refers
only to ordinary relations, their paths, their unary projections and their
full-trace bridges. In particular it does not mention a Coh width,
an integer witness, a quotient solver or the assertion of Question 13. -/
namespace Question13.Geometry
open Coh Descent Relational
noncomputable section
variable {X : Type} {D : X → Type} {s : ℕ}

structure ProjectedFailure (P : Instance X D) where
  Y : Type
  [finiteY : Finite Y]
  [decY : DecidableEq Y]
  p : Y → X
  injective : Function.Injective p
  J : Instance Y (D ∘ p)
  projected : ∀ c : J.C, ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
    J.rel c = (fun t : Local D (P.scope d) => fun i : J.scope c => t ⟨p i.1,inc i⟩) '' P.rel d
  connected : ∀ y z, Paths.Path J y z
  component : Setoid (Sigma (D ∘ p))
  respects : Paths.SameComponent J component
  notLinked : ∃ (y : Y) (a b : D (p y)), ¬ component.r ⟨y,a⟩ ⟨y,b⟩
  y : Y
  a : D (p y)
  missing : ∀ t ∈ J.Sol, t y ≠ a
attribute [instance] ProjectedFailure.finiteY ProjectedFailure.decY

namespace ProjectedFailure
variable {P : Instance X D} (H : ProjectedFailure P)

theorem weaker : Paths.Weaker P H.p H.J := by
  intro c
  obtain ⟨d,inc,eq⟩ := H.projected c
  exact ⟨d,inc,fun t ht => eq ▸ ⟨t,ht,rfl⟩⟩

theorem arity {r : ℕ} (ar : P.Arity r) : H.J.Arity r := by
  intro c
  obtain ⟨d,inc,_⟩ := H.projected c
  let f (i : H.J.scope c) : P.scope d := ⟨H.p i.1,inc i⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (H.injective (congrArg Subtype.val e))
  exact (by simpa using Fintype.card_le_of_injective f inj : (H.J.scope c).card ≤ (P.scope d).card).trans (ar d)

theorem preserves (w : Operation D (Fin s)) (poly : Preserves P w) :
    Preserves H.J (fun y => w (H.p y)) := by
  intro c t ht
  obtain ⟨d,inc,eq⟩ := H.projected c
  rw [eq] at ht ⊢
  choose u hu h using ht
  refine ⟨onScope w u,poly d u hu,funext fun i => ?_⟩
  exact congrArg (w (H.p i.1)) (funext fun j => congrFun (h j) i)
end ProjectedFailure

structure MissingCover (P : Instance X D) (w : Operation D (Fin s)) where
  Y : Type
  [finiteY : Finite Y]
  [decY : DecidableEq Y]
  p : Y → X
  J : Instance Y (D ∘ p)
  atoms : ∀ c : J.C,
    (∀ a : ∀ x, D x, proj (J.scope c) (fun y => a (p y)) ∈ J.rel c) ∨
    ∃ d : P.C, ∃ inc : ∀ i : J.scope c, p i.1 ∈ P.scope d,
      (∀ t ∈ P.rel d, (fun i : J.scope c => t ⟨p i.1,inc i⟩) ∈ J.rel c) ∧
      ∀ i : J.scope c, Rectangular (J.rel c) i ∧ ∃ δ : Congruence (w (p i.1)),
        Nonempty (ProperTrace _ δ) ∧
        ∀ a b, δ.r a b ↔ Fork (J.rel c) i a b
  y : Y
  a : D (p y)
  missing : ∀ t ∈ J.Sol, t y ≠ a
attribute [instance] MissingCover.finiteY MissingCover.decY

theorem MissingCover.incidences {P : Instance X D} {w : Operation D (Fin s)}
    (M : MissingCover P w) (hw : ∀ x, WNU (w x)) (sp : ∀ x, Special.IsSpecial (w x)) :
    Incidences w P M.p M.J := by
  intro c
  rcases M.atoms c with diag | ⟨d,inc,weak,forks⟩
  · exact Or.inl diag
  · refine Or.inr ⟨d,inc,weak,?_⟩
    intro i
    obtain ⟨rect,δ,⟨T⟩,fork⟩ := forks i
    obtain ⟨ν,lt,cent⟩ := T.largerCentral (hw _) (sp _)
    exact ⟨rect,δ,ν,lt,cent,fork⟩

def SubdirectAtoms (P : Instance X D) := ∀ (c : P.C) (i : P.scope c) (a : D i.1),
  ∃ t ∈ P.rel c, t i = a

def ClosedPaths (P : Instance X D) := ∀ x (a : D x) (path : Paths.Pattern P x x),
  Paths.Realizes path a a

/-- Full-domain structural consequence of crucial weakening, Zhuk's covering
alternative (Theorem 41(1c)) and linked connected incidences (Lemma 34(p)).
This proposition is an external proof obligation. -/
def CoverExistence : Prop :=
  ∀ {X : Type} [Finite X] [DecidableEq X] {D : X → Type} [∀ x, Finite (D x)]
    {s : ℕ} (P : Instance X D) (w : Operation D (Fin s)),
    (∀ x, Nonempty (D x)) → (∀ x, WNU (w x)) → (∀ x, Special.IsSpecial (w x)) →
    Preserves P w → ¬ P.Sol.Nonempty → (∀ c, (P.rel c).Nonempty) → SubdirectAtoms P → ClosedPaths P →
    ¬ Nonempty (ProjectedFailure P) → Nonempty (MissingCover P w)

theorem subdirectOfAlive [DecidableEq X] {P : Instance X D} {k : ℕ} (F : Family P k)
    (hk : 1 ≤ k) (vis : P.Arity k) (alive : ∀ x a, Paths.Alive F hk x a) : SubdirectAtoms P := by
  intro c i a
  obtain ⟨u,hu,eq⟩ := alive i.1 a
  have inc : {i.1} ⊆ P.scope c := Finset.singleton_subset_iff.mpr i.2
  obtain ⟨t,ht,h⟩ := F.up ⟨_,by simpa using hk⟩ ⟨_,vis c⟩ inc u hu
  exact ⟨t,F.legal _ _ ht c (by rfl),(congrFun h ⟨i.1,Finset.mem_singleton_self _⟩).trans eq⟩
end
end Question13.Geometry
