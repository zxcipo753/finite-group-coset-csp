import CoverAudit.PaperFixedPoint
import CoverAudit.SynchronizedRootPaths

namespace Question13.Relational
open Coh

/-- MFCS 2022, Question 13 with acceptance given by the greatest fixed
point of the deletion operator in Definition 4. The chosen width also
covers every relation symbol, including on inputs with repeated variables. -/
theorem question13 (σ : Signature) (A : Type) [Finite A] (B : Structure σ A)
    (poly : ∃ (s : ℕ) (w : (Fin s → A) → A), OneException w ∧ PreservesTemplate B w) :
    ∃ k : ℕ, 1 ≤ k ∧ bound σ ≤ k ∧ ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      (∃ f : X → A, Hom I B f) ↔ Paper.acceptsDefinition4 (toInstance I B) k := by
  obtain ⟨j,solves⟩ := Geometry.LinearDescent.Fibres.question13General σ A B poly
  let k := max j (bound σ)
  refine ⟨k,(bound_ge_one σ).trans (le_max_right ..),le_max_right ..,?_⟩
  intro X _ _ I
  rw [Paper.acceptsDefinition4_iff]
  constructor
  · rintro ⟨f,h⟩
    exact (accepts_iff _ _).mpr ⟨dirac f ((sol_iff_hom I B f).mpr h) k⟩
  · intro pass
    obtain ⟨F⟩ := (accepts_iff _ _).mp pass
    exact (solves X I).mp ((accepts_iff _ _).mpr ⟨F.lower (le_max_left ..)⟩)

/-- Positive answer in the notation of Question 13, using Definition 4. -/
def MFCSQuestion13 : Prop :=
  ∀ (σ : Signature) (A : Type) [Finite A] (B : Structure σ A),
    (∃ (s : ℕ) (w : (Fin s → A) → A), OneException w ∧ PreservesTemplate B w) →
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      (∃ f : X → A, Hom I B f) ↔ Paper.acceptsDefinition4 (toInstance I B) k

theorem mfcs2022Question13 : MFCSQuestion13 := by
  intro σ A _ B poly
  obtain ⟨k,_,_,all⟩ := question13 σ A B poly
  exact ⟨k,all⟩

/-- The width is fixed before the input. The number of deletion rounds
to stabilization may depend on the input. -/
theorem decidesByDeletionRounds (σ : Signature) (A : Type) [Finite A] (B : Structure σ A)
    (poly : ∃ (s : ℕ) (w : (Fin s → A) → A), OneException w ∧ PreservesTemplate B w) :
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      ∃ n : ℕ, ∀ m ≥ n, (∃ C, (Paper.rounds (toInstance I B) k m C).Nonempty) ↔
        ∃ f : X → A, Hom I B f := by
  obtain ⟨k,all⟩ := mfcs2022Question13 σ A B poly
  refine ⟨k,fun X _ _ I => ?_⟩
  obtain ⟨n,terminal⟩ := Paper.rounds_stabilize (toInstance I B) (k := k)
  exact ⟨n,fun m hm => by rw [terminal m hm]; exact (all X I).symm⟩

end Question13.Relational
