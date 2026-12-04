import CoverAudit.PaperQuestion13

open Question13 Question13.Relational

example : MFCSQuestion13 := mfcs2022Question13

example : ∀ (σ : Signature) (A : Type) [Finite A] (B : Structure σ A),
    (∃ (s : ℕ) (w : (Fin s → A) → A), 2 ≤ s ∧
      (∀ (a b : A) (i j : Fin s), w (Function.update (fun _ => a) i b) =
        w (Function.update (fun _ => a) j b)) ∧ PreservesTemplate B w) →
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      (∃ f : X → A, Hom I B f) ↔ Coh.Paper.acceptsDefinition4 (toInstance I B) k := by
  rintro σ A _ B ⟨s,w,arity,law,poly⟩
  exact mfcs2022Question13 σ A B ⟨s,w,⟨arity,law⟩,poly⟩

#check Question13.Coh.Paper.deletion_mono
#check Question13.Coh.Paper.greatest_fixed
#check Question13.Coh.Paper.greatest_of_fixed
#check Question13.Coh.Paper.rounds_stabilize
#check Question13.Coh.Paper.family_postfixed
#check Question13.Coh.Paper.acceptsDefinition4_iff
#check Question13.Relational.legal_iff_partialHom
#check Question13.Geometry.LinearDescent.Fibres.privateClassPropagation
#check Question13.Geometry.LinearDescent.Fibres.crucialCoverExistence
#check Question13.Geometry.LinearDescent.Fibres.question13General
#check Question13.Relational.question13
#check Question13.Relational.mfcs2022Question13
#check Question13.Relational.decidesByDeletionRounds
#check Question13.Coh.Paper.Forth
#check Question13.Coh.Paper.ZExt
#check Question13.Coh.Paper.deletion
#check Question13.Coh.Paper.greatest
#check Question13.Coh.Paper.rounds
#check Question13.Coh.Paper.acceptsDefinition4
#check Question13.Relational.MFCSQuestion13
#check Question13.Relational.OneException
#check Question13.Relational.PreservesTemplate
#check Question13.Relational.Hom
#check Question13.Relational.toInstance
#check Question13.Relational.Question13General
#check Question13.Coh.accepts

#print axioms Question13.Coh.Paper.deletion_mono
#print axioms Question13.Coh.Paper.greatest_fixed
#print axioms Question13.Coh.Paper.greatest_of_fixed
#print axioms Question13.Coh.Paper.rounds_stabilize
#print axioms Question13.Coh.Paper.family_postfixed
#print axioms Question13.Coh.Paper.acceptsDefinition4_iff
#print axioms Question13.Relational.legal_iff_partialHom
#print axioms Question13.Geometry.LinearDescent.Fibres.privateClassPropagation
#print axioms Question13.Geometry.LinearDescent.Fibres.crucialCoverExistence
#print axioms Question13.Geometry.LinearDescent.Fibres.question13General
#print axioms Question13.Relational.question13
#print axioms Question13.Relational.mfcs2022Question13
#print axioms Question13.Relational.decidesByDeletionRounds
#print axioms Question13.Coh.Paper.Forth
#print axioms Question13.Coh.Paper.ZExt
#print axioms Question13.Coh.Paper.deletion
#print axioms Question13.Coh.Paper.greatest
#print axioms Question13.Coh.Paper.rounds
#print axioms Question13.Coh.Paper.acceptsDefinition4
#print axioms Question13.Relational.MFCSQuestion13
#print axioms Question13.Relational.OneException
#print axioms Question13.Relational.PreservesTemplate
#print axioms Question13.Relational.Hom
#print axioms Question13.Relational.toInstance
#print axioms Question13.Relational.Question13General
#print axioms Question13.Coh.accepts
