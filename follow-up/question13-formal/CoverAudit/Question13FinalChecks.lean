import CoverAudit.SynchronizedRootPaths

/-! Check the public proposition both by name and with its quantifiers
expanded. In particular the width is chosen before the input structure. -/
open Question13 Question13.Coh Question13.Relational

example : Question13General := Question13.Geometry.LinearDescent.Fibres.question13General

example : ∀ (σ : Signature) (A : Type) [Finite A] (B : Structure σ A),
    (∃ (s : ℕ) (w : (Fin s → A) → A), 2 ≤ s ∧
      (∀ (a b : A) (i j : Fin s), w (Function.update (fun _ => a) i b) =
        w (Function.update (fun _ => a) j b)) ∧ PreservesTemplate B w) →
    ∃ k : ℕ, ∀ (X : Type) [Finite X] [DecidableEq X] (I : Structure σ X),
      accepts (toInstance I B) k ↔ ∃ f : X → A, Hom I B f := by
  rintro σ A _ B ⟨s,w,arity,identity,poly⟩
  exact Question13.Geometry.LinearDescent.Fibres.question13General σ A B ⟨s,w,⟨arity,identity⟩,poly⟩

#check Question13.Geometry.LinearDescent.Fibres.lastMarkedPin
#check Question13.Geometry.LinearDescent.Fibres.carriedRowProjection
#check Question13.Geometry.LinearDescent.Fibres.carriedTreeProjection
#check Question13.Geometry.LinearDescent.Fibres.rootCarriesSelf
#check Question13.Geometry.LinearDescent.Fibres.carriedRootHull
#check Question13.Geometry.LinearDescent.Fibres.consistentCarriedBox
#check Question13.Geometry.LinearDescent.Fibres.pathsFromMaskedChild
#check Question13.Geometry.LinearDescent.Fibres.pathsFromPrivateHull
#check Question13.Geometry.LinearDescent.Fibres.pathOfBlockedRow
#check Question13.Geometry.LinearDescent.Fibres.synchronizedParentPath
#check Question13.Geometry.LinearDescent.Fibres.privateClassPropagation
#check Question13.Geometry.LinearDescent.Fibres.crucialCoverExistence
#check Question13.Geometry.LinearDescent.Fibres.question13Statement
#check Question13.Geometry.LinearDescent.Fibres.question13General
#check Question13.Geometry.LinearDescent.Fibres.classBox
#check Question13.Geometry.LinearDescent.Fibres.CarriedMask
#check Question13.Geometry.LinearDescent.Fibres.carriedDivisors
#check Question13.Geometry.LinearDescent.Fibres.CarriesPath
#check Question13.Geometry.LinearDescent.Fibres.RemainingPrivateClassPropagation
#check Question13.Geometry.CrucialCoverExistence
#check Question13.Relational.Question13Statement
#check Question13.Relational.OneException
#check Question13.Relational.Question13General
#check Question13.Coh.accepts

#print axioms Question13.Geometry.LinearDescent.Fibres.lastMarkedPin
#print axioms Question13.Geometry.LinearDescent.Fibres.carriedRowProjection
#print axioms Question13.Geometry.LinearDescent.Fibres.carriedTreeProjection
#print axioms Question13.Geometry.LinearDescent.Fibres.rootCarriesSelf
#print axioms Question13.Geometry.LinearDescent.Fibres.carriedRootHull
#print axioms Question13.Geometry.LinearDescent.Fibres.consistentCarriedBox
#print axioms Question13.Geometry.LinearDescent.Fibres.pathsFromMaskedChild
#print axioms Question13.Geometry.LinearDescent.Fibres.pathsFromPrivateHull
#print axioms Question13.Geometry.LinearDescent.Fibres.pathOfBlockedRow
#print axioms Question13.Geometry.LinearDescent.Fibres.synchronizedParentPath
#print axioms Question13.Geometry.LinearDescent.Fibres.privateClassPropagation
#print axioms Question13.Geometry.LinearDescent.Fibres.crucialCoverExistence
#print axioms Question13.Geometry.LinearDescent.Fibres.question13Statement
#print axioms Question13.Geometry.LinearDescent.Fibres.question13General
#print axioms Question13.Geometry.LinearDescent.Fibres.classBox
#print axioms Question13.Geometry.LinearDescent.Fibres.CarriedMask
#print axioms Question13.Geometry.LinearDescent.Fibres.carriedDivisors
#print axioms Question13.Geometry.LinearDescent.Fibres.CarriesPath
#print axioms Question13.Geometry.LinearDescent.Fibres.RemainingPrivateClassPropagation
#print axioms Question13.Geometry.CrucialCoverExistence
#print axioms Question13.Relational.Question13Statement
#print axioms Question13.Relational.OneException
#print axioms Question13.Relational.Question13General
#print axioms Question13.Coh.accepts
