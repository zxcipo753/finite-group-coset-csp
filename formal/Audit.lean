import CosetAll

#print CosetCSP.Instance.Accepts
#print CosetCSP.CohSolves
#check CosetCSP.Instance.IsCohFamily
#print axioms CosetCSP.AllGroups.image_all_kernels
#print axioms CosetCSP.AllGroups.noncentralInstance
#print axioms CosetCSP.AllGroups.closedFamilies
#print axioms CosetCSP.AllGroups.completenessOfOrderBound
#print axioms CosetCSP.AllGroups.allFiniteGroups
#print axioms CosetCSP.AllGroups.decides
#check CosetCSP.AllGroups.decides

/- Two instantiations with arbitrary degree or dimension. A quotient of a
matrix subgroup covers the passage from an isometry group to its projective image. -/
open CosetCSP in
example (m r : ℕ) (hr : 1 ≤ r) :
    ∃ k, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* alternatingGroup (Fin m))) r k :=
  AllGroups.allFiniteGroups _ r hr

open CosetCSP in
example (F : Type) [Field F] [Fintype F] (d r : ℕ)
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin d) F)) (N : Subgroup S) [N.Normal]
    (hr : 1 ≤ r) : ∃ k, CohSolves (fun (K : Type) [Group K] =>
      Nonempty (K ≃* (S ⧸ N))) r k :=
  AllGroups.allFiniteGroups _ r hr
