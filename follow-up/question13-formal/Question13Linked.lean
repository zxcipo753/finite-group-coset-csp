import CentralLinked
import RetainedWNU

namespace Question13.Induction

/-- The group proof is supplied by direct import. The external structural
reduction retains its original quantifiers in this theorem. -/
theorem question13_of_cover_reduction (reduce : WNUStructuralReduction) :
    Relational.Question13Statement :=
  question13_of_structural_reduction CosetCSP.AllGroups.decides reduce

end Question13.Induction
