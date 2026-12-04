import Question13Linked
import DefectBridge
import ProjectedSubsystem
import CoverIncidences
import Normalization
import SmallerCatalogues
import Splitting
import SubdirectQuotients

#print axioms Question13.Central.matrix_iff_termsCentral
#print axioms Question13.Central.Algebra.chart
#print axioms Question13.Central.Algebra.coord_m
#print axioms Question13.Central.Rows.primitiveRow
#print axioms Question13.Central.Rows.primitiveLaw
#print axioms Question13.Coh.Family.slice
#print axioms Question13.Coh.trueProjection
#print axioms Question13.MinimumImage.CoreWord.support_perm
#print axioms Question13.Central.Encoding.encoded
#print axioms Question13.Central.Encoding.decoded
#print axioms Question13.centralLifting
#print axioms Question13.GroupInterface.accepts_iff_pack
#print axioms Question13.GroupInterface.groupWidth_of_decides
#print axioms Question13.Coh.chooseCore
#print axioms Question13.Retraction.retractToMalcev
#print axioms Question13.Retraction.terminalQuotient
#print axioms Question13.Retraction.uniformCentralStep
#print axioms Question13.Coh.fixpoint_closed
#print axioms Question13.Coh.Normalize.full
#print axioms Question13.Coh.Normalize.compatible
#print axioms Question13.Descent.Congruence.separating
#print axioms Question13.Descent.Congruence.factorCount
#print axioms Question13.Coh.Split.transfer
#print axioms Question13.Coh.Split.solutions
#print axioms Question13.Coh.Split.arity
#print axioms Question13.Descent.noncentralMonolith
#print axioms Question13.Descent.onePinFromCover
#print axioms Question13.Relational.sol_iff_hom
#print axioms Question13.Induction.smaller_of_commonTerm
#print axioms Question13.Induction.size_one
#print axioms Question13.Induction.fixedTemplate
#print axioms Question13.Induction.cardinalInduction
#print axioms Question13.Induction.question13_of_structural_inputs
#print axioms Question13.Induction.commonTerms_of_finiteMalcev
#print axioms Question13.Induction.question13_of_finite_algebra_inputs
#print axioms Question13.Relational.legal_iff_partialHom
#print axioms Question13.Special.preprocess
#print axioms Question13.Special.exceptionOnClass
#print axioms Question13.Special.commonLayers
#print axioms Question13.Descent.FullTrace.centralMod
#print axioms Question13.Descent.incidencesOfBridges
#print axioms Question13.Paths.closedPattern
#print axioms Question13.Paths.reducibleSlice
#print axioms Question13.Paths.familyFull
#print axioms Question13.Paths.smallerObstruction
#print axioms Question13.Induction.centralResidual_suffices
#print axioms Question13.Induction.question13_of_wnu_reduction
#print axioms Question13.Retraction.terminalQuotientWithShape
#print axioms Question13.Induction.retained
#print axioms Question13.Induction.preventsCentral
#print axioms Question13.Induction.question13_of_structural_reduction

example : Question13.GroupInterface.DecisionStatement →
    Question13.Induction.WNUStructuralReduction → Question13.Relational.Question13Statement :=
  Question13.Induction.question13_of_structural_reduction

#print axioms CosetCSP.AllGroups.decides
#print axioms Question13.finiteGroupWidth_spec
#print axioms Question13.centralLifting_linked
#print axioms Question13.Descent.DefectTable.shared_saturated
#print axioms Question13.Descent.DefectTable.exact_anchors
#print axioms Question13.Descent.DefectTable.central
#print axioms Question13.Descent.incidencesOfLabels
#print axioms Question13.Induction.question13_of_cover_reduction

example : Question13.Induction.WNUStructuralReduction → Question13.Relational.Question13Statement :=
  Question13.Induction.question13_of_cover_reduction
