import CoverAudit.ComponentCycles
import CoverAudit.ComponentProjection

/-! Audit of the full-domain component reduction and its exact remaining premise. -/
#check (Question13.Geometry.ForkComponents.remainingCover41_iff_componentCases : Question13.Geometry.RemainingCover41 ↔ Question13.Geometry.ForkComponents.RemainingComponentCases)
#check (Question13.Geometry.ForkComponents.question13General_of_componentCases : Question13.Geometry.ForkComponents.RemainingComponentCases → Question13.Relational.Question13General)
#check Question13.Geometry.ForkComponents.relativeZeroForkAlternative
#check Question13.Geometry.ForkComponents.expansionOfComponentForest
#check Question13.Geometry.ForkComponents.incidentPieceBound
#check Question13.Geometry.ForkComponents.liftComponentQuotients
#check Question13.Geometry.ForkComponents.monolithQuotientShrinks
#check Question13.Geometry.ForkComponents.liftSharedBoundary
#check Question13.Geometry.ForkComponents.quotientProblemEquisatisfiable

#print axioms Question13.Geometry.zeroForkGeometry
#print axioms Question13.Geometry.ForkComponents.adjacentSymm
#print axioms Question13.Geometry.ForkComponents.pieceConnected
#print axioms Question13.Geometry.ForkComponents.adjacentOfEqualFork
#print axioms Question13.Geometry.ForkComponents.relativeRowsConnected
#print axioms Question13.Geometry.ForkComponents.uniformPiece
#print axioms Question13.Geometry.ForkComponents.fullOrMissing
#print axioms Question13.Geometry.ForkComponents.nonemptySortOfUnsat
#print axioms Question13.Geometry.ForkComponents.expansionOfUniform
#print axioms Question13.Geometry.ForkComponents.relativeUniformAlternative
#print axioms Question13.Geometry.ForkComponents.relativeZeroForkAlternative
#print axioms Question13.Geometry.ForkComponents.samePiece
#print axioms Question13.Geometry.ForkComponents.distinguishForks
#print axioms Question13.Geometry.ComponentAssembly.synchronizedMono
#print axioms Question13.Geometry.ComponentAssembly.synchronizedAll
#print axioms Question13.Geometry.ComponentAssembly.minimalConflict
#print axioms Question13.Geometry.ComponentAssembly.MinimalConflict.cycle
#print axioms Question13.Geometry.ComponentAssembly.MinimalConflict.obstructsForest
#print axioms Question13.Geometry.ForkComponents.expansionOrConflict
#print axioms Question13.Geometry.ForkComponents.boundaryForkDifference
#print axioms Question13.Geometry.ForkComponents.primeChildrenWithDifferentForks
#print axioms Question13.Geometry.ForkComponents.remainingCover41_iff_componentCases
#print axioms Question13.Geometry.ForkComponents.question13General_of_componentCases
#print axioms Question13.Geometry.ForkComponents.expansionOfComponentForest
#print axioms Question13.Geometry.ForkComponents.incidentPieceBound
#print axioms Question13.Geometry.ForkComponents.failedSimultaneousRepair
#print axioms Question13.Geometry.ForkComponents.commonValueClosed
#print axioms Question13.Geometry.ForkComponents.interfaceFailure
#print axioms Question13.Geometry.ForkComponents.uniqueTight
#print axioms Question13.Geometry.ForkComponents.replaceRow
#print axioms Question13.Geometry.ForkComponents.liftComponentQuotients
#print axioms Question13.Geometry.ForkComponents.monolithQuotientShrinks
#print axioms Question13.Geometry.ForkComponents.quotientScope
#print axioms Question13.Geometry.ForkComponents.quotientPreserves
#print axioms Question13.Geometry.ForkComponents.liftSharedBoundary
#print axioms Question13.Geometry.ForkComponents.quotientProblemEquisatisfiable
