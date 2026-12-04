import CoverAudit.RootRepairDescent
import CoverAudit.LinkedComponentRows
import CoverAudit.BoundaryArity
import CoverAudit.BoundaryWindows

/-! Signatures and kernel axioms for the new domain-reduction and boundary results. -/
#check Question13.Geometry.CriticalRectangles.binaryRootRectangle
#check Question13.Geometry.CriticalRectangles.ternaryRootRepair
#check Question13.Geometry.CriticalRectangles.uniformCriticalRepair
#check Question13.Geometry.BoundaryArity.unboundedSharedArity
#check Question13.Geometry.ForkComponents.acceptsWindows
#check Question13.Geometry.CriticalRectangles.nonrectangularTrial

#print axioms Question13.Geometry.CriticalRectangles.subsetCorners
#print axioms Question13.Geometry.CriticalRectangles.cornersClosed
#print axioms Question13.Geometry.CriticalRectangles.cornersSingleton
#print axioms Question13.Geometry.CriticalRectangles.commonCorners
#print axioms Question13.Geometry.CriticalRectangles.cornersMap
#print axioms Question13.Geometry.CriticalRectangles.commonImageSolution
#print axioms Question13.Geometry.CriticalRectangles.rectangularFromImage
#print axioms Question13.Geometry.CriticalRectangles.fullRectangularFromImage
#print axioms Question13.Geometry.CriticalRectangles.primeImageCorners
#print axioms Question13.Geometry.CriticalRectangles.retainedNonrectangular
#print axioms Question13.Geometry.CriticalRectangles.nonrectangularTrial
#print axioms Question13.Geometry.CriticalRectangles.upperRowStrict
#print axioms Question13.Geometry.CriticalRectangles.markedWeaker
#print axioms Question13.Geometry.CriticalRectangles.markedPreserves
#print axioms Question13.Geometry.CriticalRectangles.markedSol
#print axioms Question13.Geometry.CriticalRectangles.criticalInIffMarked
#print axioms Question13.Geometry.CriticalRectangles.absorbingIntersection
#print axioms Question13.Geometry.CriticalRectangles.criticalInOfBoundedRepairs
#print axioms Question13.Geometry.CriticalRectangles.uniformAbsorber
#print axioms Question13.Geometry.CriticalRectangles.uniformCriticalRepair
#print axioms Question13.Geometry.CriticalRectangles.linkedAlternativeImpossible
#print axioms Question13.Geometry.CriticalRectangles.binaryRepairFailure
#print axioms Question13.Geometry.CriticalRectangles.binaryRepairFromSmaller
#print axioms Question13.Geometry.TreeReduction.PairTrials.free
#print axioms Question13.Geometry.TreeReduction.PairTrials.pathToMark
#print axioms Question13.Geometry.TreeReduction.PairTrials.pairOfMarks
#print axioms Question13.Geometry.TreeReduction.PairTrials.profileRealizes
#print axioms Question13.Geometry.TreeReduction.PairTrials.profileMix
#print axioms Question13.Geometry.TreeReduction.PairTrials.ternaryTree
#print axioms Question13.Geometry.TreeReduction.PairTrials.ternaryHull
#print axioms Question13.Geometry.CriticalRectangles.rootHullStrict
#print axioms Question13.Geometry.CriticalRectangles.binaryRootRectangle
#print axioms Question13.Geometry.CriticalRectangles.ternaryRootRepair
#print axioms Question13.Geometry.ComponentPins.widthOnActive
#print axioms Question13.Geometry.ComponentPins.separateAt
#print axioms Question13.Geometry.ComponentPins.pinnedProjection
#print axioms Question13.Geometry.ComponentPins.linkedOrSplit
#print axioms Question13.Geometry.ComponentPins.linkedRowsSaturated
#print axioms Question13.Geometry.BoundaryArity.specialWNU
#print axioms Question13.Geometry.BoundaryArity.subdirect
#print axioms Question13.Geometry.BoundaryArity.compatible
#print axioms Question13.Geometry.BoundaryArity.actualFork
#print axioms Question13.Geometry.BoundaryArity.rectangular
#print axioms Question13.Geometry.BoundaryArity.unboundedSharedArity
#print axioms Question13.Geometry.ForkComponents.windowArity
#print axioms Question13.Geometry.ForkComponents.acceptsWindows
