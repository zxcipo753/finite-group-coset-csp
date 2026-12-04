import CoverAudit.ClassFamily
import CoverAudit.ChildBridges
import CoverAudit.BlockAbsorption
import CoverAudit.AffineAbsorption
import CoverAudit.LinearBlockTrial

/-! Kernel audit of the nested-cover constructions and the finite linear-block trial. -/
#check (Question13.Relational.question13General_of_remainingCover41 :
  Question13.Geometry.RemainingCover41 → Question13.Relational.Question13General)

#print axioms Question13.Geometry.ExpandedAtoms.foldFailure
#print axioms Question13.Geometry.ExpandedAtoms.irreducible
#print axioms Question13.Geometry.ExpandedAtoms.linkedOfMissing
#print axioms Question13.Geometry.missingCoverOfRelativeRows
#print axioms Question13.Geometry.inheritedRelativeCover
#print axioms Question13.Geometry.crucialRowsConnected
#print axioms Question13.Geometry.expansionOfComponent
#print axioms Question13.Geometry.expansionOfRootPaths
#print axioms Question13.Geometry.expansionOfChildBridges
#print axioms Question13.Geometry.privateTrials
#print axioms Question13.Geometry.simultaneousCrucialWeakening
#print axioms Question13.Geometry.criticalPullback
#print axioms Question13.Geometry.retainedCriticalScope
#print axioms Question13.Geometry.fullCriticalRow
#print axioms Question13.Geometry.fullMarkedChild
#print axioms Question13.Geometry.RootBridge.commonValue
#print axioms Question13.Geometry.RootBridge.adjacent
#print axioms Question13.Geometry.TreeReduction.Attachment.preserves
#print axioms Question13.Geometry.ClassGluing.rootProjection
#print axioms Question13.Geometry.ClassGluing.assembleHulls
#print axioms Question13.Geometry.ClassGluing.privateClassFamily
#print axioms Question13.Descent.AbsorbingTrace.meetsForkInBlock
#print axioms Question13.Descent.AbsorbingTrace.affineAbsorberFull
#print axioms Question13.Descent.AbsorbingTrace.affineImageOfAbsorbing
#print axioms Question13.Geometry.LinearBlockTrial.specialWNU
#print axioms Question13.Geometry.LinearBlockTrial.compatible
#print axioms Question13.Geometry.LinearBlockTrial.allConstantSolutions
#print axioms Question13.Geometry.LinearBlockTrial.leastStrictFork
#print axioms Question13.Geometry.LinearBlockTrial.irreducible
#print axioms Question13.Geometry.LinearBlockTrial.linearWitness
#print axioms Question13.Geometry.LinearBlockTrial.equalityFork
#print axioms Question13.Geometry.LinearBlockTrial.notCentralAcrossBlocks
#print axioms Question13.Geometry.LinearBlockTrial.oneConsistent
#print axioms Question13.Geometry.LinearBlockTrial.closedDomains
#print axioms Question13.Geometry.LinearBlockTrial.binaryAbsorption
#print axioms Question13.Geometry.LinearBlockTrial.largeSol
#print axioms Question13.Geometry.LinearBlockTrial.largeOnly
#print axioms Question13.Geometry.LinearBlockTrial.smallUnsolvable
#print axioms Question13.Geometry.LinearBlockTrial.equalityCritical
