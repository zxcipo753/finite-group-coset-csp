# Lean certificates for permutation transporters and bounded cohomological width

Version 1.1.0 uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` across **176 verified source files**. The project imports the proof of the order-bounded finite-group decision theorem (`CosetCSP.AllGroups.decides`) directly into the proof of central lifting, verifies the full general WNU reduction (all arities `s ≥ 2`, without assuming idempotence) modulo `RemainingCover41`, and further refines `RemainingCover41` to `RemainingComponentCases` inside Lean.

| Result | Checked statement |
| --- | --- |
| Central lifting, Theorem 2.2 | For finite Mal'tsev sorts with central congruences, compatible constraints of scope at most `r`, domains of size at most `n`, and completeness for the pinned quotient at width `kQ`, the upstairs decision width is `max (kQ + r) (finiteGroupWidth n.factorial r hr)`, importing `CosetCSP.AllGroups.decides` directly. [CentralLinked.lean](CentralLinked.lean) |
| General WNU theorem, Theorem 1.1 | `question13General_of_remainingCover41 : RemainingCover41 → Question13General` covers every finite relational template admitting a one-exception (WNU) polymorphism of any arity `s ≥ 2`, without assuming idempotence (`idempotentDiagonalRetract`, `binaryToQuaternaryWNU`), with SI splitting, crucial weakening, crossing bridges, anchor centrality, identity covers, central retraction, and retained terminal WNU all proved internally. [TemplateRetraction.lean](CoverAudit/TemplateRetraction.lean) · [IdentityExpansion.lean](IdentityExpansion.lean) |
| Component reduction (`RemainingComponentCases`) | Proves `RemainingCover41 ↔ RemainingComponentCases` and `question13General_of_componentCases`: verifies monolith-quotient gluing and equisatisfiability of rectangular fork components without a Mal'tsev operation (`liftSharedBoundary`, `quotientProblemEquisatisfiable`), unconditional expanded covers for acyclic component–variable incidence graphs (`expansionOfComponentForest`), the local bound of at most `2^(|D_x|^2)` incident components per variable (`incidentPieceBound`), and prime-root obstruction elimination. [ComponentBoundary.lean](CoverAudit/ComponentBoundary.lean) · [ComponentProjection.lean](CoverAudit/ComponentProjection.lean) · [ComponentCycles.lean](CoverAudit/ComponentCycles.lean) |
| Critical rectangles, root descent & boundary arity | Proves critical-row rectangularity reflection (`fullRectangularFromImage`), binary-absorbing root descent even when the old witness lies outside the absorbing subuniverse (`binaryRootRectangle`), ternary-absorbing pair-hit repair (`ternaryRootRepair`), bounded-window witness transfer (`acceptsWindows`), and an explicit four-element binary template with unbounded shared component boundaries (`BoundaryArity.unboundedSharedArity`). [CriticalRectangles.lean](CoverAudit/CriticalRectangles.lean) · [RootRepairDescent.lean](CoverAudit/RootRepairDescent.lean) · [BoundaryArity.lean](CoverAudit/BoundaryArity.lean) · [BoundaryWindows.lean](CoverAudit/BoundaryWindows.lean) |
| Noncentral bridges, anchor centrality & universal trees | Crossing bridges across rectangular critical atoms (`bridgeAcross`) compose along linked closed paths into a full-trace self-bridge (`ConnectedForks.properTrace`); special-WNU anchor centrality proves directly that its saturated left projection is a strictly larger congruence satisfying `C(1, ν; δ)` (`ProperTrace.largerCentral`); universal tree attachment represents restriction to every greatest one-consistent hull (`attachUniversalTrees`). [RectangularBridge.lean](RectangularBridge.lean) · [WNUBridgeAnchor.lean](WNUBridgeAnchor.lean) · [TreeAttachment.lean](CoverAudit/TreeAttachment.lean) |

The central chart and coordinate equation are in [CentralCoordinates.lean](CentralCoordinates.lean), the fibre Mal'tsev minor in [CentralMinor.lean](CentralMinor.lean), simultaneous minimum-image retraction in [CentralRetraction.lean](CentralRetraction.lean), and the retained terminal WNU in [RetainedWNU.lean](RetainedWNU.lean).

## Sole remaining external premise

The top-level declaration `question13General_of_remainingCover41` takes one explicit mathematical premise, `Question13.Geometry.RemainingCover41` ([IdentityExpansion.lean](IdentityExpansion.lean#L117))—the full-domain specialization of Zhuk's Theorem 41(1c) ([Zhuk, Section 3.3](https://arxiv.org/html/2404.01080v2#S3.SS3))—which `remainingCover41_iff_componentCases` further refines to `RemainingComponentCases` ([ComponentBoundary.lean](CoverAudit/ComponentBoundary.lean#L82)). Section 5 of the manuscript supplies the mathematical deduction via Zhuk's Theorem 41.

## Certificates and independent verification

All eight standalone proof exports in this directory are verified by both the Lean 4.35.0 default kernel (`leanchecker --from-export`) and the independent Rust checker `nanoda` with zero errors, using only subsets of `propext`, `Classical.choice`, and `Quot.sound` (no `sorry`, `admit`, or `native_decide`):

| Export | Declarations | Scope & highlighted targets | Transcripts |
| --- | --- | --- | --- |
| [question13-component-reduction.ndjson.gz](question13-component-reduction.ndjson.gz) | 34,937 (0 errors) | Deepest full-stack certificate: `RemainingCover41 ↔ RemainingComponentCases`, `question13General_of_componentCases`, `liftSharedBoundary`, `quotientProblemEquisatisfiable`, `expansionOfComponentForest`, `incidentPieceBound` (36 targets) | [component-audit.txt](component-audit.txt) · [component-kernel.txt](component-kernel.txt) · [component-nanoda.txt](component-nanoda.txt) |
| [question13-cover-linked.ndjson.gz](question13-cover-linked.ndjson.gz) | 33,880 (0 errors) | Primary cover certificate: `centralLifting_linked`, `CosetCSP.AllGroups.decides`, `question13General_of_remainingCover41` (all `s ≥ 2`, non-idempotent), `ProperTrace.largerCentral`, `crucialWeakening`, `identityExpansion`, `attachUniversalTrees` | [cover-audit.txt](cover-audit.txt) · [cover-kernel.txt](cover-kernel.txt) · [cover-nanoda.txt](cover-nanoda.txt) |
| [question13-rectangles-absorption.ndjson.gz](question13-rectangles-absorption.ndjson.gz) | 12,578 (0 errors) | Critical-row rectangularity reflection, `binaryRootRectangle`, `ternaryRootRepair`, `acceptsWindows`, `BoundaryArity.unboundedSharedArity` (46 targets) | [repair-audit.txt](repair-audit.txt) · [repair-kernel.txt](repair-kernel.txt) · [repair-nanoda.txt](repair-nanoda.txt) |
| [question13-prime-root.ndjson.gz](question13-prime-root.ndjson.gz) | 34,078 (0 errors) | Prime-root cover reduction (`RemainingCover41 ↔ RemainingOutsidePrimeRoot`), `rectangularAtoms_of_malcev`, `mixedProjectionExact` (38 targets) | [prime-root-audit.txt](prime-root-audit.txt) · [prime-root-kernel.txt](prime-root-kernel.txt) · [prime-root-nanoda.txt](prime-root-nanoda.txt) |
| [question13-centralizer-factors.ndjson.gz](question13-centralizer-factors.ndjson.gz) | 13,667 (0 errors) | Fork commutator, nonabelian monoliths in forks, `commonNoncentralFactor`, `centralizerQuotientIso`, `MixedProjectionTrial` (24 targets) | [factor-audit.txt](factor-audit.txt) · [factor-kernel.txt](factor-kernel.txt) · [factor-nanoda.txt](factor-nanoda.txt) |
| [question13-structural-branches.ndjson.gz](question13-structural-branches.ndjson.gz) | 7,453 (0 errors) | Expanded irreducibility, `simultaneousCrucialWeakening`, `ClassGluing.privateClassFamily`, `affineAbsorberFull`, `LinearBlockTrial` (39 targets) | [structural-audit.txt](structural-audit.txt) · [structural-kernel.txt](structural-kernel.txt) · [structural-nanoda.txt](structural-nanoda.txt) |
| [question13-absorption.ndjson.gz](question13-absorption.ndjson.gz) | 3,727 (0 errors) | Sortwise absorbing lift at linked critical rectangular subsystems: `connectedAbsorbingLift`, `commonAbsorber` | [absorption-nanoda.txt](absorption-nanoda.txt) |
| [question13-linked.ndjson.gz](question13-linked.ndjson.gz) | 33,388 (0 errors) | Baseline v1.1.0 linked export: `centralLifting_linked`, `question13_of_cover_reduction`, 59 axiom queries | [signatures.txt](signatures.txt) · [axioms.txt](axioms.txt) · [kernel.txt](kernel.txt) · [nanoda.txt](nanoda.txt) |

All file checksums, target lists, and kernel receipts are recorded in [verification.json](verification.json).

### Offline replay

With Python 3 and Lean 4.35.0 installed, verify the baseline export and 102 core sources from this directory with:

```sh
python3 check.py
```

Use `--bin-dir PATH` for a custom toolchain location or `--inputs-only` to verify baseline checksums without replay. Any additional export (for example, the 34,937-declaration component-reduction export, the 33,880-declaration cover export, or the 12,578-declaration rectangle/absorption export) replays with the same two commands:

```sh
gzip -dc question13-component-reduction.ndjson.gz > question13-component-reduction.ndjson
leanchecker --from-export question13-component-reduction.ndjson
nanoda_bin component-nanoda.json

gzip -dc question13-cover-linked.ndjson.gz > question13-cover-linked.ndjson
leanchecker --from-export question13-cover-linked.ndjson
nanoda_bin cover-nanoda.json

gzip -dc question13-rectangles-absorption.ndjson.gz > question13-rectangles-absorption.ndjson
leanchecker --from-export question13-rectangles-absorption.ndjson
nanoda_bin repair-nanoda.json
```

To rebuild from the Lean sources using Lake with the pinned Mathlib cache:

```sh
lake exe cache get
lake build +Audit +CoverAudit
```

The project imports the finite-group source in [formal](../../formal/) and Goel's pinned upstream library in [sources/upstream-v2.00](../../sources/upstream-v2.00/). The [original group certificate](https://doi.org/10.5281/zenodo.24773877) is also independently replayable.
