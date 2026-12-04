# Lean certificates for permutation transporters and bounded cohomological width

Version 1.1.0 uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The project imports the proof of the order-bounded finite-group decision theorem (`CosetCSP.AllGroups.decides`) directly into the proof of central lifting, and verifies the full general WNU reduction (all arities `s ≥ 2`, without assuming idempotence) modulo the single expanded-covering premise `RemainingCover41`.

| Result | Checked statement |
| --- | --- |
| Central lifting, Theorem 2.2 | For finite Mal'tsev sorts with central congruences, compatible constraints of scope at most `r`, domains of size at most `n`, and completeness for the pinned quotient at width `kQ`, the upstairs decision width is `max (kQ + r) (finiteGroupWidth n.factorial r hr)`. The group width and its correctness come from the imported theorem `CosetCSP.AllGroups.decides`. [CentralLinked.lean](CentralLinked.lean) |
| General WNU theorem, Theorem 1.1 | `question13General_of_remainingCover41 : RemainingCover41 → Question13General` covers every finite relational template admitting a one-exception (WNU) polymorphism of any arity `s ≥ 2`, without assuming idempotence. Diagonal core retraction (`idempotentDiagonalRetract`) and the binary-to-quaternary upgrade (`binaryToQuaternaryWNU`) formalize Lemma 5.1 at the same width, while SI splitting, crucial weakening, crossing bridges, anchor centrality, the identity-cover case, central retraction, and retained terminal WNU are all verified internally. [TemplateRetraction.lean](CoverAudit/TemplateRetraction.lean) · [IdentityExpansion.lean](IdentityExpansion.lean) · [ZhukCoverLinked.lean](ZhukCoverLinked.lean) |
| Noncentral bridges and anchor centrality | Crossing bridges across rectangular critical atoms (`bridgeAcross`) compose along linked closed paths into a full-trace self-bridge (`ConnectedForks.properTrace`). For a special WNU, its saturated left projection is proved directly to be a strictly larger congruence satisfying `C(1, ν; δ)` (`ProperTrace.largerCentral`), without invoking linearity or prime-labelled defect tables. [RectangularBridge.lean](RectangularBridge.lean) · [LinkedIncidences.lean](LinkedIncidences.lean) · [WNUBridgeAnchor.lean](WNUBridgeAnchor.lean) |
| Universal tree attachment & binary hull | One finite expanded cover simultaneously represents restriction to every greatest one-consistent hull (`attachUniversalTrees`), preserving full assignments on the original variables; binary absorbing restrictions preserve nonemptiness and satisfiability (`binaryAbsorbingHull`, `binarySolutionCriterion`). [TreeAttachment.lean](CoverAudit/TreeAttachment.lean) · [BinaryReduction.lean](CoverAudit/BinaryReduction.lean) |
| Companion absorbing lift | At any linked, connected subsystem of critical rectangular incidences under sortwise absorbing domain restrictions, a common absorbing term is assembled across sorts (`commonAbsorber`) and large-domain solutions lift into the restricted domain (`connectedAbsorbingLift`). [CriticalAbsorption.lean](CoverAudit/CriticalAbsorption.lean) |

The central chart and coordinate equation are in [CentralCoordinates.lean](CentralCoordinates.lean). The direct WNU minor on central classes is in [CentralMinor.lean](CentralMinor.lean). Simultaneous minimum-image retraction and the retained WNU on the terminal core are in [CentralRetraction.lean](CentralRetraction.lean) and [RetainedWNU.lean](RetainedWNU.lean). The earlier baseline interface `WNUStructuralReduction → Question13Statement` is preserved in [Question13Linked.lean](Question13Linked.lean) and [StructuralBoundary.lean](StructuralBoundary.lean).

## Sole remaining external premise

The top-level declaration `Question13.Relational.question13General_of_remainingCover41` takes one explicit mathematical premise, `Question13.Geometry.RemainingCover41` ([IdentityExpansion.lean](IdentityExpansion.lean#L117)): given a finite, cycle-consistent, irreducible, crucial special-WNU instance lacking an identity-cover candidate, there exists a crucial expanded covering containing a linked, algebraically connected missing-value subsystem. This is the full-domain specialization of Zhuk's Theorem 41(1c) ([Zhuk, Section 3.3](https://arxiv.org/html/2404.01080v2#S3.SS3)). The paper's Section 5 supplies the mathematical proof via Zhuk's Theorem 41.

## Certificates and independent verification

Three standalone exports in this directory are verified by both the Lean 4.35.0 default kernel (`leanchecker --from-export`) and the independent Rust checker `nanoda`, using only subsets of the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` (with no `sorry`, `admit`, or `native_decide`):

| Export | Declarations | Targets & scope | Transcripts |
| --- | --- | --- | --- |
| [question13-cover-linked.ndjson.gz](question13-cover-linked.ndjson.gz) | 33,880 (0 errors) | Primary certificate: `centralLifting_linked`, `CosetCSP.AllGroups.decides`, `question13General_of_remainingCover41`, `ProperTrace.largerCentral`, `crucialWeakening`, `identityExpansion`, `attachUniversalTrees` | [cover-audit.txt](cover-audit.txt) · [cover-kernel.txt](cover-kernel.txt) · [cover-nanoda.txt](cover-nanoda.txt) |
| [question13-absorption.ndjson.gz](question13-absorption.ndjson.gz) | 3,727 (0 errors) | Companion certificate: `connectedAbsorbingLift`, `criticalAbsorbingLift`, `commonAbsorber`, `splitAbsorbingLift` | [absorption-nanoda.txt](absorption-nanoda.txt) |
| [question13-linked.ndjson.gz](question13-linked.ndjson.gz) | 33,388 (0 errors) | Baseline linked certificate: `centralLifting_linked`, `question13_of_cover_reduction`, 59 axiom queries | [signatures.txt](signatures.txt) · [axioms.txt](axioms.txt) · [kernel.txt](kernel.txt) · [nanoda.txt](nanoda.txt) |

All file checksums, target lists, and kernel receipts are recorded in [verification.json](verification.json).

### Offline replay

With Python 3 and the Lean 4.35.0 distribution installed, run the following from this directory (keeping the source tree in its original layout):

```sh
python3 check.py
```

Use `--bin-dir PATH` to select the toolchain binaries or `--inputs-only` to verify the baseline checksums without replay. To replay the primary 33,880-declaration cover certificate and the 3,727-declaration absorption certificate directly with the same Lean 4.35.0 toolchain and `nanoda_bin`:

```sh
gzip -dc question13-cover-linked.ndjson.gz > question13-cover-linked.ndjson
leanchecker --from-export question13-cover-linked.ndjson
nanoda_bin cover-nanoda.json

gzip -dc question13-absorption.ndjson.gz > question13-absorption.ndjson
leanchecker --from-export question13-absorption.ndjson
nanoda_bin absorption-nanoda.json
```

To rebuild from the Lean sources using Lake with the pinned Mathlib cache:

```sh
lake exe cache get
lake build +Audit +CoverAudit
```

The project imports the finite-group source in [formal](../../formal/) and Goel's pinned upstream library in [sources/upstream-v2.00](../../sources/upstream-v2.00/). The [original group certificate](https://doi.org/10.5281/zenodo.24773877) is also independently replayable.
