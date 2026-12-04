# Lean 4.35.0 formalization and verification for MFCS 2022 Question 13

This directory contains the unconditional Lean 4.35.0 formalization of Theorem 1.1 (*Permutation transporters and bounded cohomological width*, Version 2.0.1, 5 December 2026), resolving Adam Ó Conghaile's MFCS 2022 Question 13 in full generality with **zero external structural hypotheses**.

## Final unconditional certificate (`v2.0.1`)

- **Top-level theorems**: `Question13.Relational.mfcs2022Question13 : MFCSQuestion13` and `Question13.Relational.decidesByDeletionRounds` in [CoverAudit/PaperQuestion13.lean](CoverAudit/PaperQuestion13.lean).
- **Coverage**: Every finite relational template of finite signature admitting a weak near-unanimity (one-exception) polymorphism of any arity `s ≥ 2` (without assuming idempotence), aligned directly with the greatest fixed point and finite iterative deletion rounds of Ó Conghaile's Definition 4 ([CoverAudit/PaperFixedPoint.lean](CoverAudit/PaperFixedPoint.lean)).
- **Noncentral cover closure**: [CoverAudit/SynchronizedRootPaths.lean](CoverAudit/SynchronizedRootPaths.lean) proves `crucialCoverExistence : CrucialCoverExistence` unconditionally via carried-divisor class boxes and cycle-consistent synchronized root-path bridges (`MissingCover` in [GeometricCover.lean](GeometricCover.lean) and single-pin descent `onePinFromCover` in [CoverIncidences.lean](CoverIncidences.lean)), bypassing the stronger standalone global-cruciality formulation `RemainingCover41`.
- **Self-contained export**: `question13-mfcs.ndjson.gz` (attached in the release archive `question13-source-and-verification-v2.0.1.zip` on GitHub Releases and [Zenodo](https://doi.org/10.5281/zenodo.24788909)):
  - Compressed SHA-256: `0de32c15450da0900bf11a91a6c860e4da171d3ce1c8d1f1de694654bf0e9c93`
  - Uncompressed SHA-256: `34ab2d52952eee4abca04f520beba48db1425a4836db600b05cb397627ae7bed`
  - Checked with **0 errors** across **35,041 declarations** by both the Lean 4.35.0 default kernel (`leanchecker --from-export`) and the independent Rust checker `nanoda`.
  - Transcripts and manifest: [mfcs-audit.txt](mfcs-audit.txt) · [mfcs-kernel.txt](mfcs-kernel.txt) · [mfcs-nanoda.txt](mfcs-nanoda.txt) · [mfcs-nanoda.json](mfcs-nanoda.json) · [verification.json](verification.json).
- **Axiom whitelist**: The audited headline theorems (`mfcs2022Question13`, `decidesByDeletionRounds`, `question13`, `crucialCoverExistence`, `privateClassPropagation`, `acceptsDefinition4_iff`, `rounds_stabilize`) depend solely on the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Core specification definitions (`Hom`, `OneException`, `PreservesTemplate`) depend on no axioms at all. Zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
- **Source file inventory and upstream attribution**: The release archive includes **295** `.lean` files: **294** form the complete transitive local import closure of `CoverAudit/PaperQuestion13.lean` and `CoverAudit/PaperQuestion13Checks.lean` (comprising **62** verbatim upstream files from Dave Goel's pinned `v2.00` finite-group coset library at commit `4421af5c27cd992cf85ad3bc7535fc46b301b4c7` under Apache-2.0 in [sources/upstream-v2.00](../../sources/upstream-v2.00/), the unrestricted finite-group extension in [formal](../../formal/), and the Question 13 formalization in this directory), plus **1** standalone earlier note (`follow-up/question13-transporters/PinnedTransport.lean`). External dependencies are pinned via `lake-manifest.json` (Lean 4.35.0, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).

### Offline replay of the final unconditional certificate

After unpacking `question13-source-and-verification-v2.0.1.zip`, run the following commands in `follow-up/question13-formal` with Lean 4.35.0's `leanchecker` and a compatible `nanoda_bin`:

```sh
gzip -dc question13-mfcs.ndjson.gz > question13-mfcs.ndjson
leanchecker --from-export question13-mfcs.ndjson
nanoda_bin mfcs-nanoda.json
```

To rebuild from the Lean sources using Lake with the pinned Mathlib cache:

```sh
lake exe cache get
lake build +Audit +CoverAudit
```

## Key module map

| Component | Module(s) | Verified statement |
| --- | --- | --- |
| Definition 4 fixed point & deletion rounds | [CoverAudit/PaperFixedPoint.lean](CoverAudit/PaperFixedPoint.lean) | Monotone deletion operator, finite stabilization (`rounds_stabilize`), and exact equivalence with stable families (`acceptsDefinition4_iff`). |
| Central coordinates & lifting | [CentralCoordinates.lean](CentralCoordinates.lean) · [CentralLinked.lean](CentralLinked.lean) | Abelian fibre coordinates (`Central.Algebra.coord_m`), row equations (`Central.Affine.row_iff`), permutation transporter cosets, and `centralLifting_linked` importing `CosetCSP.AllGroups.decides`. |
| Fibre minor, central retraction & retained WNU | [CentralMinor.lean](CentralMinor.lean) · [CentralRetraction.lean](CentralRetraction.lean) · [RetainedWNU.lean](RetainedWNU.lean) | Special-WNU minor acts as Mal'tsev on central classes; minimum-image retraction constructs `m` and preserves the quotient WNU. |
| Missing-value cover & synchronized root paths | [GeometricCover.lean](GeometricCover.lean) · [CoverIncidences.lean](CoverIncidences.lean) · [WNUBridgeAnchor.lean](WNUBridgeAnchor.lean) · [CoverAudit/SynchronizedRootPaths.lean](CoverAudit/SynchronizedRootPaths.lean) | Carried-divisor class boxes and cycle-consistent synchronized root paths prove `crucialCoverExistence`, yielding `ProperTrace.largerCentral`, `foldOfIncidences`, and `onePinFromCover`. |
| Unconditional Question 13 | [CoverAudit/PaperQuestion13.lean](CoverAudit/PaperQuestion13.lean) · [CoverAudit/PaperQuestion13Checks.lean](CoverAudit/PaperQuestion13Checks.lean) | `mfcs2022Question13` and `decidesByDeletionRounds` for all finite WNU templates of arity `s ≥ 2` (non-idempotent allowed), zero external premises. |

## Historical intermediate certificates (`v1.1.0`)

Earlier intermediate proof exports created during development—before `SynchronizedRootPaths.lean` discharged `CrucialCoverExistence` unconditionally—remain archived in this directory for provenance (along with the legacy v1.1.0 baseline replay script `check.py` for the 33,388-declaration `question13-linked.ndjson.gz` export). None of the conditional hypotheses below (`RemainingCover41`, `RemainingComponentCases`) are assumed by the final unconditional theorem `mfcs2022Question13`.

| Historical export | Declarations | Historical milestone | Transcripts |
| --- | --- | --- | --- |
| [question13-component-reduction.ndjson.gz](question13-component-reduction.ndjson.gz) | 34,937 (0 errors) | Intermediate component reduction (`RemainingCover41 ↔ RemainingComponentCases`) | [component-audit.txt](component-audit.txt) · [component-kernel.txt](component-kernel.txt) · [component-nanoda.txt](component-nanoda.txt) |
| [question13-cover-linked.ndjson.gz](question13-cover-linked.ndjson.gz) | 33,880 (0 errors) | Intermediate cover certificate (`question13General_of_remainingCover41`, `ProperTrace.largerCentral`) | [cover-audit.txt](cover-audit.txt) · [cover-kernel.txt](cover-kernel.txt) · [cover-nanoda.txt](cover-nanoda.txt) |
| [question13-rectangles-absorption.ndjson.gz](question13-rectangles-absorption.ndjson.gz) | 12,578 (0 errors) | Critical-row rectangularity reflection, `binaryRootRectangle`, `ternaryRootRepair` | [repair-audit.txt](repair-audit.txt) · [repair-kernel.txt](repair-kernel.txt) · [repair-nanoda.txt](repair-nanoda.txt) |
| [question13-prime-root.ndjson.gz](question13-prime-root.ndjson.gz) | 34,078 (0 errors) | Prime-root cover reduction (`RemainingCover41 ↔ RemainingOutsidePrimeRoot`) | [prime-root-audit.txt](prime-root-audit.txt) · [prime-root-kernel.txt](prime-root-kernel.txt) · [prime-root-nanoda.txt](prime-root-nanoda.txt) |
| [question13-centralizer-factors.ndjson.gz](question13-centralizer-factors.ndjson.gz) | 13,667 (0 errors) | Fork commutator and nonabelian monoliths in forks | [factor-audit.txt](factor-audit.txt) · [factor-kernel.txt](factor-kernel.txt) · [factor-nanoda.txt](factor-nanoda.txt) |
| [question13-structural-branches.ndjson.gz](question13-structural-branches.ndjson.gz) | 7,453 (0 errors) | Expanded irreducibility, `simultaneousCrucialWeakening`, `privateClassFamily` | [structural-audit.txt](structural-audit.txt) · [structural-kernel.txt](structural-kernel.txt) · [structural-nanoda.txt](structural-nanoda.txt) |
| [question13-absorption.ndjson.gz](question13-absorption.ndjson.gz) | 3,727 (0 errors) | Sortwise absorbing lift at linked critical rectangular subsystems | [absorption-nanoda.txt](absorption-nanoda.txt) |
| [question13-linked.ndjson.gz](question13-linked.ndjson.gz) | 33,388 (0 errors) | Baseline v1.1.0 linked export (replayed by `python3 check.py`) | [signatures.txt](signatures.txt) · [axioms.txt](axioms.txt) · [kernel.txt](kernel.txt) · [nanoda.txt](nanoda.txt) |

The [original unrestricted finite-group certificate](https://doi.org/10.5281/zenodo.24773877) is also independently replayable.
