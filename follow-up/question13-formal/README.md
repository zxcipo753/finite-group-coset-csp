# Lean certificate for permutation transporters and bounded cohomological width

Version 1.1.0 uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The project imports the proof of the order-bounded finite-group decision theorem directly into the proof of central lifting.

| Result | Checked statement |
| --- | --- |
| Central lifting, Theorem 2.2 | For finite Mal'tsev sorts with central congruences, compatible constraints of scope at most `r`, domains of size at most `n`, and correctness for the pinned quotient at width `kQ`, the upstairs decision width is `max (kQ + r) (finiteGroupWidth n.factorial r hr)`. The group width and its correctness come from the imported theorem `CosetCSP.AllGroups.decides`. [CentralLinked.lean](CentralLinked.lean) |
| General WNU conclusion, Theorem 1.1 | A proof of `WNUStructuralReduction` implies the quantified finite-template result. The project supplies the induction, the central residual argument, and several steps of the noncentral descent. Producing the structural reduction from arbitrary accepted unsatisfiable special-WNU instances remains a separate mathematical input. [Question13Linked.lean](Question13Linked.lean) · [StructuralBoundary.lean](StructuralBoundary.lean) |
| Label relations for bridges | Two pairs sharing a label give a full-trace self-bridge. The anchor contains every pair in the label projection. The term-matrix argument then gives centrality modulo the fork for each congruence contained in that projection. [DefectBridge.lean](DefectBridge.lean) · [BridgeTrace.lean](BridgeTrace.lean) |

The central chart and its coordinate equation are in [CentralCoordinates.lean](CentralCoordinates.lean). The direct WNU minor on central classes is in [CentralMinor.lean](CentralMinor.lean). The retained WNU on the terminal core is in [RetainedWNU.lean](RetainedWNU.lean). The pin from a given cover and the reducible projected-subsystem result are in [CoverIncidences.lean](CoverIncidences.lean) and [ProjectedSubsystem.lean](ProjectedSubsystem.lean).

## Verification

The Lean kernel and the independent Rust checker nanoda accepted the same export. Nanoda checked 33,388 declarations. The 59 axiom queries use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. A theorem-parameter obligation is visible in the theorem type even if its axiom list contains only those constants. [Actual signatures](signatures.txt) · [All axiom queries](axioms.txt) · [Lean kernel](kernel.txt) · [nanoda](nanoda.txt) · [Checksums](verification.json)

With Python 3 and the Lean 4.35.0 distribution installed, run the following from this directory. Keep the source tree from the archive in its original layout. The standalone export contains the complete dependency closure and can be replayed offline.

```sh
python3 check.py
```

Use `--bin-dir PATH` to select the toolchain binaries or `--inputs-only` to verify checksums without replay. To build from the Lean sources using Lake, populate the pinned Mathlib cache and compile the audit target.

```sh
lake exe cache get
lake build +Audit
```

The project imports the finite-group source in [formal](../../formal/) and Goel's pinned upstream library in [sources/upstream-v2.00](../../sources/upstream-v2.00/). The [original group certificate](https://doi.org/10.5281/zenodo.24773877) is also independently replayable.
