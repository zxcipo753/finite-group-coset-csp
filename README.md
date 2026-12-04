# Cohomological consistency on cosets of arbitrary finite groups

**Theorem.** For every group-order bound `n` and every arity bound `r ≥ 1`, there is a width `k ≥ r` such that a finite coset instance with variable groups of order at most `n` is accepted by cohomological `k`-consistency exactly when it has a solution. The bound is independent of the number of variables and constraints.

[Manuscript (PDF)](proof/finite-group-cosets.pdf) · [LaTeX source](proof/finite-group-cosets.tex) · [Lean theorem](formal/CosetAll/Completeness.lean) · [Kernel transcript](verification/replay.log)

## Proof and attribution

The new step treats a noncentral elementary abelian minimal normal subgroup. On an irreducible quotient of the obstruction space, a crossed homomorphism has the same image on the selected coordinate action kernel as on the intersection of all coordinate action kernels. The equal indices come from surjectivity onto the same finite action group. Pinning one coordinate therefore suffices for this step, even when the number of distinct kernels grows with the instance. The proof uses Goel's solvable, subdirect, central and nonabelian-monolith results and his lemmas on pinning, quotient solutions and discrepancies. The group-order induction covers groups of arbitrary alternating degree and classical rank. The classification of finite simple groups is unnecessary.

| Result | Location |
| --- | --- |
| Integer weights, local restrictions, individual pins, fixpoint and acceptance | [Goel's definitions](sources/upstream-v2.00/lean/CosetCSP/Defs/Coh.lean) |
| Cocycles on intersected action kernels, including the lemma as stated in the manuscript | [KernelImages.lean](formal/CosetAll/KernelImages.lean) |
| Lifting in the full pinned coset instance, using the upstream discrepancy representation | [KernelPeeling.lean](formal/CosetAll/KernelPeeling.lean) |
| Class induction, finite group representatives, and the equivalence with satisfiability | [Completeness.lean](formal/CosetAll/Completeness.lean) |
| Printed theorem, axiom queries, arbitrary alternating degree, and arbitrary projective quotients of matrix subgroups | [Audit.lean](formal/Audit.lean) |

The papers by Dave Goel are archived here in the versions dated 2 December 2026. His complete v2.00 Lean source tree and Apache-2.0 license are included. All 138 vendored files were compared with the Git blobs at commit `4421af5c27cd992cf85ad3bc7535fc46b301b4c7`. [Solvable groups](https://hexagonmath.org/2612.00186v2) · [Expanded paper](https://hexagonmath.org/2611.01494v3) · [Upstream source](https://github.com/david44hello/paper_cohomological-k-consistency-group-csps/tree/v2.00/lean) · [Source inventory](verification/upstream.json)

## Replay the proof certificate

The compressed export includes the declarations of the full order-bounded decision theorem, the fixed-group theorem, the manuscript's kernel-intersection lemma, and their transitive dependencies. It can be checked offline using Python and the Lean 4.35.0 toolchain binaries. From this directory run

```sh
python3 verification/replay.py
```

Use `--bin-dir PATH` for a custom toolchain location. The script checks the uncompressed digest, the names of the requested theorems and the exact axiom declarations. It then invokes the standard export checker and the independent Rust checker nanoda with a three-axiom allowlist. On the supplied export, nanoda checks 32,607 declarations. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Source build receipt](verification/source-build.json) · [Axiom queries](verification/axioms.log) · [Certificate](verification/finite-group-cosets.ndjson.gz) · [Standalone replay](verification/replay.py)

Run the replay with the `--show-spec` option to print the definitions of the integer weights, restriction, pinning and acceptance, and the quantified decision theorem directly from the checked export. [Certified definitions](verification/certified-spec.txt)

## Rebuild from source

The project pins Lean 4.35.0 and the Mathlib revision recorded in Goel's lockfile. On a fresh checkout with elan and the toolchain available, use

```sh
cd formal
lake exe cache get
lake build CosetAll
lake env lean Audit.lean
```

The recorded local source verification compiled the transitive Goel modules and the new files directly with the pinned Lean executable and cached Mathlib objects. The standalone replay checks the exported proof terms including their Mathlib dependencies. The manuscript compiles with `tectonic proof/finite-group-cosets.tex` from the project root. The probes run using Python, NumPy and NetworkX. Each has a saved JSON result. [Finite-field and graph probes](probes/thresholds_and_twists.py) · [Cocycle enumeration](probes/kernel_intersections.py) · [Perfect ambient group](probes/perfect_kernel.py) · [Failure with unequal kernel indices](probes/unequal_kernel_indices.py)

## Scope

The result answers the finite-group coset case of Ó Conghaile's Question 13. Other tractable templates are outside the theorem. The width is existential, and no sharp numerical estimate is claimed. If width must be independent of primitive arity, the trivial group is the only finite group for which such a width exists. For each nontrivial group and each proposed width, two disjoint product fibers in a cyclic subgroup give an unsatisfiable accepted instance on one scope of size one greater than the width. Both relations have identical full projections inside the cyclic subgroup on every proper subset. The manuscript proves this separate quantifier statement in Proposition 4. The Lean certificate covers the fixed-arity classification of Theorem 1. [Original question and algorithm](https://doi.org/10.4230/LIPIcs.MFCS.2022.75)

## Follow-up results: unconditional resolution of Question 13

Building directly on the unrestricted finite-group coset theorem above, Qian Peng and Peiwei Wu establish bounded cohomological width for every finite relational template admitting a weak near-unanimity polymorphism (unconditionally resolving Ó Conghaile's Question 13, including binary and non-idempotent polymorphisms and direct alignment with MFCS 2022 Definition 4 deletion rounds) in *Permutation transporters and bounded cohomological width* (Version 2.0.1, 5 December 2026; concept DOI [doi:10.5281/zenodo.24788909](https://doi.org/10.5281/zenodo.24788909)). The complete proof (`Question13.Relational.mfcs2022Question13` and `decidesByDeletionRounds`) is formally verified with zero external structural hypotheses across 294 Lean 4.35.0 source files in the transitive local import closure (extending and incorporating 62 verbatim files from Goel's upstream library) and independently checked by both the Lean default kernel and `nanoda` across 35,041 declarations (zero errors; headline theorems use only `propext`, `Classical.choice`, and `Quot.sound`). [Question 13 manuscript (PDF)](follow-up/question13-transporters/question13-transporters.pdf) · [Question 13 Lean certificates](follow-up/question13-formal/README.md) · [Transporters overview](follow-up/question13-transporters/README.md)

Earlier follow-up milestones in this repository establish bounded cohomological width for conservative tractable templates, a quotient criterion for finite idempotent Taylor algebras, prime-field moment criteria for group and nilpotent Mal'tsev quotients, and a lifting theorem for prime-field extensions of the cyclic three-colour tournament. [Follow-up overview](follow-up/README.md) · [Conservative paper](follow-up/conservative-coh.pdf) · [Local moments](follow-up/local-moments/maltsev-quotient-moments.pdf) · [Lean lemmas](follow-up/ConservativeReplacement.lean) · [Finite checks](follow-up/verify_conservative.py)
