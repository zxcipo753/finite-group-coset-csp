# Local moments and central lifting in cohomological consistency

Peiwei Wu and Qian Peng, The University of Melbourne. Version 1.0.0, 4 December 2026. [Zenodo version DOI](https://doi.org/10.5281/zenodo.24788160).

[Main manuscript (13 pages)](maltsev-quotient-moments.pdf) · [Companion manuscript (10 pages)](companion/maltsev-reduction.pdf) · [Main TeX source](maltsev-quotient-moments.tex) · [Companion TeX source](companion/maltsev-reduction.tex).

On the projections of genuine solutions of a satisfiable finite-group coset or nilpotent Mal'tsev instance, bounded-width compatible tables over a prime field have a single signed global measure that matches every marginal up to the prescribed test arity. This yields a cohomological decision theorem for central extensions with either type of quotient. The companion develops noncentral descent, the reduction from WNU templates to Mal'tsev templates, and the sufficient moment criterion. The manuscripts share that reduction. The general Mal'tsev case is left open in this version.

## Verification

The general theorems have mathematical proofs. Lean 4.19.0 checks the local flag chart under the hypotheses in Lemma 3.1, the conditional product-heap identity and the grid injection and cardinality bound in Proposition 6.5. [Flag chart and heap](QuotientMomentCharts.lean) · [Grid bound](MaltsevGrid.lean) · [Additional Lean lemmas in the companion](companion/supplement/README.txt).

From a Mathlib checkout pinned to Lean 4.19.0, run `lake env lean /absolute/path/to/QuotientMomentCharts.lean` or `lake env lean /absolute/path/to/MaltsevGrid.lean`. For the small finite examples run `python3 verify_maltsev_quotient_moments.py` from this directory. The script uses the Python standard library. [Recorded ranks and checks](moment-checks.json).

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation of central lifting and noncentral descent in Question 13, including the shared-prime alternating-group example and the general Mal'tsev case. Codex developed mathematical arguments, searched the literature, wrote and checked component lemmas and finite experiments, and drafted the manuscripts.

Correspondence may be sent to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
