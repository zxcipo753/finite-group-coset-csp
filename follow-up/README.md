# Follow-up work on Ó Conghaile's Question 13

## Complete unconditional resolution (`question13-transporters`, Version 2.0.1)

Qian Peng and Peiwei Wu. *Permutation transporters and bounded cohomological width*. Version 2.0.1, 5 December 2026. [Manuscript (PDF)](question13-transporters/question13-transporters.pdf) · [Concept DOI](https://doi.org/10.5281/zenodo.24788909) · [Source and verification](question13-transporters/README.md) · [Lean 4.35.0 formalization](question13-formal/README.md).

This paper resolves Adam Ó Conghaile's MFCS 2022 Question 13 unconditionally in full generality: every finite relational template of finite signature admitting a weak near-unanimity polymorphism of any arity `s ≥ 2` (without assuming idempotence) has a constant cohomological consistency width aligned with both the greatest fixed point and iterative deletion rounds of Definition 4. The complete proof (`Question13.Relational.mfcs2022Question13` and `decidesByDeletionRounds`) is formally verified with zero external structural hypotheses in Lean 4.35.0 and independently checked by `nanoda` across 35,041 declarations.

---

## Earlier milestones archived in this directory

### Cohomological consistency via absorption and rectangularity (3 December 2026)

Peiwei Wu and Qian Peng. *Cohomological consistency via absorption and rectangularity*. Version 1.1, 3 December 2026. [Read the paper (PDF)](conservative-coh.pdf) · [Version DOI](https://doi.org/10.5281/zenodo.24780079) · [First public version](https://doi.org/10.5281/zenodo.24777755).

This earlier milestone established a constant cohomological width for every finite template with a conservative weak near-unanimity polymorphism (allowing arbitrary unary lists), together with a quotient-separation criterion and additive extensions of a cyclic three-colour tournament, prior to the general resolution in [question13-transporters/](question13-transporters/README.md). [Original question](https://arxiv.org/abs/2206.15253) · [Sapling construction, Theorem 87](https://arxiv.org/abs/2505.11395v2)

- [LaTeX source](conservative-coh.tex). Build the manuscript with `tectonic conservative-coh.tex`.
- [Lean source](ConservativeReplacement.lean). Checked with Lean 4.35.0 and its standard library.
- [Finite checks](verify_conservative.py). Run `python3 verify_conservative.py` with the Python standard library.

### Local moments on genuine quotient solutions (4 December 2026)

This intermediate study ([local-moments/](local-moments/README.md)) proves prime-field marginal representation for every finite group catalogue and every finite nilpotent Mal'tsev catalogue, gives central lifting over these quotients, establishes the reduction between the two universal decision assertions, and records a conjunction lower bound. [Manuscript](local-moments/maltsev-quotient-moments.pdf) · [TeX source](local-moments/maltsev-quotient-moments.tex) · [Python](local-moments/verify_maltsev_quotient_moments.py) · [Finite ranks](local-moments/moment-checks.json) · [Flag chart and heap](local-moments/QuotientMomentCharts.lean) · [Grid bound](local-moments/MaltsevGrid.lean).

Correspondence may be sent to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
