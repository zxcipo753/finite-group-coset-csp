# Cohomological consistency via absorption and rectangularity

Peiwei Wu and Qian Peng. *Cohomological consistency via absorption and rectangularity*. Version 1.1, 3 December 2026. [Read the paper (PDF)](conservative-coh.pdf) · [Version DOI](https://doi.org/10.5281/zenodo.24780079) · [First public version](https://doi.org/10.5281/zenodo.24777755).

The 4 December preprint [Permutation transporters and bounded cohomological width](question13-transporters/question13-transporters.pdf) (Qian Peng and Peiwei Wu, Version 1.1.0) proves the full WNU decision statement using a direct lift through central Mal'tsev congruences, accompanied by linked Lean 4.35.0 and `nanoda` certificates. [Version 1.1.0 DOI](https://doi.org/10.5281/zenodo.24805021) · [First public version](https://doi.org/10.5281/zenodo.24788910) · [Source and verification](question13-transporters/README.md).

The main theorem gives a constant cohomological width for every finite template with a conservative weak near-unanimity polymorphism. Arbitrary unary lists are permitted. The terminal lemma proves completeness directly for conservative Mal'tsev templates using pinned witnesses and the primitive positive construction of Bodirsky and Moorhead. Two further theorems establish a quotient-separation criterion and additive extensions of a cyclic three-colour tournament. Ó Conghaile's Question 13 remains open for general finite tractable templates. [Original question](https://arxiv.org/abs/2206.15253) · [Sapling construction, Theorem 87](https://arxiv.org/abs/2505.11395v2)

## Manuscript and supporting files

- [LaTeX source](conservative-coh.tex). Build the manuscript with `tectonic conservative-coh.tex`.
- [Lean source](ConservativeReplacement.lean). Checked previously with Lean 4.35.0 and its standard library. The file proves transport of named pin witnesses along restriction-compatible maps, pasting under the rectangularity hypothesis, the four-element obstruction, and the characteristic-two cancellation lemma.
- [Finite checks](verify_conservative.py). Run `python3 verify_conservative.py` with the Python standard library. The checks include the 203 partitions of the six-element twisted algebra and 480 triangle lifts over the fields of orders two, three and five.

The terminal lemma and the general theorems have proofs in the manuscript. Correspondence may be sent to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

## Local moments on genuine quotient solutions

The 4 December research manuscript proves prime-field marginal representation for every finite group catalogue and every finite nilpotent Mal'tsev catalogue. It gives central lifting over these quotients, the reduction between the two universal decision assertions, and a bound on conjunctions recognizable by a Mal'tsev-compatible gadget. It records the remaining nonnilpotent quotient case. [Manuscript](maltsev-quotient-moments.pdf) · [TeX source](maltsev-quotient-moments.tex)

The exact finite checks cover the double cover of the alternating group of degree five, independent and permuted simple factors, and an eight-element nonassociative loop. The new Lean files check the projected flag chart under its stated hypotheses, the conditional group heap and the conjunction lower bound. [Python](verify_maltsev_quotient_moments.py) · [Finite ranks](moment-checks.json) · [Flag chart and heap](QuotientMomentCharts.lean) · [Grid bound](MaltsevGrid.lean)

The new Lean files were checked with Lean 4.19.0. The two chart declarations and the product-heap identity use `propext`. The grid injection uses `propext` and `Quot.sound`, and its cardinality corollary also uses `Classical.choice`. The Sylow flag construction and the general moment theorems have mathematical proofs in Sections 3 and 4.

## Author contributions and use of AI

Peiwei Wu and Qian Peng posed the follow-up problem of extending the group-coset result to Ó Conghaile's fixed-template question and requested a direct justification of the conservative Mal'tsev terminal step. Codex developed the argument for conservative polymorphisms, quotient coordinates and affine extensions, checked the stated literature inputs, developed the Lean and finite checks, and drafted the manuscript. The authors reviewed parts of the mathematical arguments and manuscript. Google Gemini assisted with verification review and editing.
