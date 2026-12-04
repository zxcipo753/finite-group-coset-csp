# Cohomological consistency via absorption and rectangularity

Peiwei Wu and Qian Peng. *Cohomological consistency via absorption and rectangularity*. Version 1.1, 3 December 2026. [Read the paper (PDF)](conservative-coh.pdf) · [Version DOI](https://doi.org/10.5281/zenodo.24780079) · [First public version](https://doi.org/10.5281/zenodo.24777755).

The subsequent preprint [Permutation transporters and bounded cohomological width](question13-transporters/) gives the general central lift and a proof of Question 13. [Version DOI](https://doi.org/10.5281/zenodo.24788910).

The group and nilpotent local-moment results and the reduction to Mal'tsev templates are available in a [separate two-manuscript deposit](local-moments/) with its [version DOI](https://doi.org/10.5281/zenodo.24788160).

The main theorem gives a constant cohomological width for every finite template with a conservative weak near-unanimity polymorphism. Arbitrary unary lists are permitted. The terminal lemma proves completeness directly for conservative Mal'tsev templates using pinned witnesses and the primitive positive construction of Bodirsky and Moorhead. Two further theorems establish a quotient-separation criterion and additive extensions of a cyclic three-colour tournament. The later [transporter preprint](question13-transporters/) treats general finite WNU templates and specifies the scope of its Lean verification. [Original question](https://arxiv.org/abs/2206.15253) · [Sapling construction, Theorem 87](https://arxiv.org/abs/2505.11395v2)

## Manuscript and supporting files

- [LaTeX source](conservative-coh.tex). Build the manuscript with `tectonic conservative-coh.tex`.
- [Lean source](ConservativeReplacement.lean). Checked previously with Lean 4.35.0 and its standard library. The file proves transport of named pin witnesses along restriction-compatible maps, pasting under the rectangularity hypothesis, the four-element obstruction, and the characteristic-two cancellation lemma.
- [Finite checks](verify_conservative.py). Run `python3 verify_conservative.py` with the Python standard library. The checks include the 203 partitions of the six-element twisted algebra and 480 triangle lifts over the fields of orders two, three and five.

The terminal lemma and the general theorems have proofs in the manuscript. Correspondence may be sent to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

## Author contributions and use of AI

Peiwei Wu and Qian Peng posed the follow-up problem of extending the group-coset result to Ó Conghaile's fixed-template question and requested a direct justification of the conservative Mal'tsev terminal step. Codex developed the argument for conservative polymorphisms, quotient coordinates and affine extensions, checked the stated literature inputs, developed the Lean and finite checks, and drafted the manuscript. The authors reviewed parts of the mathematical arguments and manuscript. Google Gemini assisted with verification review and editing.
