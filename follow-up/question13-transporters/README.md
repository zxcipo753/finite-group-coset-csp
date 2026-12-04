# Permutation transporters and bounded cohomological width

Peiwei Wu and Qian Peng, The University of Melbourne. Version 1.1.0, 4 December 2026. [Zenodo version DOI 10.5281/zenodo.24805021](https://doi.org/10.5281/zenodo.24805021). The [first public version](https://doi.org/10.5281/zenodo.24788910) records the original result.

[Manuscript](question13-transporters.pdf) · [LaTeX](question13-transporters.tex) · [Linked Lean certificate](../question13-formal/) · [Checked theorem signatures](../question13-formal/signatures.txt)

For finite Mal'tsev sorts with central congruences, bounded cohomological width for the pinned quotients lifts to bounded width upstairs. Section 5 gives the mathematical deduction for finite WNU templates. Theorem 2.2 uses the full finite-group theorem as a checked proof term. The outer Lean theorem takes the structural reduction as one explicit hypothesis.

The two original Python enumerations check examples over fields of characteristics two and three. Their source and recorded results are included alongside the paper. The two original Lean modules and their contemporary kernel transcript document the first version. The current integrated build, proof dependency hashes, and kernel and nanoda transcripts are in the sibling `question13-formal` directory.

## Author contributions and use of AI

Peiwei Wu and Qian Peng chose to investigate Ó Conghaile's Question 13 and developed the research strategy through joint discussion. They proposed organizing the induction around the central congruence left after the noncentral descent. At the central lifting step, they asked whether a single choice of lift could satisfy all primitive constraints simultaneously. This question led to the search for a common transporter. They also chose to verify central lifting by connecting it directly to the finite-group coset theorem in Lean. In the authors' assessment, their combined contribution accounts for at least half of the conceptual work.

Codex helped develop the minimum-image argument, the cancellation at a common reference point, and the permutation-transporter formulation. It traced the descent to the cited structural results, drafted and revised the manuscript, and implemented the Lean proofs and finite computations.
