# Permutation transporters and bounded cohomological width

Peiwei Wu and Qian Peng, The University of Melbourne. Preprint, version 1.0.0, 4 December 2026. [Zenodo version DOI](https://doi.org/10.5281/zenodo.24788910). Corresponding author: Qian Peng, qianpeng@student.unimelb.edu.au.

[Manuscript (PDF)](question13-transporters.pdf) · [LaTeX source](question13-transporters.tex).

Theorem 1.1 gives a positive answer to Adam Ó Conghaile's Question 13. For each fixed finite relational template with a weak near-unanimity polymorphism, cohomological consistency decides its CSP at a fixed width. Theorem 2.1 gives the new central lifting step. If a quotient with singleton pins has width k_Q, primitive arities are bounded by r, and all domain sizes are at most n, the sufficient width is max(k_Q + r, K(n!,r)), where K is the group coset width. The minimum possible width and the simultaneous representation of arbitrary prescribed marginals on the full solution set of every Mal'tsev quotient remain open.

A minimum-image word in translations of genuine quotient solutions turns label movements into coordinate permutations. Evaluating the word at one reference solution removes the primitive-scope constants in the central fibres. Each surviving local assignment and its pinned integer witness transfer to cosets of setwise stabilizers. Evaluating a simultaneous transporter at the shared reference point yields a global solution of the original instance.

## Mathematical dependencies

- The decision problem is [Question 13 of Ó Conghaile, MFCS 2022](https://doi.org/10.4230/LIPIcs.MFCS.2022.75).
- The finite-group coset decision input is [Wu and Peng, Theorem 1](https://doi.org/10.5281/zenodo.24773877).
- The universal induction uses the noncentral descent and central retraction in the [companion manuscript of the local moments deposit](https://doi.org/10.5281/zenodo.24788160), specifically Proposition 3.2, Lemmas 3.3 and 4.1, and the size decrease in the proof of Corollary 7.1.
- The difference algebra used for central fibre coordinates is given by [Willard, Corollary 4.8 and Lemma 5.2](https://arxiv.org/abs/2502.20517v4).

## Verification

The full theorem has a mathematical proof in the manuscript. The formal supplement verifies components in Lean 4.19.0 with Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. CentralTransporters.lean checks the minimum image, the word identity, the cancellation at one reference solution, exact transport of primitive relations, coset structure and decoding. PinnedTransport.lean defines compatible pinned integer tables and proves their pushforward to a coordinatewise image family. The chart existence theorem, the decision inputs, and the complete outer induction have not been formalized together. [CentralTransporters.lean](CentralTransporters.lean) · [PinnedTransport.lean](PinnedTransport.lean) · [Kernel and axioms transcript](kernel-checks.txt).

From the indicated Mathlib checkout, run:

~~~sh
lake env lean /absolute/path/to/CentralTransporters.lean
lake env lean /absolute/path/to/PinnedTransport.lean
~~~

The independent finite enumerations use the Python standard library. Run the two files from this directory.

~~~sh
python3 verify_transporters.py
python3 verify_odd_transport.py
~~~

The first enumeration checks 64 triangle systems and decodes 512 simultaneous permutation solutions. The second checks 810 local lifts over a three-element field, including a scope where only 27 of the 729 primitive quotient tuples are true projections. Removing the reference-point correction breaks 486 transported sets. [Binary results](finite-checks.json) · [Odd-characteristic results](odd-checks.json).

## Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation of the general central lifting step and asked whether one could enforce a common lift across all primitive scopes. Codex developed the minimum-rank and transporter arguments, compared their hypotheses with the preceding reductions, drafted the manuscript, and prepared the accompanying formal and finite checks.
