# Cohomological k-consistency for coset CSPs over finite groups: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cohomological-k-consistency-group-csps).

This directory is a Lean 4 formalization (library `CosetCSP`, built on Mathlib) covering the focused paper (*Cohomological k-Consistency Decides Coset CSPs over All Finite Solvable Groups*) and part of its companion expanded edition. Every declaration proved here depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the library declares no `axiom`.

- **Focused paper (all finite solvable groups) — proved from Lean's three standard axioms alone (zero published theorems assumed):** Theorems 1.1, 2.3 (all three parts, including the general pushforward form of part (2) for any non-empty `Coh_k`-stable family), 2.4, and 3.6; Proposition 2.8 (with existence of a normalizing shift in part (2)) and Proposition 3.2; Lemmas 3.1, 3.3, 3.4, and 3.5; Remark 2.7(i) for `ℤ`-affine `k`-consistency and `Coh_k`; and the Definition 2.1–2.2 claims on Maltsev preservation, greatest-family existence, coordinatewise-union closure, soundness, and correctness of every terminating pruning run (existence of a terminating run is not stated). Not formalized in the focused paper: the bypassed RREF proof ingredients Claim 2.5 and Lemma 2.6 (Lean proves Theorem 2.4 by an alternate function-first route), the `BA^k` refinement sentence in Remark 2.7(i) and all of Remark 2.7(ii), polynomial running time, and meta-statements or separation remarks resting on cited lower bounds.
- **Expanded edition, proved with no published theorem as a hypothesis:** Lemma 4.1(1) and (2); Theorems 4.2, 4.4, 4.7, 4.10, and 4.11; Corollaries 4.3, 4.5, and 4.8; Lemmas 4.6 and 4.9; Theorem 5.1(1) and (2); in Theorem 5.1(3), the bound `s(H) <= 4` and the sharpness; Theorem 5.2; Theorem 5.3; Lemma 5.4(1) and (2); case (b) of Lemma 5.4(4); Theorem 1.2 (all three parts); and running-text facts on the solvable radical, derived limit, socle, outer-socle quotient and wreath embedding, Phase-A subgroups, and all printed Phase-B examples.
- **Expanded edition, proved GIVEN the odd order theorem and Schreier's conjecture (a consequence of the classification of the finite simple groups):** Lemma 4.1(3). Both enter as explicit hypotheses, never axioms.
- **Expanded edition, proved GIVEN Schreier's conjecture:** the Phase-A conclusions of Theorem 5.1(3); case (a) of Lemma 5.4(4); the Section 2 `m_max <= 4` Phase-A test; Lemma 8.1(1) and (2); Theorem 8.4 (alternating and symmetric groups up to degree 74 and their double covers as central extensions of order 2); Theorem 8.2 (all three parts) and Theorem 8.3(1) and (2) for simple members; Theorem 1.1(4) (read with simple members) and mixed-family Theorem 1.1 (`thm_1_1_mixed`); and parts of Lemma 8.1(3) (solvable top on classical and alternating bases, arbitrary top on at most 24 points for `PSL_2`, `PSL_3`, `PSU_3`, and the three characteristic-2 wreaths of degree 2).
- **Expanded edition, proved GIVEN Schreier's conjecture and published facts not stated in Lean (29 rows of `CLAIM_MAP.tsv`):** non-simple characteristic-2 members of Theorem 1.1(4) and Theorem 8.3; Theorem 7.2 and solvable-top Lemma 8.1(3) for `Sz(q)`, `2G2(q)`, `G2(q)`, and `3D4(q)`; Theorem 6.2(1) for fourteen sporadic groups (`M11`, `M12`, `J1`, `M22`, `J2`, `M23`, `HS`, `J3`, `M24`, `McL`, `Suz`, `Co3`, `Co2`, `Co1`), Theorem 6.3 for six of them (`M11`, `M12`, `J1`, `M22`, `J2`, `J3`), and solvable-top Lemma 8.1(3) on `J1`, `J2`, `M11`, `M12`. Sources are listed in [AUDIT_NOTES.md](AUDIT_NOTES.md).
- **Expanded edition, not proved or not formalized:** Theorem 1.1 as a whole (including part (2) as a whole and six families of part (3)); Lemma 5.4(3); the rest of Lemma 8.1(3); and Sections 6–8 apart from the pieces named above.

[WHAT_TO_READ.md](WHAT_TO_READ.md) gives the focused-to-expanded crosswalk, the statements, the definitions to check, and the proof architecture.

## How to verify

Install [elan](https://github.com/leanprover/elan) (the toolchain is pinned in `lean-toolchain`), then from this directory run:

```bash
./scripts/check.sh
```

A successful run ends with the following line:

```text
Checked 152 Lean declarations against the three permitted standard axioms.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
