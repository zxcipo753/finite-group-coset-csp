Cohomological consistency reduces to Mal'tsev templates
Peiwei Wu and Qian Peng, 4 December 2026

Compile maltsev-reduction.tex with a standard LaTeX installation or Tectonic.
The bibliography is in the TeX file. All four ancillary files are copies of
existing formal sources. The earlier project verification notes identify the
following toolchains and scope.

NoncentralPins.lean (Lean 4.19.0 and Mathlib). Transport of every pinned
integer witness through commuting surjective maps, plus an incidence sum.
NoncentralAtom.lean (Lean 4.19.0 and Mathlib). Lattice implication assuming
the forbidden-pentagon condition, and cancellation in a term matrix.
RowCancellation.lean (Lean 4.35.0, standard library). Additive cancellation
and transport from the seven minor equations.
MomentLifting.lean (Lean 4.19.0 and Mathlib). The prime-power digit induction
assuming one-digit matching, and a conditional weighted-row contradiction.

These files give component lemmas. The covering theorem application,
universal reduction, moment representation on solvable quotients and
central lifting results are mathematical arguments in the manuscript.
