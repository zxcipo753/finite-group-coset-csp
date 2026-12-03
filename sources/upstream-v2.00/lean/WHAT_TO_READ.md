# Guide to the Lean 4 formalization

This guide says what is proved in the Lean 4 library `CosetCSP`, which definitions a reader must check, which published theorems are taken as hypotheses, where a Lean proof takes another route than the printed proof, and how the release was checked.

This formalization covers **both** version 2.00 editions (2 December 2026):
- **Focused paper** (*Cohomological k-Consistency Decides Coset CSPs over All Finite Solvable Groups*): proved from Lean's three standard axioms alone, with no published theorem assumed — Theorems 1.1, 2.3(1)–(3) (including the general pushforward form for any non-empty `Coh_k`-stable family), 2.4, and 3.6; Proposition 2.8 (with existence of a normalizing shift in part (2)) and Proposition 3.2; Lemmas 3.1, 3.3, 3.4, and 3.5; Remark 2.7(i) for `ℤ`-affine `k`-consistency and `Coh_k`; and the Definition 2.1–2.2 claims on Maltsev preservation, greatest-family existence, coordinatewise-union closure, soundness, and correctness of every terminating pruning run (existence of a terminating run is not stated). Not formalized in the focused paper: the bypassed RREF proof ingredients Claim 2.5 and Lemma 2.6, the `BA^k` refinement sentence in Remark 2.7(i), Remark 2.7(ii), polynomial runtime, and meta/separation remarks.
- **Expanded edition** (*Expanded Version of "Cohomological k-Consistency Decides Coset CSPs over All Finite Solvable Groups"*): partial formalization — Lean does not prove the expanded edition's Theorem 1.1 as a whole. It covers every numbered result of Sections 2, 3, and 4 (with existence of a normalizing shift in Proposition 2.5(2)), Theorem 1.2, part of Section 5 and most of Section 8, and, with a published fact outside Lean for each, four families of Theorem 7.2 and fourteen sporadic groups of Theorem 6.2(1).

### Focused v2.00 to Expanded v2.00 and Lean Name Crosswalk

Lean declaration names in `Statements.lean` retain the Expanded numbering in Sections 2 and 3. The table below maps every numbered item of the Focused edition to its Expanded counterpart and Lean declaration(s):

| Focused v2.00 | Expanded v2.00 | Lean declaration(s) in `CosetCSP` | Status |
|---|---|---|---|
| Theorem 1.1 | Theorem 1.1(1) | `thm_3_6` | PROVED |
| Definition 2.1 | Definition 2.1 | `def_2_1_maltsev` | PROVED |
| Definition 2.2 (greatest-family existence, union closure, soundness, correctness of terminating runs) | Definition 2.2 | `def_2_2_union_closed`, `def_2_2_fixpoint_isCohFamily`, `def_2_2_fixpoint_largest`, `def_2_2_iteration`, `def_2_2_nonempty_iff`, `def_2_2_accepts_iff`, `def_2_2_iteration_ruleOne`, `def_2_2_sound_fixpoint`, `def_2_2_sound`, `def_2_2_solves_accepts_iff` | PROVED (existence of a terminating run not stated) |
| Theorem 2.3(1) | Theorem 2.3(1) | `thm_2_3_1` | PROVED |
| Theorem 2.3(2) | Theorem 2.3(2) | `thm_2_3_2_general`, `thm_2_3_2_fixpoint_maltsev`, `thm_2_3_2`, `thm_2_3_2_small` | PROVED |
| Theorem 2.3(3) | Theorem 2.3(3) | `thm_2_3_3_family`, `thm_2_3_3`, `thm_2_3_3_constraint`, `thm_2_3_3_scopes` | PROVED |
| Theorem 2.4 | Theorem 2.4(1) | `thm_2_4_1_coordinates`, `thm_2_4_1_nullstellensatz`, `thm_2_4_1_expectation_poly`, `thm_2_4_1_nullstellensatz_one` | PROVED |
| Claim 2.5 | *(inside proof of Thm 2.4(1))* | *(none)* | not formalized (alternate proof route) |
| Lemma 2.6 | *(inside proof of Thm 2.4(1))* | *(none)* | not formalized (alternate proof route) |
| Remark 2.7(i), first sentence | Theorem 2.4(2) | `thm_2_4_2` | PROVED |
| Remark 2.7(i) `BA^k` & 2.7(ii) | Remark after Def 2.2 | *(none)* | not formalized |
| Proposition 2.8(1)–(3) (existence of normalizing shift in (2)) | Proposition 2.5(1)–(3) | `prop_2_5_1*`, `prop_2_5_2*`, `prop_2_5_3` | PROVED |
| Lemma 3.1 | Lemma 3.1 | `lem_3_1`, `lem_3_1_instance`, `lem_3_1_factorization` | PROVED |
| Proposition 3.2 | Proposition 3.2 | `prop_3_2` | PROVED |
| Lemma 3.3 | Lemma 3.4 | `lem_3_4_normal`, `lem_3_4_1`, `lem_3_4_2`, `lem_3_4_3` | PROVED |
| Lemma 3.4 | Lemma 3.5 | `lem_3_5_1`, `lem_3_5_2` | PROVED |
| Lemma 3.5 | Lemma 3.3 | `lem_3_3_fixpoint`, `lem_3_3_printed`, `lem_3_3_bound`, `lem_3_3` | PROVED |
| Theorem 3.6 | Theorem 3.6 | `thm_3_6` | PROVED |

## 1. What is proved

All theorem names are in the namespace `CosetCSP`. The statements are in two files in `CosetCSP/Paper/`.

- `Statements.lean` has 59 theorems. They cover the proved results of Sections 2 and 3 (excluding the focused paper's bypassed RREF proof steps Claim 2.5 and Lemma 2.6, the `BA^k`/non-nilpotent parts of Remark 2.7, termination existence in Definition 2.2, and with existential normalizing shift in Proposition 2.8(2) / Expanded Proposition 2.5(2)), the conventions of Section 2, and the Definition 2.1–2.2 claims on Maltsev preservation, greatest-family existence, union closure, soundness, and correctness of terminating pruning runs. One of them, `def_2_2_affine_sound`, is not a printed claim. None takes a published theorem as a hypothesis.
- `Engines.lean` has 91 theorems on Sections 4, 5 and 8, on parts of Theorems 1.1 and 1.2 and on the running text of Sections 2 and 4. Six of them are not printed claims (see below).

All theorems of the two files are proved.
Each depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
The library declares no `axiom`.

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the claims one by one, with the status of each and with notes on how a Lean statement differs from the print. The table below shows the main results. "PROVED GIVEN" means that the Lean theorem takes the named theorems as hypotheses. Where a status also names a published fact, that fact is not stated in Lean and is not a hypothesis of the theorem (see section 3).

| Printed claim | Lean name | Status |
|---|---|---|
| Theorem 1.1(1), finite solvable groups | `thm_3_6` | PROVED |
| Theorem 1.1(4), finite families of alternating and symmetric groups and double covers up to degree 39 | `thm_1_1_4_deg39` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 1.1(4), finite families, in mixed characteristics, of `p`-group extensions of semilinear groups of dimension at most 15 (24 in characteristic 2) | `thm_1_1_4_semilinear` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 1.1, finite families with members of different kinds, for the kinds listed by `CoveredMember` | `thm_1_1_mixed` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 1.1(4), finite families, read with the simple members of its families | `thm_1_1_mixed` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 1.1(4), families which contain members of the characteristic-2 families which are not simple | `thm_1_1_mixed`, `thm_8_3_aut_cyclic`, `thm_8_3_aut_smallCore`, `thm_8_3_aut_square` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published facts on these members |
| Theorem 1.1(2) as a whole (see the rows of Section 6 below) and the rest of (3) | none | not formalized |
| Theorem 1.2(2), the counterexample `L_16` exists in every odd characteristic | `thm_5_2_1` | PROVED |
| Theorem 1.2(2), the only obstruction up to dimension 19, absent from `ΓSp(16, q)` and `ΓO⁻(16, q)` | `thm_1_2_2_unique`, `thm_5_2_2`, `thm_5_2_3_symplectic`, `thm_5_2_3_orthogonal` | PROVED |
| Theorem 1.2(3), failure at dimension 25 in characteristic 2 | `thm_5_3_2`, `thm_1_2_3_realized` | PROVED |
| Theorem 1.2(1), factor-commutativity up to dimension 15 | `thm_5_1_2` | PROVED |
| Theorem 1.2(3), factor-commutativity up to dimension 24 in characteristic 2 | `thm_5_3_1` | PROVED |
| Section 2, conventions on commutators and normal forms | `conv_commutator_mul` and the other `conv_*` | PROVED |
| Definition 2.1, the operation `a b⁻¹ c` preserves the constraints | `def_2_1_maltsev` | PROVED |
| Definition 2.2, greatest-family existence, coordinatewise-union closure, soundness, and correctness of terminating pruning runs (existence of a terminating run not stated) | `def_2_2_union_closed`, `def_2_2_fixpoint_largest`, `def_2_2_iteration`, `def_2_2_accepts_iff`, `def_2_2_sound` and other `def_2_2_*` | PROVED |
| Section 2 text: solvable radical, derived limit, socle, outer-socle quotient, Phase A closed under subgroups | `text_solvRadical`, `text_derivedLimit`, `text_socle_decomposition`, `text_outer_quotient_iso`, `text_phaseA_subgroup` | PROVED |
| Section 2 text: `m_max(H) ≤ 4` for every subgroup `H` gives Phase A (stated with a count of isomorphic socle factors) | `text_mmax_phaseA` | PROVED GIVEN Schreier's conjecture, a consequence of the classification of the finite simple groups |
| Section 2 text: embedding of the outer-socle quotient in wreath products | `text_outer_embedding` | PROVED |
| Sections 2 and 4 text: `A_5 ≀ A_5` and `A_25` are Phase-B groups | `text_phaseB_wreath`, `text_phaseB_alt` | PROVED |
| Section 4 text: `Sp_10(2^f)`, `f ≥ 2`, and the double covers of `S_74` are Phase-B groups | `text_phaseB_symplectic`, `text_phaseB_cover` | PROVED |
| Section 4 text: the point parabolics of `POmega+_16(2^f)`, `f ≥ 2`, are Phase-B groups | `text_phaseB_parabolic` | PROVED |
| Theorem 2.3(1) | `thm_2_3_1` | PROVED |
| Theorem 2.3(2) | `thm_2_3_2_general`, `thm_2_3_2_fixpoint_maltsev`, `thm_2_3_2`, `thm_2_3_2_small` | PROVED |
| Theorem 2.3(3) | `thm_2_3_3_family`, `thm_2_3_3`, `thm_2_3_3_constraint`, `thm_2_3_3_scopes` | PROVED |
| Theorem 2.4(1) | `thm_2_4_1_coordinates`, `thm_2_4_1_nullstellensatz`, `thm_2_4_1_expectation_poly`, `thm_2_4_1_nullstellensatz_one` | PROVED |
| Theorem 2.4(2), nilpotent groups | `thm_2_4_2` | PROVED |
| Proposition 2.5(1) | `prop_2_5_1`, `prop_2_5_1_products`, `prop_2_5_1_nonmonolithic` | PROVED |
| Proposition 2.5(2) (existence of a normalizing shift) | `prop_2_5_2_normalization`, `prop_2_5_2_cokModel_exists`, `prop_2_5_2` | PROVED |
| Proposition 2.5(3) | `prop_2_5_3` | PROVED |
| Lemma 3.1 | `lem_3_1`, `lem_3_1_instance`, `lem_3_1_factorization` | PROVED |
| Proposition 3.2 | `prop_3_2` | PROVED |
| Lemma 3.3 | `lem_3_3_fixpoint` (the printed lemma in one statement), `lem_3_3_printed`, `lem_3_3_bound`, `lem_3_3` | PROVED |
| Lemma 3.4 | `lem_3_4_normal`, `lem_3_4_1`, `lem_3_4_2`, `lem_3_4_3` | PROVED |
| Lemma 3.5 | `lem_3_5_1`, `lem_3_5_2` | PROVED |
| Theorem 3.6 | `thm_3_6` | PROVED |
| Lemma 4.1(1), (2) | `lem_4_1_1`, `lem_4_1_2` | PROVED |
| Lemma 4.1(3) | `lem_4_1_3` | PROVED GIVEN the odd order theorem and Schreier's conjecture, a consequence of the classification of the finite simple groups |
| Theorem 4.2 | `thm_4_2` | PROVED |
| Corollary 4.3 | `cor_4_3`, `cor_4_3_general` | PROVED |
| Theorem 4.4 | `thm_4_4` | PROVED |
| Corollary 4.5 | `cor_4_5`, `cor_4_5_applies` | PROVED |
| Lemma 4.6 | `lem_4_6_1`, `lem_4_6_2` | PROVED |
| Theorem 4.7 | `thm_4_7` | PROVED |
| Corollary 4.8(1) | `cor_4_8_1` | PROVED |
| Corollary 4.8(2) | `cor_4_8_2` | PROVED |
| Lemma 4.9 | `lem_4_9_subgroup`, `lem_4_9_quotient`, `lem_4_9_subdirect`, `lem_4_9_extension`, `lem_4_9_monolithic_quotient`, `lem_4_9_decoupling` | PROVED |
| Theorem 4.10 | `thm_4_10` | PROVED |
| Theorem 4.11 | `thm_4_11` | PROVED |
| Theorem 5.1(1) | `thm_5_1_1` | PROVED |
| Theorem 5.1(2) | `thm_5_1_2` | PROVED |
| Theorem 5.1(3), the Phase-A conclusions | `thm_5_1_3_odd`, `thm_5_1_3_even_phaseA` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 5.1(3), the bound s(H) <= 4 and the sharpness | `thm_5_1_3_even`, `thm_5_1_3_sharp` | PROVED |
| Theorem 5.2(1), the counterexample at dimension 16 | `thm_5_2_1`, `thm_5_2_1_form` | PROVED |
| Theorem 5.2(2), the only obstruction up to dimension 19 | `thm_5_2_2` | PROVED |
| Theorem 5.2(3), `ΓSp(16, q)` and `ΓO⁻(16, q)` | `thm_5_2_3_symplectic`, `thm_5_2_3_orthogonal` | PROVED |
| Theorem 5.3(1) | `thm_5_3_1` | PROVED |
| Theorem 5.3(2), sharpness at dimension 25 | `thm_5_3_2`, `thm_5_3_2_tensor` | PROVED |
| Lemma 5.4(1) | `lem_5_4_1` | PROVED |
| Lemma 5.4(2) | `lem_5_4_2_bound39`, `lem_5_4_2_bound64`, `lem_5_4_2_sharp` | PROVED |
| Lemma 5.4(3) | none | not formalized: no exceptional groups of Lie type in Lean's library |
| Lemma 5.4(4), case (a) | `lem_5_4_4a`, `lem_5_4_4a_symplectic_le`, `lem_5_4_4a_orthogonal_le` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Lemma 5.4(4), case (b), printed cases (i) and (iii) | `lem_5_4_4b_linear` | PROVED |
| Lemma 5.4(4), case (b), printed case (ii) | `lem_5_4_4b_symplectic`, `lem_5_4_4b_orthogonal` | PROVED |
| Theorem 7.2, `Aut(S)` for `S` in the families `Sz(q)`, `2G2(q)`, `G2(q)` and `3D4(q)` | `thm_8_2_1_aut` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and one published representation fact for each family, which is not stated in Lean |
| Lemma 8.1(1) | `lem_8_1_1` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Lemma 8.1(2) | `lem_8_1_2` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.4, degrees up to 74, double covers as extensions by a central subgroup of order 2 | `thm_8_4` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.2(1), the semilinear groups `Γ(V)`, dimension at most 16 (19 in characteristic 2) | `thm_8_2_1_semilinear` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.2(1), `Aut(S)` for simple `S`, dimension at most 16 (19 in characteristic 2) | `thm_8_2_1_aut`, `thm_8_2_1_aut_psl`, `thm_8_2_1_aut_symplectic16`, `thm_8_2_1_aut_orthogonal16` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.2(2), `p`-group extensions | `thm_8_2_2`, `thm_8_2_2_symplectic`, `thm_8_2_2_orthogonal` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.2(3), `Aut(Ω(17, q))`, `q` odd | `thm_8_2_3_orthogonal17` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.2(3), `ΓO⁻(18, q)` and `Aut(POmega⁻_18(q))`, every `q` (`Aut(S)` for simple `S`) | `thm_8_2_3_orthogonal18`, `thm_8_2_3_orthogonal18_aut` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.3(1), characteristic 2 through dimension 18, simple members | `thm_8_3_1` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.3(2), through dimension 24: `Γ(V)`, `AΓ(V)`, the 2-group extensions, and `Aut(S)` for simple members | `thm_8_3_2_pExt`, `thm_8_3_2_aut` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Theorem 8.3(1) and (2), the members which are not simple | `thm_8_3_solvable_extension`, `thm_8_3_aut_cyclic`, `thm_8_3_aut_smallCore`, `thm_8_3_aut_square` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published facts on these members |
| Lemma 8.1(3), a solvable group on top, classical and alternating bases | `thm_8_1_3_small`, `thm_8_1_3_alt` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Lemma 8.1(3), a solvable group on top, bases `Sz(q)`, `2G2(q)`, `G2(q)`, `3D4(q)` | `thm_8_1_3_small` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published representation facts |
| Lemma 8.1(3), the three characteristic-2 wreaths of degree two | `thm_8_1_3_blocks` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Lemma 8.1(3), any group on top on at most 24 points, bases `PSL_2`, `PSL_3`, `PSU_3` | `thm_8_1_3_top24` | PROVED GIVEN Schreier's conjecture, a consequence of the classification |
| Lemma 8.1(3), in part: a solvable group on top, bases `J1`, `J2`, `M11`, `M12` | `thm_8_1_3_small` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published representation facts |
| Lemma 8.1(3), the rest | none | not proved yet |
| Theorem 6.2(1) for `M11`, `M12`, `J1`, `M22`, `J2`, `M23`, `HS`, `J3`, `M24`, `McL`, `Suz`, `Co3`, `Co2`, `Co1` | `thm_8_2_1_aut`, `thm_8_3_2_aut` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published representation facts |
| Theorem 6.3 for `M11`, `M12`, `J1`, `M22`, `J2`, `J3` | `thm_8_1_3_small` | PROVED GIVEN Schreier's conjecture, a consequence of the classification, and published representation facts |
| Theorem 6.2(1) for the other twelve sporadic groups and the Tits group; Theorem 6.2(2); Theorems 6.2(1) and 6.3 as wholes | none | not formalized |
| The other claims of Sections 6-8, among them Theorem 7.2 for its six other families | none | not formalized |

Also not formalized: Claim 2.5 and Lemma 2.6 of the focused paper (bypassed RREF proof steps for Theorem 2.4), the claim that `Coh_k` runs in polynomial time (runtime complexity analysis is outside the logical completeness scope of this release), the `BA^k` sentence of Remark 2.7(i) and all of Remark 2.7(ii) (and the corresponding remark after Definition 2.2 in the expanded edition), separation remarks relying on cited lower bounds, the Discussion Cayley-embedding remark, and meta-statements about the proofs themselves.

Six theorems of `Engines.lean` are not printed claims and are never counted as results of the paper: `lem_5_4_4a_symplectic_le` and `lem_5_4_4a_orthogonal_le` (semisimilarities are semilinear maps), `thm_sections`, `thm_sections_central`, `cor_4_3_general` and `text_intro_derived_perfect` (in a finite group the last term of the derived series is the largest perfect subgroup; the paper does not state this). The two theorems on sections say that `Coh_k` solves, at every arity, a finite family of finite groups that is closed under subgroups and quotients, when the minimal normal subgroup of every non-solvable monolithic member is non-abelian (`thm_sections`), or is non-abelian or centralized by the derived limit of that member (`thm_sections_central`).

## 2. Definitions to check

All definitions of the project that the statements use are in `CosetCSP/Defs/`. The other notions in the statements come from Mathlib.

- `Basic.lean`: instances (`Instance`: finitely many variables, a finite group for each variable, finitely many constraints), solutions (`Sol`), arity, coset instances (`IsCoset`), classes of groups (`GroupClass`, `familyClass`, `Over`). A constraint relation is a plain set; the coset property is stated apart.
- `Coh.lean`: the starting sets (`localSol`), integer-affine and pinned solutions (`IsAffineSol`, `IsPinned`), `k`-consistent and `Coh_k` families, the fixpoint (`cohFixpoint`, the union of all `Coh_k` families), acceptance (`Accepts`: the set at the empty set of variables is non-empty), the second algorithm (`AffineAccepts`), single removal steps, and "solves" (`CohSolves`, `AffineSolves`, `SolvedAtEveryArity`). `CohSolves` includes `r ≤ k` and says that an accepted instance has a solution. The theorem `def_2_2_sound` gives the other direction.
- `Constructions.lean`: the pinned instance, the refined quotient instance (`quotInst`), conjugated and restricted instances.
- `Groups.lean`: `O_p` and `O_{p'}` (`pCore`, `pPrimeCore`), Sylow and Hall subgroups of a subgroup, and the chain of Lemma 3.4 (`kernelChain`, with the index shifted by one).
- `Polynomials.lean`: central-series coordinates, polynomials in the coordinates, group-variable degree, coset-defining polynomials (`IsDefining`), representations of bounded scope-width (`HasRepresentation`), the expectation modulo `p`.
- `Shifted.lean`: the standard shifted form of Proposition 2.5(2) (`ShiftedForm`), models of `V_cok` (`CokModel`), `c*`, the cocycle (`IsCocycleOf`), supports (`InSupport`).
- `Structure.lean`: the solvable radical, the derived limit, minimal normal subgroups, the socle, the outer-socle quotient, Phase-A and Phase-B groups, the simple direct factors of the socle (`socleFactors`), perfect lifts, factor-commutativity.
- `Orthogonal.lean`: the group of all semilinear maps (`semilinearGroup`, the group written Gamma-L), the groups of semisimilarities of a quadratic form and of a bilinear form (`semisimilarityGroup`, `symplecticSemisimilarityGroup`) and the isometry group of a quadratic form (`isometryGroup`), all as groups of permutations of the space.
- `Wreath.lean`: the left permutation wreath product (`Wreath`).
- `Slots.lean`: the data of Theorems 4.10 and 4.11 on a group (`SlotData`: the normal subgroups `N_j` and `A`), the conditions on them (`Admissible`, `NonQuotient`, `Covered`, `Hypothesis3`, `HasStructuredSlots`), the perfect monolith lifts, and the Phase-A members of a family (`phaseAClass`).
- `Families.lean`: `CoveredMember`, the kinds of groups of the mixed-family theorem `thm_1_1_mixed`. A reader of that theorem must check each constructor against the dimensions and degrees named in its docstring.
- `Examples.lean`: the group of Theorem 5.3(2): `A_5`, the deleted permutation module `deletedPerm`, the module `deletedSquare` of the functions on `5 × 5` points with vanishing row and column sums, the action of `A_5 × A_5` on it, and the semidirect product `L25`. A reader of Theorem 5.3(2) must check these definitions.

## 3. Two published theorems taken as hypotheses

`CosetCSP/Cited/PublishedTheorems.lean` holds two definitions of type `Prop` and nothing else. A theorem that needs one of them takes it as an explicit hypothesis. Neither is an axiom, and neither is proved here.

- **The odd order theorem** (`FeitThompson`): every finite group of odd order is solvable. Source: W. Feit, J. G. Thompson, Solvability of groups of odd order, Pacific J. Math. 13 (1963) 775-1029, page 775: "THEOREM. All finite groups of odd order are solvable." Refereed. Page read 30 November 2026.
- **Schreier's conjecture, a consequence of the classification of the finite simple groups** (`SchreierConjecture`): for every finite simple group `S` the group `Aut(S) / Inn(S)` is solvable. Source: N. P. Byott, Solubility criteria for Hopf-Galois structures, New York J. Math. 21 (2015) 883-903, page 891: "A famous consequence of the classification is the proof of the Schreier Conjecture, which asserts that Out(T) is always soluble." Page read 30 November 2026. Conjecture: O. Schreier, Abh. Math. Sem. Univ. Hamburg 4 (1926).

The statement of the second hypothesis needs that `Inn(S)` is normal in `Aut(S)`. This instance is proved in `CosetCSP/Defs/Structure.lean`, because the library has none.

`lem_4_1_3` takes both hypotheses. `text_mmax_phaseA`, `thm_5_1_3_odd`, `thm_5_1_3_even_phaseA`, `lem_5_4_4a`, `lem_8_1_1`, `lem_8_1_2`, `thm_8_4`, `thm_1_1_4_deg39`, `thm_1_1_4_semilinear`, `thm_1_1_mixed`, every theorem on Theorems 8.2 and 8.3 except `thm_8_3_aut_cyclic` and `thm_8_3_aut_smallCore`, and the four theorems on Lemma 8.1(3) take the second one only. No other theorem takes one. In particular, Theorem 3.6 takes neither.

**Published facts which are not stated in Lean.** Twenty-nine rows of the claim map use such facts, of two kinds. A reader of these rows must check the facts at their sources, which are listed in [AUDIT_NOTES.md](AUDIT_NOTES.md).

- Representations (Theorem 7.2 and Lemma 8.1(3) for four families): the group is a group, or a quotient of a group, of invertible matrices of size 4 (`Sz(q)`), 7 (`2G2(q)`), 7 or 6 (`G2(q)`, `q` odd or even) or 8 (`3D4(q)`, over the field with `q³` elements). These groups are not defined in Lean. The fact fills the hypotheses `A`, `f` and `hf` of `thm_8_2_1_aut` or `thm_8_1_3_small`.
- Representations (Theorem 6.2(1), Theorem 6.3 and Lemma 8.1(3) for sporadic groups): the group `S`, or a covering group `n.S` (with `S` equal to `n.S` modulo its centre), has a faithful representation over a finite field: `M11` of degree 5, `2.M12` of degree 6, `J1` 7, `3.M22` 6, `J2` 6, `M23` 11, `HS` 20, `3.J3` 9, `M24` 11, `McL` 22, `3.Suz` 12, `Co3` 22, `Co2` 22, `Co1` 24. These groups are not defined in Lean. The fact fills the hypotheses `A`, `f` and `hf` of `thm_8_2_1_aut`, `thm_8_3_2_aut` or `thm_8_1_3_small`.
- Structure of the members of the characteristic-2 families which are not simple (the rows on these members in Theorem 1.1(4) and Theorem 8.3): `PSL_2(2)`, `PSU_2(2)` and `Sp_2(2)` are `S_3`; `PSU_3(2)` is `C_3² : Q_8`; the groups `Ω^±_2(2^f)` are cyclic; `Ω^+_4(2^f)` is `SL_2(2^f) × SL_2(2^f)`, with `SL_2(2^f)` simple for `f ≥ 2`; `Sp_4(2)` is `S_6`, whose outer automorphism group has order 2.

## 4. Where a Lean proof takes another route

This is a short list. [AUDIT_NOTES.md](AUDIT_NOTES.md) gives more detail.

- **Theorem 3.6:** the group that is adjoined is treated through any one of its minimal normal subgroups. There is no reduction to monolithic groups and no use of Proposition 2.5(1).
- **Proposition 3.2 and Lemma 3.3:** both follow from one lemma, the descent to the p-parts.
- **Theorem 2.4 (Expanded Theorem 2.4(1)):** the proof works first with functions and then passes to polynomials, bypassing the focused paper's Claim 2.5 and Lemma 2.6 (backward simultaneous RREF).
- **Focused Proposition 2.8(2) / Expanded Proposition 2.5(2):** Lean proves that a suitable translate of the instance exists.
- **Focused Lemma 3.3(3) / Expanded Lemma 3.4(3) (`lem_3_4_3`):** states well-definedness and faithfulness directly on `(H, V)` (`Φ (g * n) - Φ g ∈ U` and `(∀ v, g • v - v ∈ U) → g ∈ N`), which is equivalent to the quotient `1`-cocycle formulation.
- **Theorem 4.2:** one lemma on intersections of normal subgroups replaces Lemma 4.1(1), the Goursat blocks and the induction of "Ribet" type.
- **Theorem 4.4:** the proof does not use the two Phase-A hypotheses, universal central extensions or Lemma 4.1(3).
- **Lemma 4.6(2):** it follows in one line from Lemma 3.5(1).
- **Theorem 4.7:** no quotient of the cocycle module is formed, and the blocks are split by one averaging idempotent.
- **Corollary 4.8(1):** it is derived from Theorem 4.7, after showing that solving the instances over a group solves those over its subgroups.
- **Corollary 4.8(2):** the proof uses neither the hypothesis that `G` and its subgroups are solved nor the hypothesis that the normal subgroup lies in the copy of `O_solv(G)^Ω`.
- **Lemma 4.9:** the closure under quotients and subdirect products is proved through properties of the socle.
- **Theorem 4.10:** no universal central extension and no cocycle form are used; the shrinking of domains is handled by induction on the total size of the domains.
- **Theorem 4.11:** in Case 2 one class of simple modules is treated at a time, with one element of an augmentation ideal and single commutators; there is no splitting by active supports, there are no terminal blocks, and Hypothesis (H2) is not used in this case. The proof does not use Hypothesis (H3) of the subquotients of `Γ`.
- **Theorem 5.2(1):** all operators of `L_16` on the functions on `F_4^2` are written down; no tensor product of representations of dihedral groups and no table of maximal subgroups is used.
- **Theorem 5.3(2):** the tensor square of the deleted permutation module is modelled as a module of functions on `5 × 5` points; `thm_5_3_2_tensor` identifies the two.
- **Theorems 5.1(2) and 5.3(1), Lemma 5.4(2):** elementary inductions on the dimension, or on the number of points. Philip Hall's theorem, tables of maximal subgroups and the O'Nan-Scott theorem are not used.
- **Theorem 5.1(3):** induction on the dimension through totally singular or non-degenerate invariant subspaces, with the dimension bound 2^t for t commuting factors.
- **Theorem 5.2(2):** the commutator of the two lifts is shown to be the extraspecial group; Philip Hall's theorem, the Borel-Tits theorem and the normalizer in `Sp(8, 2)` are not used.
- **Theorem 5.2(3):** from Theorem 5.2(2), through an orthogonal basis of images of one common eigenvector.
- **Lemma 8.1:** one induction over all sections; for part (1) with Theorems 4.2 and 4.7, for part (2) with the steps of Theorem 4.11 and one slot, without a fixed prime. The O'Nan-Scott theorem is not used.
- **Theorem 8.4:** the induction of Lemma 8.1(2) with the 2-core as the nilpotent normal subgroup, up to degree 74 for extensions by normal 2-subgroups: lifts of distinct factors commute modulo the 2-core (Lemma 5.4(2), raised to 74 points). The O'Nan-Scott theorem and a classification of primitive groups are not used.
- **Theorem 7.2, four families:** the general theorem on `Aut(S)` for small representations; no maximal subgroups and no induction on the subfield degree.
- **Theorems 6.2(1) and 6.3, the sporadic groups with rows:** the general theorems on `Aut(S)` and on a solvable group on top of it, for small representations; no maximal subgroups of a sporadic group and no induction on the order.
- **Lemma 8.1(3), the parts proved:** with a solvable group on top, Corollary 4.8(2) applies directly; the wreaths of degree two in characteristic 2 are solvable extensions of quotients of groups of matrices of twice the dimension. For a group on top which need not be solvable, on at most 24 points, and a base of dimension at most 3, a solvable normal subgroup of a perfect irreducible group of matrices of size at most 3 is central, and the induction over all sections applies to the wreath product. The printed induction and lists of maximal subgroups are not used.
- **Theorem 8.3, the members which are not simple:** their automorphism groups are shown to be solvable, or solvable extensions of quotients of small matrix groups, from the structure facts of section 3.
- **Theorems 8.2 and 8.3:** induction over all sections with the steps of Theorem 4.11, with one slot up to dimension 19 and one slot for each heavy chief factor up to dimension 24 in characteristic 2; in dimensions 16 to 18 the commutators of lifts need only lie in a nilpotent normal subgroup. The Aschbacher classification and the lists of small representations are not used.
- **`Aut(S)` in Theorems 8.2 and 8.3:** no description of `Aut(S)` is used, only that `Aut(S)/Inn(S)` is solvable (Schreier). So graph automorphisms and triality need no separate case.
- **Lemma 5.4(4):** the radical of an irreducible group is shown to be central without Philip Hall's theorem and without symplectic groups; in case (b) the socle of the module replaces composition factors.

## 5. Proof architecture

All files named here are in `CosetCSP/Proofs/`.

**Section 2.** `Conventions` proves the commutator formulas. `Fixpoint` proves Maltsev preservation (Definition 2.1) and greatest-family existence, coordinatewise-union closure, soundness, and correctness of terminating pruning runs (Definition 2.2; existence of a terminating run is not stated). `MaltsevClosure`, `QuotientPush`, `Thm23General` and `Pinning` prove Theorem 2.3: closure of the fixpoint under `a b⁻¹ c`, passage to the quotient instance, and induction on the number of pinned variables. `LocalFunctions`, `PowerProducts`, `PGroupRetraction`, `AffineFunctional` and `Theorem24` give Theorem 2.4(1) for functions and Theorem 2.4(2). `PolynomialRepresentation`, `PolynomialExpectation` and `CentralCoordinates` give the polynomial form. `Subdirect`, `Normalize` and `CocycleExact` prove Proposition 2.5 (with existence of a normalizing shift in part (2)). `SmallClaims` collects short consequences. `Radical` and `SocleStructure` prove the claims of the running text on radicals, socles and Phase-A groups.

**Section 3.** `HallSolvable` and `HallAlign` prove the alignment of Sylow and Hall subgroups. `Cocycle`, `NilpotentLength` and `GroupRows` prove group-theoretic statements of Lemmas 3.1, 3.4 and 3.5. `Descent` and `Lifting` prove Proposition 3.2 and Lemma 3.3. `MinimalNormal`, `SolvableBase`, `SemisimpleModules`, `CoboundaryMod`, `Tagging`, `ExactLift` and `SolvableNoncentral` treat a non-central minimal normal subgroup. `ClassInduction` proves Theorem 3.6 by induction on the group order.

**Section 4.** `Radical` and `PhaseAClosure` prove Lemma 4.9, and `PhaseBExamples` shows that `A_5 ≀ A_5` and `A_25` are Phase-B groups. `EngineGroups` proves Lemma 4.1(1) and (2), the commutator identities of Corollary 4.5 and Lemma 4.6. `OuterLift` proves Lemma 4.1(3). `CommutatorHypothesis` proves the last clause of Corollary 4.5 and the fact on the derived limit (`text_intro_derived_perfect`). `PerfectIntersection`, `Tagging`, `ExactLift` and `SemisimpleLift` prove Theorem 4.2. `SectionInduction` derives the general form of Corollary 4.3 and the theorem `thm_sections`. `WreathStep` shows that the wreath products of Corollary 4.3 have no non-trivial abelian normal subgroup.
`LiftStatements` and `LiftGroups` state and prove two facts on finite groups for Theorem 4.4: a lift of perfect subgroups, and a proper supplement. `CentralizerLift` uses these facts in an induction on the sum of the orders of the domain groups, which ends at Theorem 3.6. `CentralizerInduction` derives Theorem 4.4 in its printed form and the theorem `thm_sections_central`.

`FactorTransfer`, `ActiveSupport`, `TerminalBlocks`, `RadicalStep`, `RadicalInstance`, `RadicalSetup` and `PhaseARadical` prove Theorem 4.7: the simple direct factors and their perfect lifts, the active factors of an irreducible module, the splitting into terminal blocks, the instance step, the module and the shifted instances of a step that adjoins a group, and an induction on the orders of the groups that are adjoined. `SubgroupReduction` and `SolvableOverHSS` derive Corollary 4.8(1). `WreathTower` proves Corollary 4.8(2). `CoherentLifts`, `SlotRetraction` and `CentralCover` prove Theorem 4.10.

For Theorem 4.11, `QuotientReduction` shows that solving the instances over a class solves those over its quotients, `PGroupOverPhaseB` reduces the theorem to Theorem 4.10 and to the case of a minimal normal p-subgroup that some monolith lift does not centralize, and `NonCentral` proves that case.

**Section 2.1.** `OuterEmbedding` proves the embedding of the outer-socle quotient in a product of wreath products.

**Section 5.** `FactorCommutativity` proves Theorem 5.1(1) and Lemma 5.4(1). `SharpDim16` builds the operators on the functions on `F_4^2` and `SharpDim16Group` proves the structure of `L_16` (Theorem 5.2(1)). `SharpDim25` proves Theorem 5.3(2) and the chain over `F_4` of Theorem 1.2(3).
`LinearFCGroups`, `LinearFCReps` and `LinearFC` prove Theorems 5.1(2) and 5.3(1). `PermBounds` proves the two bounds of Lemma 5.4(2) and `Sharp40` the sharpness at degree 40. `TensorBound`, `OrthogonalReps`, `OrthogonalForms`, `OrthogonalGroups`, `OrthogonalCore` and `OrthogonalSharp` prove Theorem 5.1(3). `UniqueModules`, `UniqueCore` and `Unique` prove Theorem 5.2(2), and `UniqueProduct` the uniqueness of Theorem 1.2(2). `Immunity` derives Theorem 5.2(3) from Theorem 5.2(2). `PhaseBResidual` proves Lemma 5.4(4).

**Section 8.** `PhaseASections` proves Lemma 8.1(1). `NilpotentSections` is the induction over sections for groups whose factors commute modulo nilpotent normal subgroups, `PermutationExtensions` proves with it Lemma 8.1(2) and, up to degree 39, the permutation part of Theorem 1.1(4), and `PermutationLarge` proves Theorem 8.4 up to degree 74. `PhaseBLie` proves the examples of Section 4 given by `Sp_10(2^f)` and by the double covers of `S_74` (every group which maps onto `S_74`), and `PhaseBParabolic` the point parabolics of `POmega+_16(2^f)`. `Spread`, `ChiefFactors` and `ClassicalExtensions` prove Theorem 8.2(2): a bound on commuting perfect subgroups by half the dimension, the one heavy chief factor of a section which is not Phase A, and the induction over sections. `SolvableOver` passes the properties used by that induction from the last term of the derived series to a solvable extension, and proves the `Aut(S)` parts of Theorem 8.2(1) and Theorem 8.3(1). `PhaseBSlots` gives one slot for each maximal normal subgroup below the Phase-A residual, and `SemilinearSlots` proves with it Theorem 8.3(2) for the 2-group extensions up to dimension 24 and the same piece of Theorem 1.1(4) for finite families. `SolvableOverLarge` proves the `Aut(S)` part of Theorem 8.3(2): the bound on residual commutators passes from the last term of the derived series to the group, with no bound on the number of chief factors. `LargeDimensions` treats the dimensions 16 and 17, `SixteenExtensions` the p-group extensions of the two 16-dimensional families, `OrthogonalEighteen` the groups of minus type of dimension 18, and `MixedFamilies` puts the proved kinds of groups into one family. `SmallAutomorphisms` treats the automorphism groups of the members of the characteristic-2 families which are not simple, `SolvableTopWreaths` the parts of Lemma 8.1(3) with a solvable group on top and the wreaths of degree two, and `NonSolvableTopWreaths` the part of Lemma 8.1(3) with any group on top on at most 24 points.

## 6. How this release was checked

To build and audit the library, run `./scripts/check.sh` as described in [README.md](README.md). It needs Python 3. The script fetches the prebuilt Mathlib files if they are missing, builds the library with a single `lake build CosetCSP` call and runs `scripts/audit.py`. The audit asks Lean for the axioms of every declaration named in `CLAIM_MAP.tsv` and accepts only the three standard axioms. It reads from the type of each declaration which of the two published theorems it takes, and compares this with the status of each row. It also checks that the files `AUDIT.md` and `CLAIMS.json` agree with the result.

After a successful build, the declarations can be checked again:

```bash
./scripts/kernel_replay.sh
```

- Part (a) replays each `CosetCSP` module with `leanchecker`. Mathlib and the Lean core are trusted in this part.
- Part (b) exports every safe `CosetCSP` constant with everything it depends on. Six checkers read this export and start from an empty environment: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. Unsafe and partial constants made by the compiler are not exported; part (a) replays them.
- The script exits with 1 if a checker fails, and with 3 if the built files are missing or out of date, or changed during the run. A checker that declines the export or exceeds the time limit is reported as SKIPPED. A SKIPPED line is not a pass, even if the script exits with 0.
- It needs Python 3, ripgrep, GNU time, `timeout` and the checker programs of the Lean toolchain. `./scripts/kernel_replay.sh --test` runs its self-test, which includes `scripts/test_kernel_replay.py`.

Results for this release:

| Check | Result |
|---|---|
| Date and freeze | 2 December 2026; no Lean source and no comparator file changed after the checks below (only these verification tables were updated) |
| `./scripts/check.sh` (`lake build CosetCSP` from empty + `scripts/audit.py`) | Passed on a fresh checkout in 38m 38s on one core (exit 0, no open-proof warning, working tree clean); prints "Checked 152 Lean declarations against the three permitted standard axioms." |
| `#print axioms` for every declaration named in `CLAIM_MAP.tsv` | 152 declarations: nothing beyond `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`) |
| Kernel replay, part (a): `leanchecker` on each module | 121 modules accepted (the root module only imports) |
| Kernel replay, part (b): six checkers on the export + standalone `nanoda 0.4.32` | All six bundled checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) and standalone `nanoda 0.4.32` accept the export of 4,605 constants (79,424 declaration records; `nanoda` reports 82,099 declarations), none skipped; export axioms `propext`, `Quot.sound`, `Classical.choice`; 3 compiler helpers are not exported (replayed in part (a)) |
| Statement comparison with `lake comparator` (standard, `--paranoid`, and external `nanoda 0.4.32`) | Standard, `--paranoid` (all six kernels), and external `nanoda 0.4.32` (`external_kernels.nanoda` setting in `comparator/README.md`): "Your solution is okay!", 150 theorem statements (none declined or skipped) |

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
