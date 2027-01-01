# An optimal algorithm for computing minimal homology presentation and resolution in 2-parameter

Tamal K. Dey, Maksim Lavrenko, Saayan Mukherjee, *An optimal algorithm for computing minimal
homology presentation and resolution in 2-parameter*, preprint (2026).

Source: arXiv:2612.05934 — https://arxiv.org/abs/2612.05934

Formalized in this collection; the authors of the paper were not involved.

A minimal presentation describes the homology of a complex that is filtered in two parameters by
generators and relations. The paper gives an algorithm that computes a minimal presentation, a
minimal free resolution and the Betti table in the time of a matrix multiplication, and shows that
no faster method is possible if matrix multiplication cannot be faster. The formal part contains the
algorithm with its correctness and its bound in a charged model of matrix operations, and the
reduction of matrix multiplication to one call of any algorithm for minimal presentations.
Propositions 7, 10 and 16, Theorems 9, 11, 13, 15 and 17, the minimal resolution and the Betti table
of Section 6, and the ordered column reduction of Algorithm 1 with the bound of Remark 6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Algorithm 1 | `TopComb.PresentationReduction.oneParam_spec` | proved | For finite ordered rows and columns over any field, the ordered column reduction returns a reduced matrix A V with a unit upper triangular matrix V, and returns V on request. |
| Remark 6, rectangular matrices | `TopComb.PresentationReduction.oneParam_tall` | proved | For at most m rows and n > 0 columns the charged cost of the reduction is at most C(ω)(m + n)n^(ω-1), for every ω > 2. |
| Remark 6 | `TopComb.PresentationReduction.oneParam_bound` | proved | The same reduction costs at most C(ω)(m + n)^ω. |
| Proposition 7 | `TopComb.BigradedAlgorithm.First.lex_reduced` | proved | After the first reduction the kernel vectors have pairwise distinct lexicographic pivots. |
| Proposition 7, second order | `TopComb.BigradedAlgorithm.First.colex_reduced` | proved | After the second reduction they have pairwise distinct colexicographic pivots. |
| Theorem 9 | `TopComb.BigradedAlgorithm.Kernel.graded_basis` | proved | At every grade g, a vector of grade at most g in the kernel has unique coordinates in the basis vectors of grade at most g. So the computed vectors form a graded basis of the kernel. |
| Theorem 11(i) | `TopComb.BigradedAlgorithm.Kernel.pivot_pairs` | proved | Any two kernel bases with distinct lexicographic and distinct colexicographic pivots have the same set of pivot pairs. |
| Theorem 11(ii), redundant relations | `TopComb.BigradedAlgorithm.Kernel.keep_iff` | proved | A relation is kept exactly if no pivot pair is the diagonal pair at its index. |
| Theorem 11(ii), minimality | `TopComb.BigradedAlgorithm.Kernel.irredundant` | proved | No relation among the kept columns has a nonzero coefficient at a column of its own grade. |
| Theorem 13 | `TopComb.BigradedAlgorithm.Cancellation.quotient` | proved | Cancellation of the matched rows and columns preserves the presented module. |
| Theorem 13, minimality | `TopComb.BigradedAlgorithm.Cancellation.minimal` | proved | The result of the cancellation is a minimal presentation in the sense of the matrix criterion. |
| Section 6, the algorithm | `TopComb.BigradedAlgorithm.solve` | proved | For two composable free bigraded differentials with ranks at most n, the algorithm returns a minimal presentation of the homology together with a second differential, all ranks at most n. The presentation of Proposition 10 and the deletion of redundant relations in Theorem 11(ii) are its first steps. |
| Section 6, minimal resolution | `TopComb.BigradedAlgorithm.Solution.exact` | proved | The second differential is a graded basis of the kernel of the minimal presentation, so the three free modules form a free resolution. |
| Section 6, minimality of the resolution | `TopComb.BigradedAlgorithm.Solution.higher_strict` | proved | The second differential has no nonzero entry between a relation and a syzygy of the same grade. |
| Betti table | `TopComb.BigradedAlgorithm.Solution.betti_spec` | proved-weaker | The Betti numbers in degrees 0, 1 and 2 count the grades of the generators, relations and syzygies of the computed resolution, and the higher ones vanish. |
| Theorem 15, the cost of one run | `TopComb.BigradedAlgorithm.Work.solve_le` | proved | The charged cost of the algorithm on an input with all ranks at most n > 0 is at most a constant multiple of n^ω, for every ω > 2. |
| Theorem 15 | `TopComb.BigradedAlgorithm.compute_le` | proved | The algorithm with its charged cost, rounded up to an integer, is at most (C(ω) + 1)n^ω. |
| Theorem 15, worst case | `TopComb.BigradedAlgorithm.worst_le` | proved | The supremum of the charged cost over all inputs with ranks at most m is O(m^ω). |
| Proposition 16 | `TopComb.BigradedReduction.Boundary.Presentation.rigidity` | proved | If the grades of the generators and the grades of the relations of a minimal presentation are pairwise incomparable, every other minimal presentation of the same module has the same grades, and its matrix differs only by nonzero factors on the rows and columns. |
| Proposition 16, field with two elements | `TopComb.BigradedReduction.Boundary.Presentation.rigidity_of_card_two` | proved | Over a field with two elements the two matrices agree after the rows and columns are matched by grade. |
| Theorem 17, algebraic part | `TopComb.BigradedReduction.reduction` | proved | For n > 0, every presentation of the homology of the complex in Figure 6 with n + 1 generators and n + 1 relations yields the product of the two matrices by the printed quotient of four entries, and the denominators are not zero. |
| Theorem 17, size of the complex | `TopComb.BigradedReduction.card_index` | proved | Both nonzero modules of the complex have rank 2n + 1. |
| Theorem 17, cancellation | `TopComb.BigradedReduction.Blocks.cancel` | proved | Cancellation of an identity block in a graded matrix gives a presentation of the same module by the Schur complement. |
| Theorem 17, reduced matrix | `TopComb.BigradedReduction.reduced_entry` | proved | The entries of the reduced matrix outside of the extra row and column are the negative entries of the product. |
| Theorem 17, minimality | `TopComb.BigradedReduction.reduced_minimal` | proved | The reduced matrix is a minimal presentation for n > 0. |
| Theorem 17, minimal ranks | `TopComb.BigradedReduction.minimal_iff_card` | proved | A presentation of this homology satisfies the matrix criterion for minimality if and only if it has n + 1 generators and n + 1 relations. |
| Theorem 17, quotient of four entries | `TopComb.BigradedReduction.recover_eq_mul` | proved | The quotient of four entries gives the product for every matching of the rows and columns by grade. |
| Theorem 17, recovery | `TopComb.MatrixLower.Answer.decode_eq` | proved | The decoder finds the rows and columns by their grades in any order of the answer and returns the product by the quotient of four entries. |
| Theorem 17 | `TopComb.MatrixLower.one_call` | proved-weaker | For every solver whose work on inputs of rank 2n + 1 is at most T(2n + 1), one call returns the product of two n × n matrices. Construction of the input, the scans of the grade lists and the recovery of all entries take at most 40n² unit operations, so the total work is at most T(2n + 1) + 40n². |
| Theorem 17, exponents | `TopComb.MatrixLower.one_call_power` | proved-weaker | If T(m) ≤ b m^c eventually for some c ≥ 2, the product costs at most (b 3^c + 40)n^c eventually. |
| Equation (4) and presentations | `TopComb.BigradedReduction.Boundary.presentation_iff_iso` | proved | A graded matrix presents a module exactly if its graded cokernel is isomorphic to the module. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PresentationReduction.oneParam_spec` | [Lean file](../../lib/TopComb/PresentationReduction/Algorithm.lean) | [Audit](../../lib/Audit/PresentationReduction.lean) |
| `TopComb.PresentationReduction.oneParam_tall` | [Lean file](../../lib/TopComb/PresentationReduction/Complexity.lean) | [Audit](../../lib/Audit/PresentationReduction.lean) |
| `TopComb.PresentationReduction.oneParam_bound` | [Lean file](../../lib/TopComb/PresentationReduction/Complexity.lean) | [Audit](../../lib/Audit/PresentationReduction.lean) |
| `TopComb.BigradedAlgorithm.First.lex_reduced` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Double.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.First.colex_reduced` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Double.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Kernel.graded_basis` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Kernel.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Kernel.pivot_pairs` | [Lean file](../../lib/TopComb/BigradedAlgorithm/PivotPairs.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Kernel.keep_iff` | [Lean file](../../lib/TopComb/BigradedAlgorithm/PivotPairs.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Kernel.irredundant` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Redundant.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Cancellation.quotient` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Cancellation.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Cancellation.minimal` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Cancellation.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.solve` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Resolution.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Solution.exact` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Resolution.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Solution.higher_strict` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Resolution.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Solution.betti_spec` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Resolution.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.Work.solve_le` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Complexity.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.compute_le` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Optimal.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedAlgorithm.worst_le` | [Lean file](../../lib/TopComb/BigradedAlgorithm/Optimal.lean) | [Audit](../../lib/Audit/BigradedAlgorithm.lean) |
| `TopComb.BigradedReduction.Boundary.Presentation.rigidity` | [Lean file](../../lib/TopComb/BigradedReduction/Rigidity.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.Boundary.Presentation.rigidity_of_card_two` | [Lean file](../../lib/TopComb/BigradedReduction/Rigidity.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.reduction` | [Lean file](../../lib/TopComb/BigradedReduction/Recovery.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.card_index` | [Lean file](../../lib/TopComb/BigradedReduction/Construction.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.Blocks.cancel` | [Lean file](../../lib/TopComb/BigradedReduction/Cancellation.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.reduced_entry` | [Lean file](../../lib/TopComb/BigradedReduction/Construction.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.reduced_minimal` | [Lean file](../../lib/TopComb/BigradedReduction/Construction.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.minimal_iff_card` | [Lean file](../../lib/TopComb/BigradedReduction/Recovery.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.BigradedReduction.recover_eq_mul` | [Lean file](../../lib/TopComb/BigradedReduction/Recovery.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |
| `TopComb.MatrixLower.Answer.decode_eq` | [Lean file](../../lib/TopComb/MatrixLower/RecoveryCost.lean) | [Audit](../../lib/Audit/MatrixLower.lean) |
| `TopComb.MatrixLower.one_call` | [Lean file](../../lib/TopComb/MatrixLower/Transfer.lean) | [Audit](../../lib/Audit/MatrixLower.lean) |
| `TopComb.MatrixLower.one_call_power` | [Lean file](../../lib/TopComb/MatrixLower/Transfer.lean) | [Audit](../../lib/Audit/MatrixLower.lean) |
| `TopComb.BigradedReduction.Boundary.presentation_iff_iso` | [Lean file](../../lib/TopComb/BigradedReduction/Cokernel.lean) | [Audit](../../lib/Audit/BigradedReduction.lean) |

## Differences from the paper

Theorem 9 is also Theorem 19 of Bauer, Lenzen and Lesnick (SoCG 2023), as the paper says; the other
results are new in the paper. The kernel computation follows the two reductions in the lexicographic
and the colexicographic order. Coordinates in the kernel basis come from the two triangular changes
of basis, in place of the augmented reduction of Algorithm 3.

The ordered reduction of Algorithm 1 is a divide-and-conquer reduction on rectangular matrices with
block inversion of triangular matrices, in place of the cited algorithm of Morozov and Skraba
applied to a square matrix. Its bound C(ω)(m + n)n^(ω-1) is at least as strong as O((m + n)^ω).

The cancellation of trivial pairs in Theorem 13 reduces each block of equal grade and applies the
inverse of one triangular change of basis, in place of the loop of Algorithm 4 and the reduction of
Appendix A.

The second differential of the resolution is computed by one more kernel computation on the minimal
presentation, which Section 6 allows, in place of the slicing in Theorem 14.

Algorithmic results are proved in a charged model: a product of square matrices of side s costs s^ω,
the operations of each reduction are listed and charged, and label comparisons, scans, copies and
tabulation receive a flat charge of 128n². The bounds hold for every real ω > 2. The paper has 2 < ω
< 2.373.

In Theorem 17 the work of the solver is the number it reports, and the bound T is a hypothesis on
this number. Reads of coefficients, field operations, table accesses and the scans of the grade
lists are counted in the reduction.

The Betti numbers are counts of the grades in the computed resolution. That they do not depend on
the minimal resolution is not shown.

Minimality is expressed by the matrix criterion of Section 5.3: no nonzero entry with equal row and
column grade and no redundant column. The equivalence with smallest ranks is formalized for the
complex of Theorem 17. For general modules the paper obtains it from the graded Nakayama lemma in
Appendix B.

Proposition 16 in the paper uses that minimal presentations are unique up to graded isomorphism. The
formal proof lifts the identity of the module to maps between the two presentations in both
directions and does not need this fact.


## Not formalized

- Theorem 19, the optimal bound Θ(n^ω) under the assumption that matrix multiplication has
  worst-case complexity Θ(n^ω). In the formal cost model the hypothesis on multiplication that the
  Lean statement uses is provable from the definitions, because every run at size n is charged at
  least n^ω; so the Lean theorem only bounds the charge of the one algorithm of Theorem 15.
- Theorem 14, the extraction of the second differential by slicing the kernel computed in the
  minimization.
- Propositions 3 and 4 and Theorem 5 on graded bases in any number of parameters, which the formal
  proof of Theorem 9 does not use.
- The proposition in Appendix A that reduces the semi-exhaustive reduction to an exhaustive one, and
  the graded Nakayama lemma in Appendix B.
- Remark 18, the question for complexes from simplicial bifiltrations, and the experiments and
  optimizations in Section 7 and Appendix C.

## Sources consulted

- arXiv:2612.05934v1 (full text)
