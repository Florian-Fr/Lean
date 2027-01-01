# Random chain complexes of real vector spaces

Ayat Ababneh, Matthew Kahle, *Random chain complexes of real vector spaces*, preprint (2026).

Source: arXiv:2602.10783 — https://arxiv.org/abs/2602.10783

Formalized in this collection; the authors of the paper were not involved.

A random chain complex of real vector spaces of dimensions a_0, …, a_n is a point of the variety of
chain complexes, chosen with a density with respect to the Hausdorff measure of the dimension of the
variety. Almost surely its ranks lie on a stratum of largest dimension, and the dimension of a
stratum is a quadratic polynomial in the ranks. For lengths one and two, for length three under
inequalities on the dimensions, and for equal dimensions in every length, the paper determines the
Betti numbers almost surely; in all these cases their sum is |χ|. Conjecture 5.1 proposes local
inequalities on the dimensions under which this holds in every length. Propositions 2.1 and 2.2,
Lemma 2.3, the law of §2.1 in its first form, Theorems 3.1 to 3.3 and 4.1 to 4.3, the positivity
assertions after Theorem 3.2 and in the proof of Theorem 4.3, and Conjecture 5.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 2.1 | `TopComb.RealChains.exists_iff` | proved | There is a chain complex with the given dimensions and ranks if and only if r_i + r_{i+1} ≤ a_i for 0 ≤ i ≤ n, with r_0 = r_{n+1} = 0. |
| Proposition 2.2 | `TopComb.RealChains.dimension` | proved | For feasible ranks the set of chain complexes with these ranks has Hausdorff dimension d(a, r) = Σ r_i(a_i + a_{i−1} − r_{i−1} − r_i). |
| Proposition 2.2, positive measure | `TopComb.RealChains.positive` | proved | The Hausdorff measure of this dimension of a nonempty rank stratum is positive. |
| Lemma 2.3 | `TopComb.ChainOpt.monotonicity` | proved | Increasing ranks within the feasible region strictly increases d(a, r). Several ranks may increase at once. |
| Section 2.1, the law | `TopComb.RealChains.surface_formula` | proved | The law of a rank stratum is the integral of the density over the stratum divided by its integral over the variety, both with respect to the Hausdorff measure of the dimension of the variety. |
| Section 2.1, smaller strata | `TopComb.RealChains.null_of_smaller` | proved | A rank stratum of smaller dimension than the largest one has measure zero. |
| Section 2.1, normalization | `TopComb.RealChains.exists_law` | proved | For all dimensions there is a bounded continuous density whose integral over the variety is positive and finite, so that the law is a probability measure. |
| Theorem 3.1 | `TopComb.RealChains.one` | proved | For length one, almost surely r_1 = min(a_0, a_1), β_0 = max(a_0 − a_1, 0) and β_1 = max(a_1 − a_0, 0). |
| Theorem 3.2 | `TopComb.RealChains.two` | proved | For length two, almost surely the Betti numbers are given by the five cases of the theorem, and Σ β_i = \|χ\|. In the case a_2 ≥ a_0 + a_1 the last Betti number is a_2 − a_1. |
| After Theorem 3.2, both alternatives | `TopComb.ChainDensity.two_alternatives` | proved | In the case of odd χ both rank vectors of largest dimension have positive probability, for a continuous density with finite surface integral that is positive at some point of each stratum of largest dimension. |
| After Theorem 3.2, densities nonzero almost everywhere | `TopComb.RealChains.two_choices` | proved | The same for a measurable density that is nonzero almost everywhere on the variety, with finite surface integral. |
| Theorem 3.3 | `TopComb.RealChains.three` | proved | For length three, almost surely Σ β_i = \|χ\|. Of the four inequalities of the theorem only a_0 ≤ a_1, the one for i = −1, is assumed. |
| Theorem 4.1 | `TopComb.RealChains.odd` | proved | For odd length and equal dimensions m, almost surely the complex is exact: every homology quotient has dimension zero. The case m = 0 is included. |
| Theorems 4.2 and 4.3 | `TopComb.RealChains.even` | proved | For even length n = 2k and equal dimensions m, almost surely Σ β_i = \|χ\|, the odd Betti numbers vanish, and every even Betti number is ⌊m/(k+1)⌋ or ⌈m/(k+1)⌉. |
| Theorem 4.3, all alternatives | `TopComb.ChainDensity.even_alternatives` | proved | Every distribution of the even Betti numbers with these values and sum m has positive probability, for a continuous density with finite surface integral that is positive at some point of each stratum of largest dimension. |
| Theorem 4.3, densities nonzero almost everywhere | `TopComb.RealChains.even_choices` | proved | The same for a measurable density that is nonzero almost everywhere on the variety, with finite surface integral. |
| Positivity of a stratum | `TopComb.ChainDensity.original` | proved | For a continuous density with finite surface integral, a rank stratum has positive probability if and only if it has largest dimension and the density is positive at some point of it. |
| Dimensions (1,1,1) | `TopComb.ChainDensity.single_pair` | proved | For every linear isomorphism of the space of differentials with the plane there is a bounded continuous probability density on the plane for which the rank vector (1,0) has probability 1 and the rank vector (0,1), also of largest dimension, has probability 0. |
| Conjecture 5.1 through length 6 | `TopComb.RealChains.through_six` | proved | If the local inequalities a_{i−1} + a_{i+1} ≥ a_i hold for all i, the end indices included with zero spaces outside, and n ≤ 6, then almost surely Σ β_i = \|χ\|. |
| Conjecture 5.1 through length 6, ranks | `TopComb.ChainOpt.small_test` | proved | The same statement for rank vectors of largest dimension. |
| Conjecture 5.1, length 7 | `TopComb.ChainOpt.obstruction` | proved | For the dimensions (1,1,2,1,1,2,1,1) the local inequalities hold, and every feasible rank vector has total homology larger than \|χ\| = 0. |
| Conjecture 5.1, length 7, the bound | `TopComb.ChainOpt.seven_forced` | proved | For these dimensions every feasible rank vector has β_0 + β_2 ≥ 1 and β_5 + β_7 ≥ 1. |
| Conjecture 5.1, length 7, almost surely | `TopComb.RealChains.seven_ae` | proved | For these dimensions the total homology is 2 almost surely. |
| Conjecture 5.1, length 7, a law | `TopComb.RealChains.seven_law` | proved | For these dimensions there is a continuous density whose law is a probability measure, and under it the total homology is 2 almost surely. |
| Section 5, every length | `TopComb.RealChains.minimum` | proved | In every length, almost surely the total homology is the least total homology of a chain complex with the given dimensions, and it is computed by the greedy ranks r_{i+1} = min(a_i − r_i, a_{i+1}). |
| Section 5, a test in every length | `TopComb.ChainOpt.Maximum.euler_iff` | proved | A rank vector of largest dimension has total homology \|χ\| exactly when some feasible rank vector does. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.RealChains.exists_iff` | [Lean file](../../lib/TopComb/RealChains/Charts.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.dimension` | [Lean file](../../lib/TopComb/RealChains/Dimension.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.positive` | [Lean file](../../lib/TopComb/RealChains/Dimension.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainOpt.monotonicity` | [Lean file](../../lib/TopComb/ChainOpt/Euler.lean) | [Audit](../../lib/Audit/ChainOpt.lean) |
| `TopComb.RealChains.surface_formula` | [Lean file](../../lib/TopComb/RealChains/Density.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.null_of_smaller` | [Lean file](../../lib/TopComb/RealChains/Surface.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.exists_law` | [Lean file](../../lib/TopComb/RealChains/Witness.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.one` | [Lean file](../../lib/TopComb/RealChains/Results.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.two` | [Lean file](../../lib/TopComb/RealChains/Results.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainDensity.two_alternatives` | [Lean file](../../lib/TopComb/ChainDensity/Alternatives.lean) | [Audit](../../lib/Audit/ChainDensity.lean) |
| `TopComb.RealChains.two_choices` | [Lean file](../../lib/TopComb/RealChains/Patterns.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.three` | [Lean file](../../lib/TopComb/RealChains/Results.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.odd` | [Lean file](../../lib/TopComb/RealChains/Results.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.even` | [Lean file](../../lib/TopComb/RealChains/Results.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainDensity.even_alternatives` | [Lean file](../../lib/TopComb/ChainDensity/Alternatives.lean) | [Audit](../../lib/Audit/ChainDensity.lean) |
| `TopComb.RealChains.even_choices` | [Lean file](../../lib/TopComb/RealChains/Patterns.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainDensity.original` | [Lean file](../../lib/TopComb/ChainDensity/Main.lean) | [Audit](../../lib/Audit/ChainDensity.lean) |
| `TopComb.ChainDensity.single_pair` | [Lean file](../../lib/TopComb/ChainDensity/Plane.lean) | [Audit](../../lib/Audit/ChainDensity.lean) |
| `TopComb.RealChains.through_six` | [Lean file](../../lib/TopComb/RealChains/Minimum.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainOpt.small_test` | [Lean file](../../lib/TopComb/ChainOpt/Test.lean) | [Audit](../../lib/Audit/ChainOpt.lean) |
| `TopComb.ChainOpt.obstruction` | [Lean file](../../lib/TopComb/ChainOpt/Seven.lean) | [Audit](../../lib/Audit/ChainOpt.lean) |
| `TopComb.ChainOpt.seven_forced` | [Lean file](../../lib/TopComb/ChainOpt/Seven.lean) | [Audit](../../lib/Audit/ChainOpt.lean) |
| `TopComb.RealChains.seven_ae` | [Lean file](../../lib/TopComb/RealChains/Minimum.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.seven_law` | [Lean file](../../lib/TopComb/RealChains/Witness.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.RealChains.minimum` | [Lean file](../../lib/TopComb/RealChains/Minimum.lean) | [Audit](../../lib/Audit/RealChains.lean) |
| `TopComb.ChainOpt.Maximum.euler_iff` | [Lean file](../../lib/TopComb/ChainOpt/Total.lean) | [Audit](../../lib/Audit/ChainOpt.lean) |

## Differences from the paper

In the second case of Theorem 3.2, for a_2 ≥ a_0 + a_1, the display prints the last Betti number as
a_1 − a_2. This is read as a misprint for a_2 − a_1: the remark on boundary cases after the theorem
and the proof, which uses the ranks (0, a_1), give a_2 − a_1, and the printed value is negative for
a_2 > a_1. The formal statement uses a_2 − a_1.

The text after Theorem 3.2 and the proof of Theorem 4.3 state that each tied rank vector of largest
dimension occurs with positive probability. With §2.1, which allows any bounded continuous
probability density, this does not hold as printed. In dimensions (1,1,1) the chain complexes form
the union of the two coordinate axes in the plane of pairs (d_1, d_2), and a tent density centred at
a point of one axis, with radius less than 1, gives the rank vectors (1,0) and (0,1) the
probabilities 1 and 0. The assertion holds for the Gaussian density, and for every continuous
density with finite surface integral that is positive at some point of each stratum of largest
dimension; it is formalized in this form and for densities nonzero almost everywhere on the variety.
The almost sure statements on the Betti numbers are not affected. The Gaussian case itself is not
formalized, and no formal statement exhibits, for general dimensions, a density with all hypotheses
of the positivity results.

Conjecture 5.1 does not hold as stated. For the dimensions (1,1,2,1,1,2,1,1) all local inequalities
a_{i−1} + a_{i+1} ≥ a_i hold, both with and without the end indices, and χ = 0. Every chain complex
with these dimensions has β_0 + β_2 ≥ 1 and β_5 + β_7 ≥ 1, so its total homology is at least 2, and
the total is 2 almost surely. The dimensions (1,1,1,0,0,1,1,1), two copies of (1,1,1), are a simpler
example of the same kind. With the inequalities at the end indices included, the conjecture holds
through length 6, so 7 is the least length of such an example. The formal proofs for the example are
deterministic and do not depend on the density.

The definition of P(Y | X) in §2.1 is read with a surface integral of the density over the variety
that is positive and finite; the formal law is a probability measure under this condition. The
almost sure statements are proved for every weight function, without hypotheses.

The Hausdorff measure is taken on the space of differentials with the maximum of the operator norms.
Null sets and sets of positive measure are the same as for the Euclidean metric of the matrix
entries (RealChainMetric.area_null), so the almost sure and positivity statements transfer. The
declarations RealChainMetric.coordinates and ChainDensity.planeCoords are unspecified linear
isomorphisms with a Euclidean space, not the coordinates given by the matrix entries, and the
docstring of RealChainMetric.euclidean, which speaks of the ordinary Euclidean Hausdorff measure,
overstates this. The statements in ChainDensity hold for every linear isomorphism, and so for the
matrix entries as well; RealChainMetric.euclidean gives only that the law is concentrated on the
strata of largest dimension.

Theorems 3.3 and 4.1 to 4.3 are proved in stronger forms: Theorem 3.3 assumes only a_0 ≤ a_1, and
Theorems 4.1 to 4.3 include equal dimensions m = 0. The ceiling in Theorem 4.3 is written (m + k)/(k
+ 1) with division of natural numbers. Theorem 4.1 is stated for the homology quotients of the
complex. Lemma 2.3 allows several ranks to increase at once.

The theorems on the maximizers are proved through the identity 2 d(a, r) + Σ β_i² = Σ a_i², in place
of the Hessian of d.

Further readings of misprints: in the proof of Theorem 3.2 the term r_2(a_1 + a_3) is read as
r_2(a_1 + a_2); in the proof of Theorem 4.1 the function d with negative definite Hessian is read as
concave; in the proof of Theorem 4.2 the sum Σ_{i=1}^n β_i = m is read as starting at i = 0, and the
last sum Σ_{i=1}^m r_i = nm/2 as running over i = 1, …, n; the proof of Theorem 4.3 cites the proof
of Theorem 4.1 for Σ r_i = nm/2, read as Theorem 4.2; and in the expansion of g in the same proof
the sign between the first two squares is read as +.


## Not formalized

- The second definition of P(Y | X) in §2.1, by limits over shrinking neighbourhoods, and its
  equivalence with the first.
- The Gaussian density as a special case.
- The example with exponentially many Betti vectors after Theorem 4.3, and the other questions of
  §5.

## Sources consulted

- arXiv:2602.10783v1 (full text)
