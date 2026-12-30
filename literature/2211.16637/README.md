# Correlation inequalities for linear extensions

Swee Hong Chan, Igor Pak, *Correlation inequalities for linear extensions*, Adv. Math. 458 (2024),
Paper No. 109954.

Source: arXiv:2211.16637 — https://arxiv.org/abs/2211.16637

Formalized in this collection; the authors of the paper were not involved.

For two distinct minimal elements x and y of a poset P with n > 2 elements, the ratio e(P)e(P − x −
y)/(e(P − x)e(P − y)) of numbers of linear extensions lies between n/(n − 1) and 2. The paper proves
the upper bound and related correlation inequalities for the values of a uniformly random linear
extension: a bound for the mixed moment of the positions of two elements, two inequalities that
extend consequences of Stanley's inequality to the first position of a subset, and inequalities for
the labels of the first two positions with two or three disjoint sets of minimal elements. Theorems
1.1, 1.2, 1.6, 1.8, 1.9 and 1.10, Corollaries 1.4 and 1.7, inequality (1.4), Corollaries 3.5, 3.10
and 3.11, and Stanley's inequality (Theorem 1.3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.PosetSorting.correlation_ratio` | proved | For distinct minimal elements x, y of a poset with n > 2 elements, n/(n − 1) ≤ e(P)e(P − x − y)/(e(P − x)e(P − y)) ≤ 2. |
| Theorem 1.1, upper bound | `TopComb.PosetSorting.correlation_upper` | proved | The upper bound with denominators cleared. |
| Theorem 1.1, lower bound | `TopComb.PosetSorting.correlation_lower_ratio` | proved | The lower bound n/(n − 1). |
| Section 8.5, Fishburn's inequality | `TopComb.PosetSorting.fishburn` | proved | The inequality of Fishburn for the numbers of linear extensions after deleting two lower ideals, of which the lower bound in Theorem 1.1 is a special case. |
| Theorem 1.2 | `TopComb.PosetSorting.correlation_positions` | proved | For elements x, y and a uniformly random linear extension f, (E[f(x)f(y)] + E[min{f(x), f(y)}])/(E[f(x)]E[f(y)]) ≤ 2. The elements may coincide. |
| Inequality (1.4) | `TopComb.PosetSorting.correlation_covariance` | proved | The covariance of f(x) and f(y) divided by E[f(x)]E[f(y)] equals E[f(x)f(y)]/(E[f(x)]E[f(y)]) − 1 and is less than 1. |
| Theorem 1.3 (Stanley) | `TopComb.PosetSorting.stanley` | proved | The numbers of linear extensions with f(x) = k satisfy e_{k−1}e_{k+1} ≤ e_k² for k ≥ 2. |
| Theorem 1.3, probabilities | `TopComb.PosetSorting.stanley_prob` | proved | The same inequality for the probabilities P[f(x) = k]. |
| Corollary 1.4, (1.7) | `TopComb.PosetSorting.stanley_tail` | proved | P[f(x) > k − 1]P[f(x) > k + 1] ≤ P[f(x) > k]² for k ≥ 1. |
| Corollary 1.4, (1.8) | `TopComb.PosetSorting.stanley_hit_second` | proved | P[f(x) = 1]P[f(x) > 1] ≤ P[f(x) = 2]. |
| Corollary 1.4, (1.9) | `TopComb.PosetSorting.stanley_miss` | proved | P[f(x) > 2] ≤ P[f(x) > 1]². |
| Theorem 1.6 | `TopComb.PosetSorting.correlation_avoidance` | proved | For a subset A and a poset with at least two elements, P[f_min(A) > 2] ≤ P[f_min(A) > 1]² and P[f_min(A) = 1]P[f_min(A) > 1] ≤ P[f_min(A) = 2]. For empty A the first position is n + 1. |
| Theorem 1.6, tails for all k | `TopComb.PosetSorting.avoidance_logConcave` | proved | P[f_min(A) > k − 1]P[f_min(A) > k + 1] ≤ P[f_min(A) > k]² for every k ≥ 1. |
| Inequality (1.13) | `TopComb.PosetSorting.correlation_misses` | proved | P[1, 2 ∉ f(A)] ≤ P[1 ∉ f(A)]². |
| Inequality (1.14) | `TopComb.PosetSorting.correlation_hit_second` | proved | P[1 ∈ f(A)]P[1 ∉ f(A)] ≤ P[1 ∉ f(A), 2 ∈ f(A)]. |
| Corollary 1.7 | `TopComb.PosetSorting.correlation_first_two` | proved | P[1, 2 ∈ f(A)]P[1, 2 ∉ f(A)] ≤ P[1 ∈ f(A), 2 ∉ f(A)]². |
| Theorem 1.8 | `TopComb.PosetSorting.correlation_first` | proved | For subsets A, B, (E[f_min(A)f_min(B)] + E[f_min(A ∪ B)])/(E[f_min(A)]E[f_min(B)]) ≤ 2. Empty subsets are allowed, with first position n + 1. |
| Theorem 1.9 | `TopComb.PosetSorting.correlation_two_subsets` | proved | For disjoint subsets A, B with B consisting of minimal elements, P[1 ∈ f(A), 2 ∈ f(A↑)]P[1 ∈ f(B), 2 ∈ f(B↑)] ≤ P[1 ∈ f(A), 2 ∈ f(B)]². |
| Theorem 1.10, (1.18) and (1.19) | `TopComb.PosetSorting.correlation_three_ratios` | proved | For disjoint nonempty subsets A, B, C of minimal elements the ratio in (1.18) is at most 2, and some permutation of (A, B, C) makes it at most 1. |
| Theorem 1.10, cleared denominators | `TopComb.PosetSorting.correlation_three_subsets` | proved | The same with denominators cleared; only B and C need to consist of minimal elements. |
| Corollary 3.5 | `TopComb.PosetSorting.correlation_second_moment` | proved | 1 ≤ E[f(x)²]/E[f(x)]² < 2. |
| Corollary 3.5, equality | `TopComb.PosetSorting.correlation_second_moment_eq_one_iff` | proved | The lower bound is attained exactly when x is comparable to every element. |
| Corollary 3.10 | `TopComb.PosetSorting.correlation_two_covers` | proved | If v and w are unique covers of the distinct minimal elements x and y, then e(P − x − v)e(P − y − w) ≤ e(P − x − y)². |
| Corollary 3.11 | `TopComb.PosetSorting.correlation_three_min_cover` | proved | If x, y, z are distinct minimal elements and u is a unique cover of z, then e(P − u − z)e(P − x − y) ≤ 2e(P − x − z)e(P − y − z). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PosetSorting.correlation_ratio` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationUpper.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_upper` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationUpper.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_lower_ratio` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationLower.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.fishburn` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationLower.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_positions` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationPositions.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_covariance` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationMoments.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.stanley` | [Lean file](../../lib/TopComb/PosetSorting/KahnSaks.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.stanley_prob` | [Lean file](../../lib/TopComb/PosetSorting/KahnSaks.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.stanley_tail` | [Lean file](../../lib/TopComb/PosetSorting/StanleyTails.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.stanley_hit_second` | [Lean file](../../lib/TopComb/PosetSorting/StanleyTails.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.stanley_miss` | [Lean file](../../lib/TopComb/PosetSorting/StanleyTails.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_avoidance` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationAvoidance.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.avoidance_logConcave` | [Lean file](../../lib/TopComb/PosetSorting/StanleyTails.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_misses` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationAvoidance.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_hit_second` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationAvoidance.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_first_two` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationAvoidance.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_first` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationPositions.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_two_subsets` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationSubsets.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_three_ratios` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationRatios.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_three_subsets` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationSubsets.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_second_moment` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationMoments.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_second_moment_eq_one_iff` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationMoments.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_two_covers` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationCovers.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.correlation_three_min_cover` | [Lean file](../../lib/TopComb/PosetSorting/CorrelationCovers.lean) | [Audit](../../lib/Audit/Pak.lean) |

## Differences from the paper

The paper proves its inequalities with the combinatorial atlas, a family of hyperbolic matrices. The
formal proofs use the order polytope instead. The upper bound in Theorem 1.1 follows from an
integral formula for the volume of the order polytope over the two minimal coordinates and Berwald's
inequality for moments of concave functions. Theorems 1.9 and 1.10 follow from a second-order volume
bound for slices of the order polytope, which gives a reverse Cauchy–Schwarz inequality for a
bilinear form on the labels of the first two positions.

Theorem 1.2 and Theorem 1.8 are deduced from the upper bound in Theorem 1.1 by adjoining two new
minimal elements below the two marked sets.

The lower bound in Theorem 1.1 is proved through Fishburn's inequality, which is proved with the
four functions theorem for order-preserving maps into finite chains.

Stanley's inequality (Theorem 1.3) is derived from the Kahn–Saks inequality, which follows from the
quadratic inequality between six adjacent counts used for arXiv:2306.09240. Adjoining a minimal
element below a marked set then gives log-concavity of P[f_min(A) > k] for every k, and Corollary
1.4 for singletons. Theorem 1.6 is proved separately with the Bernstein coefficients of the
distribution of the least marked coordinate on the order polytope and the Brunn–Minkowski
inequality.

Theorems 1.6 and 1.8 allow empty subsets, Theorem 1.9 needs only B to consist of minimal elements,
and Theorem 1.2 allows x = y.


## Not formalized

- The enumerative applications of Section 4 to standard Young tableaux, the hook walk, the Bruhat
  order and Euler numbers.
- Conjecture 1.5, Proposition 3.6 on log-concave random variables, the lemmas on hyperbolic matrices
  in Section 5 and the examples of Section 3.
- The final remarks and the conjectures of Section 8.

## Sources consulted

- arXiv:2211.16637v2 (full text)
