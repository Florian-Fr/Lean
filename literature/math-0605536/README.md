# Topology of random clique complexes

Matthew Kahle, *Topology of random clique complexes*, Discrete Mathematics 309(6), 1658–1671; DOI
10.1016/j.disc.2008.02.037 (2009).

Source: arXiv:math/0605536 — https://arxiv.org/abs/math/0605536

Formalized in this collection; the authors of the paper were not involved.

Homology of random clique complexes in the Erdős–Rényi model. The sparse-regime integral homology
vanishing theorem and the retraction onto a sphere.

Formalization: Paper package 2210.11316; TopComb probability library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.6; sparse part of Corollary 3.7(1) | `RandomInvolution.theorem_2_5` | proved | Source uses p=n^α and α<−1/k. Lean uses p=n^(−α) with α(d+1)>1 and all q≥d+1; take d=k−1. HZero ℤ is reduced simplicial integral homology vanishing. |
| Theorem 3.6 (every induced subcomplex) | `TopComb.RandomGraph.whp_hZero_induced` | proved | For p = n^(−α) with α(d+1) > 1, with high probability every induced subcomplex X[W] of the clique complex has H̃_q(X[W]; ℤ) = 0 for all q ≥ d+1; W = V(G) gives Theorem 3.6 with k = d+1. |
| Theorem 3.5, retraction | `TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology_of_limits` | proved | If np^k → ∞ and np^(k+1) → 0 for a sequence p = p(n) in [0,1], with high probability the clique complex of G(n,p) retracts onto a k-sphere, and its reduced integral homology in degree k is nonzero. The case k = 0 is included. |
| Theorem 3.5, ℤ summand | `TopComb.RandomGraph.Kahle.whp_homology_summand_of_limits` | proved | Under the same conditions, with high probability ℤ is a retract, hence a direct summand, of the reduced integral singular homology in degree k. |
| Corollary 3.7(2) | `TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology` | proved | For k ≥ 1 and p = n^(−α) with 1/(k+1) < α < 1/k, with high probability the reduced integral homology in degree k is nonzero, and the clique complex retracts onto a k-sphere. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `RandomInvolution.theorem_2_5` | [Lean file](../../papers/2210.11316/RandomInvolution/Theorem26Weak.lean) | [Audit](../../papers/2210.11316/Audit.lean) |
| `TopComb.RandomGraph.whp_hZero_induced` | [Lean file](../../lib/TopComb/Probability/RandomGraph/SmallSubgraphs.lean) | [Audit](../../lib/Audit/FlagVanishing.lean) |
| `TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology_of_limits` | [Lean file](../../lib/TopComb/Probability/RandomGraph/Kahle.lean) | [Audit](../../lib/Audit/Kahle.lean) |
| `TopComb.RandomGraph.Kahle.whp_homology_summand_of_limits` | [Lean file](../../lib/TopComb/Probability/RandomGraph/Kahle.lean) | [Audit](../../lib/Audit/Kahle.lean) |
| `TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology` | [Lean file](../../lib/TopComb/Probability/RandomGraph/Kahle.lean) | [Audit](../../lib/Audit/Kahle.lean) |

## Differences from the paper

Exponent sign convention is reversed, and the Lean statement gives simultaneous vanishing in all
degrees at least d+1.

With high probability means probability tending to 1. In the results for Theorem 3.6 the homology is
reduced simplicial homology computed from the faces of the clique complex; in the results for
Theorem 3.5 and Corollary 3.7(2) it is reduced singular homology of the geometric realization.


## Not formalized

- Dense-regime connectivity/vanishing (Theorem 3.4), Betti number estimates (Theorems 3.8–3.9 and
  Corollary 3.10).
- The connectivity results Theorems 3.1, 3.2 and Corollary 3.3, and the vanishing for α > −1/(2k+1)
  in Corollary 3.7(1), are not mapped.

## Sources consulted

- https://arxiv.org/pdf/math/0605536 (v3, Theorem 3.6, Corollary 3.7, Theorems 3.4–3.5, 3.8–3.9)
- https://www.sciencedirect.com/science/article/pii/S0012365X08001477
- https://arxiv.org/abs/math/0605536v3 (numbers used for the comparison)
