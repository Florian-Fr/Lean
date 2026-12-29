# Unimodality of f-vectors of cyclic polytopes

László Major, *Unimodality of f-vectors of cyclic polytopes*, arXiv (2011).

Source: arXiv:1106.4597 — https://arxiv.org/abs/1106.4597

Formalized in this collection; the authors of the paper were not involved.

The numbers of faces of a cyclic polytope, listed by dimension, form a log-concave sequence. In
particular they first increase and then decrease, which answers a question of Ziegler. The theorem
on log-concavity and the consequence on unimodality, in all dimensions.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem | `TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope` | proved | The numbers f_(-1), f_0, …, f_d of a cyclic d-polytope satisfy f_(i-1) f_(i+1) ≤ f_i² for 0 ≤ i ≤ d - 1, where f_d = 1. |
| Abstract, unimodality | `TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope` | proved | The sequence f_(-1), f_0, …, f_(d-1) increases weakly up to some index and then decreases weakly. |
| Unimodality with the last entry | `TopComb.Polytopes.isUnimodalUpTo_succ_fVector_cyclicPolytope` | proved | The same for the sequence that ends with f_d = 1. |
| General form for h-vectors | `TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform` | proved | A nonnegative log-concave h-vector without internal zeros and with positive first entry has a log-concave f-vector. |
| General form for simplicial complexes | `TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount` | proved | The same for the f-vector of a simplicial complex. |
| h-vectors of cyclic polytopes | `TopComb.FaceNumbers.cyclicHNumber_mul_succ_le` | proved | The h-vectors of cyclic polytopes are log-concave. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope` | [Lean file](../../lib/TopComb/Polytopes/LogConcaveFaceVectors.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |
| `TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope` | [Lean file](../../lib/TopComb/Polytopes/LogConcaveFaceVectors.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |
| `TopComb.Polytopes.isUnimodalUpTo_succ_fVector_cyclicPolytope` | [Lean file](../../lib/TopComb/Polytopes/LogConcaveFaceVectors.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |
| `TopComb.FaceNumbers.isLogConcaveUpTo_binomialTransform` | [Lean file](../../lib/TopComb/FaceNumbers/LogConcavity.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |
| `TopComb.FaceNumbers.isLogConcaveUpTo_augFaceCount` | [Lean file](../../lib/TopComb/FaceNumbers/LogConcavity.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |
| `TopComb.FaceNumbers.cyclicHNumber_mul_succ_le` | [Lean file](../../lib/TopComb/FaceNumbers/LogConcavity.lean) | [Audit](../../lib/Audit/LogConcaveFaceVectors.lean) |

## Differences from the paper

The number of vertices is at least d + 1, as the paper assumes implicitly for a d-polytope.

Even and odd dimensions are treated together; the paper gives the proof for even dimensions and says
that the odd case is similar.

At the right border of the triangle the formal proof uses the log-concavity of the h-vector. The
induction starts with the first row of the triangle.


## Not formalized

- The results of other authors that the introduction mentions.

## Sources consulted

- arXiv:1106.4597v2 (full text)
