# Classifying unavoidable Tverberg partitions

Boris Bukh, Po-Shen Loh, Gabriel Nivasch, *Classifying unavoidable Tverberg partitions*, Journal of
Computational Geometry 8(1), 174–205; DOI 10.20382/jocg.v8i1a9 (2017).

Source: arXiv:1611.01078 — https://arxiv.org/abs/1611.01078

Formalized in this collection; the authors of the paper were not involved.

Characterizes candidate unavoidable order types of Tverberg partitions and derives results on
stretched configurations. The colorful-type characterization, via Pór’s theorem, and the
stretched-point characterization.

Formalization: Paper packages 1702.05466 and 1809.03268; Pór universality library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Conjecture 1.3 (colorful half) and Theorem 1.2 (second half) | `AffineTverbergType.conjecture_2_3` | proved-weaker | For all r ≥ 2 and d: colorful types occur in every sufficiently long generic sequence (first half of Conjecture 1.3), and for a non-colorful type there are arbitrarily long generic sequences avoiding it (Tv_I avoidable, the second half of Theorem 1.2). The second half of Conjecture 1.3, that ¬Tv_I is unavoidable for non-colorful I, is stronger and is not stated. Proved via Pór’s theorem. |
| Theorem 1.4 | `AffineTverbergType.theorem_2_4` | proved-weaker | This named theorem covers the first two printed cases (d ≤ 2; d = 3 with parts of sizes 2, 3, 4, …, 4) in the form of conjecture_2_3 (colorful types unavoidable, other types avoidable). conjecture_2_3 also gives the colorful half of the cases d = r = 3 and the zigzag type for d = 4. The half “¬Tv_I unavoidable” for non-colorful I is not stated. |
| Stretched configuration characterization (used in §1) | `FairSplittings.theorem_6_2` | proved | In the chosen stretched construction, at T(d,r) points the Tverberg tuples are exactly colorful tuples. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `AffineTverbergType.conjecture_2_3` | [Lean file](../../papers/1702.05466/AffineTverbergType/Remarks.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `AffineTverbergType.theorem_2_4` | [Lean file](../../papers/1702.05466/AffineTverbergType/Remarks.lean) | [Audit](../../papers/1702.05466/Audit.lean) |
| `FairSplittings.theorem_6_2` | [Lean file](../../papers/1809.03268/FairSplittings/Stretched.lean) | [Audit](../../papers/1809.03268/Audit.lean) |

## Differences from the paper

The universal theorem uses general-position sequences; the proof is Pór’s, and the explicit Theorem
1.4 wrapper contains only two cases although the general statement entails the other two.

A Tverberg type is encoded as c : {0, …, (r−1)(d+1)} → [r] (the paper’s string, positions from 0);
it is colorful if each window {(r−1)k, …, (r−1)k+(r−1)}, k = 0, …, d, meets every class exactly
once. Genericity is read as general position of the lifted points (1, xᵢ): for every p ≤ d+1, any p
of them cut to their first p coordinates are linearly independent (TopComb.GP); for p < d+1 this
also asks general position of projections, whereas the paper asks that the defining polynomials do
not vanish.

The paper’s Theorem 1.2 says Tv_I is avoidable for non-colorful I and ¬Tv_I is avoidable for
colorful I; Conjecture 1.3 says Tv_I is unavoidable for colorful I and ¬Tv_I unavoidable otherwise
(checked against arXiv:1611.01078v3, §1.1). The Lean statement is the conjunction of the first half
of the conjecture with the second half of the theorem.


## Not formalized

- The exact (r−1)!^d count for stair-Tverberg/stretched-grid partitions and other geometric
  predicates are not mapped.
- The second half of Conjecture 1.3 (¬Tv_I unavoidable for non-colorful I), hence that half of
  Theorem 1.4; the first half of Theorem 1.2 (the stretched diagonal); the stair-convex count of
  Corollary 4.12 and Theorem 4.15. FairSplittings.theorem_6_2 is a related characterization on the
  stretched moment curve, not the paper’s stretched diagonal.

## Sources consulted

- https://jocg.org/index.php/jocg/article/view/3035
- https://jocg.org/index.php/jocg/article/download/3035/2752/7967 (Theorem 1.2, Conjecture 1.3,
  Theorem 1.4)
- https://arxiv.org/abs/1611.01078v3 (Theorem 1.2, Conjecture 1.3, Theorem 1.4 and the definitions
  of avoidable/unavoidable in §1, re-read on 2026-12-18)
