# Colorful fractional Helly theorem via weak saturation

Debsoumya Chakraborti, Minho Cho, Jinha Kim, Minki Kim, *Colorful fractional Helly theorem via weak
saturation*, arXiv (2024).

Source: arXiv:2408.15093 — https://arxiv.org/abs/2408.15093

Formalized in this collection; the authors of the paper were not involved.

The sets of d + 1 vertices that are not faces of a d-collapsible complex form a weakly saturated
hypergraph for a complete multipartite hypergraph with one large part. Weak saturation numbers,
computed with linear algebra, then give the optimal bounds in the fractional Helly theorem and in
its colorful version. All numbered statements: Theorems 1.1 to 1.5, Proposition 1.6 and Lemma 3.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 (1) | `TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces` | proved | Let a d-collapsible complex on n vertices have only faces with at most d + r ≤ n vertices. The sets of d + 1 vertices that are not faces form a weakly saturated hypergraph for the complete multipartite hypergraph with d parts of size 1 and one part of size n - d - r + 1. |
| Theorem 1.5 (2) | `TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces` | proved | For d + 1 color classes of sizes n_i in which the faces have at most r_i vertices, the rainbow sets that are not faces form a directed weakly saturated hypergraph for the family of the hypergraphs with one part of size n_i - r_i + 1 and d parts of size 1. |
| Proposition 1.6 (1) | `TopComb.WeakSaturation.weakSaturationNumber_complete` | proved | In the complete (d + 1)-uniform hypergraph on n vertices the weak saturation number of the hypergraph in Theorem 1.5 (1) is C(n - r, d + 1). |
| Proposition 1.6 (2) | `TopComb.WeakSaturation.weakSaturationNumber_multipartite` | proved | In the complete (d + 1)-partite hypergraph the directed weak saturation number of the family in Theorem 1.5 (2) is the product of the numbers n_i - r_i. |
| Lemma 3.1 | `TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card` | proved | If the vector of every edge of a copy lies in the span of the vectors of the other edges of the copy, then a weakly saturated hypergraph has at least as many edges as the dimension of the span of all vectors. |
| Theorem 1.4 | `TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le` | proved | A d-collapsible complex with color classes of sizes n_i in which the faces have at most r_i vertices has at most ∏ n_i - ∏ (n_i - r_i) rainbow faces with d + 1 vertices. |
| Theorem 1.1 | `TopComb.Leray.ncard_nonempty_iInter_add_choose_le_of_convex` | proved | If no d + r + 1 of n ≥ d + r convex sets in a d-dimensional space have a common point, then at most C(n, d + 1) - C(n - r, d + 1) of the families of d + 1 sets have a common point. |
| Theorem 1.2 | `TopComb.Leray.colorful_helly_of_convex` | proved | The colorful Helly theorem for convex sets. |
| Theorem 1.3 (1) | `TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le` | proved | The fractional Helly theorem for d-collapsible complexes on n ≥ d + r vertices, by weak saturation. |
| Theorem 1.3 (2) | `TopComb.Leray.IsCollapsible.exists_colorClass_mem` | proved | The colorful Helly theorem for d-collapsible complexes. |
| Section 1.2, weak saturation without an order | `TopComb.WeakSaturation.isWeaklySaturated_iff` | proved | A hypergraph is weakly saturated if and only if every hypergraph between it and the host, except the host, can be enlarged by an edge that completes a copy. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.WeakSaturation.weakSaturationNumber_complete` | [Lean file](../../lib/TopComb/WeakSaturation/CompleteMultipartite.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.WeakSaturation.weakSaturationNumber_multipartite` | [Lean file](../../lib/TopComb/WeakSaturation/CompleteMultipartite.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.WeakSaturation.IsWeaklySaturated.finrank_span_le_card` | [Lean file](../../lib/TopComb/WeakSaturation/Basic.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.ncard_nonempty_iInter_add_choose_le_of_convex` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.colorful_helly_of_convex` | [Lean file](../../lib/TopComb/Leray/TopologicalHelly.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.Leray.IsCollapsible.exists_colorClass_mem` | [Lean file](../../lib/TopComb/Leray/CollapseSaturation.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |
| `TopComb.WeakSaturation.isWeaklySaturated_iff` | [Lean file](../../lib/TopComb/WeakSaturation/Basic.lean) | [Audit](../../lib/Audit/CollapseSaturation.lean) |

## Differences from the paper

The order of the edges in a weak saturation sequence is replaced in the proofs by a criterion that
is equivalent to the definition.

The vectors in general position are the evaluations of polynomials of bounded degree at different
points. The dimension of the span is bounded from below by an explicit triangular system.

The conditions r_i ≤ n_i are not needed, if a negative difference n_i - r_i is read as 0. In Theorem
1.3 (2) the complex contains at least the empty face.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2408.15093 (full text)
