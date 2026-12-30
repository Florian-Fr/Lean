# Higher-dimensional Heawood inequalities and ranks of partial matrices

**Resolves the conjecture of Skopenkov and Styrt on joins in `2k`-manifolds, and answers a question of
Patáková on Radon numbers of surfaces.**

This package contains new results. They have not been published in a journal or on the arXiv.

Heawood's inequality bounds the size of a complete graph in a surface by the genus. In dimension `2k`
the middle Betti number `β_k(M) = dim H_k(M; ℤ/2)` of a manifold `M` takes the role of the genus. W.
Kühnel conjectured how large `β_k(M)` must be if the `k`-skeleton of a simplex embeds in `M`; for
piecewise linear embeddings in closed PL manifolds this is a theorem of K. Adiprasito (Remark 4.9 of
[arXiv:1812.10454](https://arxiv.org/abs/1812.10454)) together with K. Adiprasito and Z. Patáková
([arXiv:2404.12265](https://arxiv.org/abs/2404.12265)), and its formal proof is part of TopComb
([`KuehnelBounds/Embeddings.lean`](../../lib/TopComb/KuehnelBounds/Embeddings.lean)).

A. Skopenkov and O. Styrt conjectured that the same order of growth holds for maps under which
disjoint faces intersect only evenly (*Embeddability of joinpowers, and minimal rank of partial
matrices*, [arXiv:2305.06339](https://arxiv.org/abs/2305.06339), Conjecture 1.7(a)): if the join
`[n]^{*(k+1)}` of `k + 1` sets of `n ≥ 3` points has such a map to a `2k`-manifold `M`, then
`β_k(M) ≥ c_k n^{k+1}`. For `k = 1` this was proved by R. Fulek and J. Kynčl
([arXiv:1903.08637](https://arxiv.org/abs/1903.08637)); for `k ≥ 2` the best bound was quadratic in `n`
(S. Dzhenzher and A. Skopenkov, [arXiv:2208.04188](https://arxiv.org/abs/2208.04188)).

**Theorem.** Let `k ≥ 1` and `n ≥ 4`. If `[n]^{*(k+1)}` has a homological `ℤ/2`-embedding in a
`2k`-manifold `M`, then `β_k(M) ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k`. In particular there is a
`c_k > 0` with `β_k(M) ≥ c_k n^{k+1}` for all `n ≥ 3`.

Here `M` is any topological manifold: it need not be compact, connected or piecewise linear, and it may
have a boundary. Homological embeddings include embeddings, almost embeddings and maps under which
disjoint faces intersect evenly. The same order of growth follows for complete `k`-dimensional
complexes on `n` vertices. On surfaces, Radon numbers of families whose intersections have a bounded
number of path components grow like the square root of the Euler genus, which answers a question of
Z. Patáková (*Bounding Radon numbers via Betti numbers*, [arXiv:1908.01677](https://arxiv.org/abs/1908.01677),
Problem 2). The main tool is a theorem on partial matrices whose entries are prescribed where two
sets of labels are disjoint: the smallest rank of a completion is determined up to a factor that
depends only on the sizes of these sets.

Every result below is proved without `sorry` and without literature hypotheses, and depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library; this
package collects the results. Names are in `TopComb`. [`formalization.yaml`](formalization.yaml)
records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Joins in `2k`-manifolds: `β_k(M) ≥ 2^{1-(k+1)²} n^{k+1} - (2k+3) n^k` for `n ≥ 4` | `Heawood.VanKampen.join_bound`, `join_bound_large`, `exists_join_bound` | [`JoinBound.lean`](../../lib/TopComb/Heawood/VanKampen/JoinBound.lean) |
| `β_k(M) ≥ 1` for `n ≥ 3` | `Heawood.VanKampen.one_le_of_join` | [`JoinBound.lean`](../../lib/TopComb/Heawood/VanKampen/JoinBound.lean) |
| The same for manifolds with boundary and for continuous almost embeddings | `Heawood.VanKampen.join_bound_of_boundary`, `join_bound_of_almostEmbedding` | [`JoinBoundary.lean`](../../lib/TopComb/Heawood/VanKampen/JoinBoundary.lean), [`Embeddings.lean`](../../lib/TopComb/Heawood/VanKampen/Embeddings.lean) |
| The van Kampen obstruction is a Gram matrix of intersection numbers, over `ℤ/2` | `EquivariantDiagonal.vanKampen_eq_gram` | [`VanKampenGram.lean`](../../lib/TopComb/EquivariantDiagonal/VanKampenGram.lean) |
| Octahedral matrices of joins and the form on cycles | `Heawood.VanKampen.octahedral_of_manifold`, `rank_cycleForm_le`, `cycleForm_parity`, `cycleForm_eq_zero` | [`JoinBound.lean`](../../lib/TopComb/Heawood/VanKampen/JoinBound.lean), [`CycleForm.lean`](../../lib/TopComb/Heawood/VanKampen/CycleForm.lean) |
| Rank bound for admissible forms (octahedral matrices) | `Heawood.Main.admissible_rank_bound`, `admissible_rank_large` | [`Main.lean`](../../lib/TopComb/Heawood/Rank/Main.lean) |
| Complete skeleta: `β_k(M) ≥ c'_k n^{k+1}` and `n ≤ C_k (1 + β_k(M)^{1/(k+1)})` | `Heawood.exists_skeleton_bounds` | [`SkeletonManifold.lean`](../../lib/TopComb/Heawood/SkeletonManifold.lean) |
| Robustly conic complexes: `β_k(M) ≥ a f_k(K) - b f_{k-1}(K)` | `Heawood.conic_embedding_bound`, `exists_conic_embedding_bound` | [`ConicEmbedding.lean`](../../lib/TopComb/Heawood/ConicEmbedding.lean) |
| Rank of forms on cycles of robustly conic complexes; reduced homology of conic complexes | `Heawood.rank_conicForm`, `subsingleton_redHom_of_weaklyConic` | [`ConicForm.lean`](../../lib/TopComb/Heawood/ConicForm.lean), [`ConicExact.lean`](../../lib/TopComb/Heawood/ConicExact.lean) |
| Radon and Helly numbers in `2k`-manifolds | `Heawood.exists_radon_bounds`, `exists_radon_bounds_homology` | [`SkeletonManifold.lean`](../../lib/TopComb/Heawood/SkeletonManifold.lean) |
| Dense random complexes: `β_k(M) ≥ c_k f_k(X)` with high probability | `Heawood.random_clique_embedding_bound`, `random_linialMeshulam_embedding_bound` | [`RandomManifold.lean`](../../lib/TopComb/Heawood/RandomManifold.lean) |
| Partial matrices: `rank Y ≤ q μ`, and a completion of rank at most `q rank Y` | `PartialMatrix.LabeledPartialMatrix.generic_rank_le`, `exists_completion_generic` | [`Completion.lean`](../../lib/TopComb/PartialMatrix/Completion.lean) |
| Partial matrices: `D(X) ≤ μ ≤ 2q(2e+1)^{r+s} D(X)`, also over an infinite field | `PartialMatrix.LabeledPartialMatrix.rectangle_bounds`, `rectangle_bounds_infinite` | [`Rectangles.lean`](../../lib/TopComb/PartialMatrix/Rectangles.lean) |
| The quotient `μ / D(X)` can be arbitrarily close to 4 | `PartialMatrix.exists_quotient_four` | [`QuotientFour.lean`](../../lib/TopComb/PartialMatrix/QuotientFour.lean) |
| Radon numbers on surfaces: at most a constant times the square root of the Euler genus, for spaces with arbitrarily fine triangulations whose links have the homology of spheres (another form) | `DenseBipartite.EulerGenus.radonFree_sqrt_bound_eulerGenus` | [`EulerGenus.lean`](../../lib/TopComb/DenseBipartite/EulerGenus.lean) |
| Dense bipartite graphs, almost embeddings and ranks | `DenseBipartite.dense_bipartite_extract`, `DenseBipartite.Rank.dense_cycle_rank_of_gram`, `SurfaceRadon.radonFree_dense_almostEmbedding_of_le` | [`DependentRandomChoice.lean`](../../lib/TopComb/DenseBipartite/DependentRandomChoice.lean), [`GramTransfer.lean`](../../lib/TopComb/DenseBipartite/Rank/GramTransfer.lean), [`BundleRouting.lean`](../../lib/TopComb/SurfaceRadon/BundleRouting.lean) |
| Kühnel's inequality for PL embeddings (Adiprasito; Adiprasito and Patáková) | `KuehnelBounds.choose_le_middle_of_skeleton` | [`Embeddings.lean`](../../lib/TopComb/KuehnelBounds/Embeddings.lean) |

## Idea of the proof

A homological embedding of `K` in `M` assigns cycles of `M` to cycles of `K`. Their intersection
numbers form a symmetric matrix of rank at most `β_k(M)`. The equivariant class of the diagonal of
`M × M` shows that this matrix represents the van Kampen obstruction of `K`, so its entries are known
for pairs of disjoint cycles and for a few local configurations; the other entries are unknown. For
joins the matrix is an octahedral partial matrix. Multiplying its entries by differences of
independent variables makes it a complete matrix whose rank controls the smallest rank of every
completion, and an induction on the number of join factors gives the bound `n^{k+1}` up to a factor.
For robustly conic complexes the same argument runs over links of faces.

## Not formalized

* The Gram matrix theorem with integer coefficients.
* The construction of PL manifolds with `β_k(M) ≤ 2 f_k(X)` that contain a given complex, which shows
  that the order of growth is optimal.
* The bound for dense graphs in surfaces for surfaces without a triangulation, the existence of fine
  triangulations of closed surfaces, and the lower bound of the Radon theorem on surfaces.

The manuscript lists further results that are proved for finite triangulated homology manifolds in
place of all manifolds.

## Notes on the statements

* Manifolds are Hausdorff spaces with charts in `ℝ^{2k}`; compactness, connectedness and second
  countability are not assumed. Where `β_k(M)` enters, `H_k(M; ℤ/2)` is assumed finite-dimensional;
  otherwise the lower bounds hold trivially.
* Homology is singular homology with coefficients in `ℤ/2`. A homological `ℤ/2`-embedding of `K`
  assigns to each face of `K` a singular chain of `M`. It commutes with the boundary, sends each vertex
  to an odd number of points, sends disjoint faces of total dimension less than `2k` to chains with
  disjoint supports, and sends disjoint `k`-faces to chains with intersection number zero
  ([`HomologicalEmbedding.lean`](../../lib/TopComb/EquivariantDiagonal/HomologicalEmbedding.lean)).
* The partial-matrix theorems hold over every field and for any number of label classes.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. Further audit files are
[`HeawoodManifolds.lean`](../../lib/Audit/HeawoodManifolds.lean),
[`HeawoodRankPartialMatrix.lean`](../../lib/Audit/HeawoodRankPartialMatrix.lean),
[`BorelDiagonalGram.lean`](../../lib/Audit/BorelDiagonalGram.lean) and
[`ExteriorRankDense.lean`](../../lib/Audit/ExteriorRankDense.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
