# Embedding dimensions of simplicial complexes on few vertices

> F. Frick, M. Hu, V. Scheel, S. Simon, *Embedding dimensions of simplicial complexes on few
> vertices*, [arXiv:2109.04855](https://arxiv.org/abs/2109.04855).

A simplicial complex on `d + 3` labels embeds into the unit `d`-sphere exactly when its forbidden
sets include a disjoint pair. Following version 2 of the paper
([arXiv:2109.04855v2](https://arxiv.org/abs/2109.04855v2)), this package formalizes this
characterization, its extremal consequences, and the Fáry-type results for spherical and
Euclidean embeddings: all numbered theorems, lemmas and corollaries, including the four quoted
theorems of van Kampen–Flores, Sarkaria, topological Radon and Erdős–Ko–Rado, and the sharpness
examples after Theorems 1 and 3. Problem 10 and Remark 11 are listed under "Not formalized".
Lemma 8 is formalized in a version confirmed by the author; see "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FewVertices`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, spherical embeddability characterized | `thm1` | [`Characterization.lean`](FewVertices/Characterization.lean) |
| Theorem 1, sharpness examples | `thm1_tight_partition`, `thm1_tight_simplexBoundary` | [`Sharpness.lean`](FewVertices/Sharpness.lean) |
| Theorem 2 (van Kampen–Flores, cited) | `thm2`, `thm2_full` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 3, face-count criterion | `thm3` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Theorem 3, sharpness | `thm3_sharp` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Theorem 4, geodesic and linear embeddings | `thm4_sphere`, `thm4_euclid` | [`Characterization.lean`](FewVertices/Characterization.lean), [`Fary.lean`](FewVertices/Fary.lean) |
| Lemma 5, intersecting forbidden families | `lemma5` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 6 (Sarkaria, cited) | `thm6_chromatic`, `thm6_colorable`, `thm6` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Theorem 7 (topological Radon, cited) | `thm7`, `topological_radon` | [`Obstruction.lean`](FewVertices/Obstruction.lean) |
| Lemma 8, geodesic embedding from a matching | `lemma8` | [`Characterization.lean`](FewVertices/Characterization.lean) |
| Lemma 8, inscribed polytopes | `lemma8_inscribed`, `lemma8_inscribed_all_labels`, `lemma8_rank_zero`, `exists_inscribed_blocks` | [`MatchingPolytope.lean`](FewVertices/MatchingPolytope.lean), [`Inscribed.lean`](FewVertices/Inscribed.lean) |
| Theorem 9 (Erdős–Ko–Rado, cited) | `erdos_ko_rado_of_topological` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Corollary 12, spheres with a missing edge | `cor12` | [`SphereMissingEdge.lean`](FewVertices/SphereMissingEdge.lean) |

**Not formalized:** Problem 10, which asks whether Theorem 4 extends to complexes on `d+4` or
`d+5` labels, is an open problem in the paper. Remark 11 gives a particular seven-vertex
triangulated 3-ball whose faces cannot all occur in a convex 4-polytope; its nonpolytopality
argument is outside this formalization. Corollary 12 proves the later general statement about
spheres with a missing edge. [Paper, §3](https://arxiv.org/pdf/2109.04855v2)

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| simplicial complex on `N+1` labels | `TopComb.Cx` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| complex with forbidden family `F` | `sigmaF` | [`Defs.lean`](FewVertices/Defs.lean) |
| embeddings in spheres and Euclidean spaces | `EmbedsInSphere`, `EmbedsIn` | [`Defs.lean`](FewVertices/Defs.lean) |
| linear embedding | `EmbedsLinearly` | [`Defs.lean`](FewVertices/Defs.lean), [`LinearFaces.lean`](FewVertices/LinearFaces.lean) |
| geodesic embedding | `EmbedsGeodesically` | [`Defs.lean`](FewVertices/Defs.lean) |

**Complexes.** `TopComb.Cx N` records the nonempty faces on `N+1` labels; `sigmaF F` is the
complex with forbidden family `F`. Its realization consists of nonnegative barycentric coordinates
summing to one whose support is a face. A label can therefore occur in the ambient simplex while
its singleton is absent from the complex.

**Linear embeddings.** A linear embedding (`EmbedsLinearly`) sends each face onto the convex hull
of its vertex images ([`LinearFaces.lean`](FewVertices/LinearFaces.lean)).

**Geodesic embeddings.** A geodesic embedding (`EmbedsGeodesically`) has antipode-free face images
containing the minor great-circle arc between each pair of their points.

## Differences from the paper

**Theorem 3.** The statement assumes `k ≥ 1`, as the paper implicitly does (`thm3`). Faces here
are nonempty, so a face of dimension `k−1` has `k ≥ 1` vertices. With `k = 0`, every complex has
`0 < 1 = C(d+2, 0)` faces of size `0`, so the hypothesis would hold for the full simplex, which
does not embed (`thm3_zero_counterexample`). This convention is confirmed by the author.

**Theorem 6.** The paper reads `χ(KG(F)) ≤ k` as: `F` is the union of `k` intersecting families.
`thm6` takes exactly this hypothesis. The forms with Mathlib's chromatic number and colorability,
`thm6_chromatic` and `thm6_colorable`, also assume `∅ ∉ F`. The reason is that Mathlib's graphs
have no loops, while `∅` is disjoint from itself and so lies in no intersecting family.

**Lemma 8.** The paper says that `Σ(F)`, for a family `F` of subsets of `n` labels with matching
number `ν`, is a subcomplex of the boundary of a convex `(n−ν)`-polytope whose `n` vertices lie on
the unit sphere. `lemma8` gives the geodesic embedding into `S^(n−ν−1)`. For `n > ν`,
`lemma8_inscribed` gives an inscribed convex `(n−ν)`-polytope whose boundary contains `Σ(F)`; it
may have vertices that are not labels. Its vertices are exactly the `n` labels when some nonempty
maximum matching has no singleton blocks (`lemma8_inscribed_all_labels`). A singleton block `{v}`
removes the label `v` from the complex. If the maximum matching is empty or consists of
singletons, completing the remaining simplex to a full-dimensional polytope can require one
auxiliary vertex. For `n = ν` the realization is empty, as is the paper's `S^(−1)`
(`lemma8_rank_zero`). This version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 3's criterion and Theorem 9's bound are equivalent | `topological_erdos_ko_rado_iff` | [`Extremal.lean`](FewVertices/Extremal.lean) |
| Spherical van Kampen–Flores theorem | `vanKampen_sphere_collision` | [`Sharpness.lean`](FewVertices/Sharpness.lean) |

`topological_erdos_ko_rado_iff`: given Theorem 1, the face-count criterion of Theorem 3 and the
uniform set-family bound of Theorem 9 imply each other. `vanKampen_sphere_collision`: forbidding
all `d+2`-element subsets leaves exactly the `d`-skeleton. Any two of these forbidden sets on
`2d+3` labels intersect, so Lemma 5 also forces a collision for every map from the skeleton to the
`2d`-sphere.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Tverberg/Tverberg.lean`: the prime-power topological Tverberg theorem
  (`topological_tverberg'`) and the van Kampen–Flores theorem (`van_kampen_flores`);
* `TopComb/Prescribable/Complex.lean`, `TopComb/PLTop/PolyBasic.lean`,
  `TopComb/PLApprox/Map.lean`, `TopComb/Tverberg/JoinPower.lean`: simplex realizations and
  continuous extensions.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of parallel kernel
processes. The library has its own check, `../../lib/scripts/verify.sh`.

## Layout

```
FewVertices.lean                      root module; to use the package, import FewVertices
FewVertices/Defs.lean                 complexes with forbidden faces, the kinds of embedding
FewVertices/LinearFaces.lean          linear realizations take faces to hulls of their vertices
FewVertices/Obstruction.lean          Theorems 2, 6 and 7, Lemma 5
FewVertices/Characterization.lean     Theorems 1 and 4 (sphere), Lemma 8 (geodesic embedding)
FewVertices/BlockProjection.lean, BlockSphere.lean, Matching.lean
                                      disjoint forbidden blocks and maximum matchings
FewVertices/Extremal.lean             Theorems 3 and 9, sharpness, the extremal equivalence
FewVertices/ExtremalCombinatorics.lean
                                      uniform layers of a complex and its non-faces
FewVertices/SphereObstruction.lean    nonembedding of a sphere in Euclidean space of its dimension
FewVertices/Sharpness.lean            examples after Theorem 1, spherical van Kampen–Flores
FewVertices/Fary.lean                 Theorem 4 (Euclidean space)
FewVertices/LeftoverVertex.lean, Schlegel.lean, Stereographic.lean
                                      the constructions for Theorem 4 (Euclidean space)
FewVertices/MatchingPolytope.lean, Inscribed*.lean, SupportingSlice.lean
                                      Lemma 8: inscribed polytopes
FewVertices/SphereMissingEdge.lean, MissingEdgeGeometry.lean
                                      Corollary 12
Audit.lean                            statements and axiom checks
scripts/verify.sh                     verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
