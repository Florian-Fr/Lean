# On homotopy types of Euclidean Rips complexes

> M. Adamaszek, F. Frick, A. Vakili, *On homotopy types of Euclidean Rips complexes*,
> Discrete & Computational Geometry 58(3) (2017), 526–542,
> [arXiv:1602.04131](https://arxiv.org/abs/1602.04131).

Theorem II and its finite geometric form, Theorem 5.4, are formalized together with Lemma 5.3
and the scale conventions of Remark 1.4, and so are the shadows of Definition 1.2, the Euclidean
geometry of Sections 2–4 (Lemma 2.2, Propositions 3.1, 3.2, 3.6 and 4.1 and Remarks 3.4, 3.5,
4.2 and 4.3) and Example 6.4. The package includes Definition 1.1 and the uniform scale and
density thresholds supplied by the proof of Theorem 5.4. Other results are listed under "Not
formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`EuclideanRips`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.2, equation (1.1) | `range_proj`, `shadow_eq_biUnion_card_le` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Remark 1.4 | `remark_1_4_strict`, `remark_1_4_closed` | [`Scale.lean`](EuclideanRips/Scale.lean) |
| Theorem II | `theorem_II` | [`Main.lean`](EuclideanRips/Main.lean) |
| Lemma 2.2 | `lemma_2_2` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Proposition 3.1 (Chambers–de Silva–Erickson–Ghrist, cited) | `proposition_3_1` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Proposition 3.2 | `proposition_3_2` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.4 | `proposition_3_2_of_convex`, `convex_dist_lt_dist` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.5 | `remark_3_5` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Proposition 3.6 | `proposition_3_6` | [`Tetrahedra.lean`](EuclideanRips/Tetrahedra.lean) |
| Proposition 4.1 | `proposition_4_1`, `proposition_4_1_zerothHomotopy` | [`Local.lean`](EuclideanRips/Local.lean) |
| Remark 4.2 | `remark_4_2` | [`Local.lean`](EuclideanRips/Local.lean) |
| Remark 4.3 | `remark_4_3` | [`Local.lean`](EuclideanRips/Local.lean) |
| Lemma 5.3 | `lemma_5_3`, `lemma_5_3_of_nonempty` | [`StarConvex.lean`](EuclideanRips/StarConvex.lean) |
| Theorem 5.4 | `theorem_5_4` | [`Main.lean`](EuclideanRips/Main.lean) |
| Example 6.4 | `example_6_4`, `example_6_4_homeomorph` | [`Polygon.lean`](EuclideanRips/Polygon.lean) |

**Not formalized:** Proposition 2.3 (tom Dieck, cited) and Theorem I, which require
fundamental-group arguments for cellular triads; Remark 4.4, a configuration in `ℂ² = ℝ⁴` on which
no other result depends; Theorem 1.3, the cited theorem of Chambers, de Silva, Erickson and Ghrist,
which no formalized result uses; Theorem III, which requires the cited Dranishnikov–Repovš
realization theorem for finitely presented groups; Lemma 5.1 and Theorem 5.2, which concern Rips
complexes with infinite vertex sets; Lemma 6.1, Proposition 6.2 and Theorem 6.3 (Theorem IV), which
require planar topology and the classification of normal pseudomanifolds; Conjectures 7.1 and 7.2
and Problem 7.3, which are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, finite strict Rips complex | `Rips` | [`Basic.lean`](EuclideanRips/Basic.lean) |
| Definition 1.2, shadow `S(X; r)` of a finite set | `shadow` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Definition 1.2, projection `p` | `proj` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Remark 1.4, non-strict Rips complex | `RipsLE` | [`Scale.lean`](EuclideanRips/Scale.lean) |
| Notation 2.1, `X^v` and `X_v` | `starPts`, `linkPts` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Definition 3.3, apex | `IsApex` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.5, the metric on `ℝ × ℝ²` | `L1Space` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Section 5, open star | `openStar`, `coordStar` | [`OpenStars.lean`](EuclideanRips/OpenStars.lean) |
| Section 5, barycenter of a face | `faceBarycenter`, `coordBarycenter` | [`OpenStars.lean`](EuclideanRips/OpenStars.lean) |
| Theorem 5.4, abstract complex of a geometric complex | `TopComb.vertexComplex` | [`PLMfd/Geometric.lean`](../../lib/TopComb/PLMfd/Geometric.lean) |
| Section 6, boundary `O_d` of the crosspolytope | `TopComb.Nerve.crossBoundary` | [`Nerve/Models.lean`](../../lib/TopComb/Nerve/Models.lean) |
| Example 6.4, regular polygon | `regularPolygon`, `polygonPoint`, `crossVertex` | [`Polygon.lean`](EuclideanRips/Polygon.lean) |

**Rips complexes.** `Rips X r` is a precomplex on the ambient metric space: its faces are
nonempty subsets of the finite set `X` with pairwise distances below `r`. At positive scale,
`mem_Rips_iff` includes equal pairs and agrees with the paper's diameter convention.
`Nerve.Poly` is the geometric realization of a precomplex, including one with unused vertices.

**Shadows.** `shadow X r` is the union of the convex hulls of the faces of `Rips X r`. The
projection `proj X r` sends a point of `Nerve.Poly (Rips X r)` with barycentric coordinates `x_v`
to `∑ x_v • v`; it is continuous (`continuous_proj`), and its image is the shadow (`range_proj`).
`S(X)` is `shadow X 1`, and `X − v` is `X.erase v`.

**Open stars.** `openStar L σ` consists of the points of `L.space` whose barycentric coordinates
at all vertices of `σ` are positive. The barycentric map identifies the coordinate realization
of `vertexComplex L` with `L.space` through `baryHomeomorph`.

**Crosspolytopes.** `Nerve.crossBoundary (d + 1)` is `O_d`, on the vertex set
`Fin (d + 1) × Bool`: a nonempty set of vertices is a face when it contains no pair `(i, false)`,
`(i, true)`. `regularPolygon m ρ` is the vertex set of the regular `m`-gon inscribed in the
circle of radius `ρ` about the origin of `ℝ²`, and `crossVertex d (i, b)` is its `i`-th vertex
for `m = 2(d + 1)`, `ρ = 1/2` and `b = false`, and the opposite vertex for `b = true`. The
isomorphism `O_d ≅ R(X_{2(d+1)})` of Example 6.4 is stated as an injection `f` of the vertices of
`O_d` onto the polygon that carries the faces of `O_d` onto those of the Rips complex
(`example_6_4`); `example_6_4_homeomorph` is the resulting homeomorphism of polyhedra.

## Differences from the paper

**Theorem II.** The paper assumes that a finite complex is PL-embeddable in `ℝⁿ`.
`theorem_II` expresses this by a finite geometric complex `L` in the same Euclidean space
and `PLHomeomorphic` between the underlying precomplex of `K` and `vertexComplex L`.
This convention is confirmed by the author.

**Lemma 2.2.** The paper states the lemma for every `X ⊆ ℝⁿ`; `lemma_2_2` is stated for finite
`X`, as are the package's Rips complexes and shadows (Definitions 1.1 and 1.2), and in every real
normed space. Theorem I applies the lemma to finite sets. This convention is confirmed by the
author.

**Propositions 3.1, 3.2 and 3.6.** The paper states Proposition 3.1 in `ℝ²` and Propositions 3.2
and 3.6 in `ℝ³`. `proposition_3_1` and `proposition_3_2` hold in every real inner product space,
and `proposition_3_6` in every finite-dimensional real normed space of dimension at most `3`.

**Proposition 4.1.** The paper states that the inclusion `S(X_v) ↪ S(X^v) ∩ S(X − v)` is
`0`-connected, for a finite `X ⊆ ℝ³` and `v ∈ X`. `proposition_4_1_zerothHomotopy` states that
the induced map on path components (`ZerothHomotopy`) is surjective; `proposition_4_1` is the
pointwise form used in the proof: every point of `S(X^v) ∩ S(X − v)` is joined by a path in this
set to a point of `S(X_v)` (the inclusion is `shadow_linkPts_subset`). Both hold in every
finite-dimensional real inner product space of dimension at most `3` and for every point `v`.
`remark_4_2` states the planar case and is derived from `proposition_4_1`; the shorter planar
argument through Proposition 3.1 is not formalized separately.

**Lemma 5.3.** Mathlib's `StarConvex` admits the empty set; `lemma_5_3_of_nonempty` assumes `F`
nonempty, as star-shaped sets in the paper are. `lemma_5_3` assumes instead that `X` is
nonempty.

**Theorem 5.4.** The paper starts with a finite complex linearly embedded in Euclidean space.
`theorem_5_4` takes a geometric simplicial complex `L` with finitely many faces and represents
its abstract realization by `Nerve.Poly (vertexComplex L)`. This convention is confirmed
by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Proposition 3.6 for finite sets of any size | `convexHull_inter_cases` | [`Tetrahedra.lean`](EuclideanRips/Tetrahedra.lean) |
| Uniform scale and density thresholds | `theorem_5_4_forall` | [`Main.lean`](EuclideanRips/Main.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Nerve.Gluing`, especially `Nerve.contractibleSpace_of_deletion_dominated`;
* `TopComb.Nerve.NerveLemma`, especially `Nerve.nonempty_homotopyEquiv_nerve`;
* `TopComb.Nerve.Models` and `TopComb.Nerve.Polyhedron`, especially `Nerve.crossBoundary` and
  `Nerve.relabelHomeomorph`;
* `TopComb.PLMfd.Geometric`, especially `vertexComplex`, `baryMap`, `injOn_baryMap` and
  `image_baryMap`;
* TauCeti's realizations and `PreAbstractSimplicialComplex.PLHomeomorphic`;
* `TopComb.Convex.Kirchberger`, especially `exists_isTverbergTuple_card_le`;
* Mathlib's finite nets, Lebesgue number lemma, real inner product identities, Carathéodory's
  theorem and affine bases;
* the vendored PaperLib definition of a nerve and its face criterion, through the library's
  nerve lemma; see [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
EuclideanRips/Basic.lean        finite strict Rips complexes and deletion
EuclideanRips/Scale.lean        strict and non-strict scales; homotheties
EuclideanRips/StarConvex.lean   dense samples of bounded star-shaped sets
EuclideanRips/OpenStars.lean    coordinate stars and their geometry
EuclideanRips/Sampling.lean     finite samples and Lebesgue numbers
EuclideanRips/NerveModel.lean   the nerve of sampled vertex stars
EuclideanRips/Main.lean         Theorem 5.4 and Theorem II
EuclideanRips/Shadow.lean       shadows, the projection and Lemma 2.2
EuclideanRips/Apex.lean         apexes: Propositions 3.1 and 3.2, Remarks 3.4 and 3.5
EuclideanRips/Tetrahedra.lean   intersecting tetrahedra: Proposition 3.6
EuclideanRips/Local.lean        local shadows: Proposition 4.1, Remarks 4.2 and 4.3
EuclideanRips/Polygon.lean      regular polygons: Example 6.4
Audit.lean                      statements and axiom checks
scripts/verify.sh               verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine
(build, axiom audit, kernel replay); the correspondence of the Lean statements with the paper
is described above.
