# On homotopy types of Euclidean Rips complexes

> M. Adamaszek, F. Frick, A. Vakili, *On homotopy types of Euclidean Rips complexes*,
> Discrete & Computational Geometry 58(3) (2017), 526–542,
> [arXiv:1602.04131](https://arxiv.org/abs/1602.04131).

Theorems I–IV are formalized: Theorem I with Proposition 2.3 for `k = 1`, Theorem II with its
finite geometric form Theorem 5.4, Lemma 5.3 and the scale conventions of Remark 1.4, Theorem III
with the cited theorem of Dranishnikov and Repovš, which the library proves, and Theorem IV with
Proposition 6.2 and Theorem 6.3. The package also covers Definitions 1.1 and 1.2,
the Euclidean geometry of Sections 2–4 (Lemma 2.2, Propositions 3.1, 3.2, 3.6 and 4.1 and Remarks
3.4, 3.5, 4.2, 4.3 and 4.4), Lemma 5.1 and Theorem 5.2 on Rips complexes with infinite vertex sets,
Lemma 6.1 on simple polygons, Example 6.4, and Conjectures 7.1 and 7.2 as definitions. Other
results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`EuclideanRips`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.2, equation (1.1) | `range_proj`, `shadow_eq_biUnion_card_le` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Remark 1.4 | `remark_1_4_strict`, `remark_1_4_closed` | [`Scale.lean`](EuclideanRips/Scale.lean) |
| Theorem I | `theorem_I`, `isOneConnected_projShadow` | [`TheoremI.lean`](EuclideanRips/TheoremI.lean) |
| Theorem II | `theorem_II` | [`Main.lean`](EuclideanRips/Main.lean) |
| Theorem III | `theorem_III` | [`TheoremIII.lean`](EuclideanRips/TheoremIII.lean) |
| Theorem III, Dranishnikov–Repovš (cited) | `dranishnikov_repovs`, `TopComb.PresentationComplex.exists_geomComplex_of_isFinitelyPresented` | [`TheoremIII.lean`](EuclideanRips/TheoremIII.lean), [`Simplicial/PresentationR4.lean`](../../lib/TopComb/Simplicial/PresentationR4.lean) |
| Theorem IV | `theorem_IV` | [`TheoremIV.lean`](EuclideanRips/TheoremIV.lean) |
| Lemma 2.2 | `lemma_2_2` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Proposition 2.3 (tom Dieck, cited) | `proposition_2_3`, `TopComb.isOneConnected_of_triad_convexCover` | [`Triad.lean`](EuclideanRips/Triad.lean), [`Homotopy/Triad.lean`](../../lib/TopComb/Homotopy/Triad.lean) |
| Proposition 3.1 (Chambers–de Silva–Erickson–Ghrist, cited) | `proposition_3_1` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Proposition 3.2 | `proposition_3_2` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.4 | `proposition_3_2_of_convex`, `convex_dist_lt_dist` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.5 | `remark_3_5` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Proposition 3.6 | `proposition_3_6` | [`Tetrahedra.lean`](EuclideanRips/Tetrahedra.lean) |
| Proposition 4.1 | `proposition_4_1`, `proposition_4_1_zerothHomotopy` | [`Local.lean`](EuclideanRips/Local.lean) |
| Remark 4.2 | `remark_4_2` | [`Local.lean`](EuclideanRips/Local.lean) |
| Remark 4.3 | `remark_4_3` | [`Local.lean`](EuclideanRips/Local.lean) |
| Remark 4.4 | `remark_4_4`, `remark_4_4_exists`, `remark_4_4_dist`, `remark_4_4_link`, `remark_4_4_inter`, `remark_4_4_not_joined` | [`Dimension4.lean`](EuclideanRips/Dimension4.lean) |
| Lemma 5.1 | `lemma_5_1`, `isCrushing_starCrushing` | [`Infinite.lean`](EuclideanRips/Infinite.lean) |
| Lemma 5.1, Hausmann (cited) | `TopComb.Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing` | [`Rips/Hausmann.lean`](../../lib/TopComb/Rips/Hausmann.lean) |
| Theorem 5.2 | `theorem_5_2`, `rips_space_model_of_stars` | [`Infinite.lean`](EuclideanRips/Infinite.lean) |
| Theorem 5.2, Björner (cited) | `TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover` | [`Nerve/NerveLemma.lean`](../../lib/TopComb/Nerve/NerveLemma.lean) |
| Lemma 5.3 | `lemma_5_3`, `lemma_5_3_of_nonempty` | [`StarConvex.lean`](EuclideanRips/StarConvex.lean) |
| Theorem 5.4 | `theorem_5_4` | [`Main.lean`](EuclideanRips/Main.lean) |
| Section 6, links of normal pseudomanifolds | `TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton`, `isNormalPseudomanifold_linkPts` | [`Pseudomanifold/Normal.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Normal.lean), [`Crosspolytope.lean`](EuclideanRips/Crosspolytope.lean) |
| Section 6, Jordan curve theorem for polygons | `TopComb.Planar.IsSimplePolygon.jordan`, `TopComb.Planar.IsSimplePolygon.exists_isBounded_connectedComponentIn` | [`Planar/SimplePolygon.lean`](../../lib/TopComb/Planar/SimplePolygon.lean) |
| Lemma 6.1 | `lemma_6_1` | [`Visibility.lean`](EuclideanRips/Visibility.lean) |
| Proposition 6.2 | `proposition_6_2` | [`TheoremIV.lean`](EuclideanRips/TheoremIV.lean) |
| Proposition 6.2, `\|X_v\| = 4` | `links_two` | [`Links.lean`](EuclideanRips/Links.lean) |
| Theorem 6.3 | `theorem_6_3` | [`TheoremIV.lean`](EuclideanRips/TheoremIV.lean) |
| Theorem 6.3, Deza et al. (cited) | `exists_crossBoundary_of_links` | [`Crosspolytope.lean`](EuclideanRips/Crosspolytope.lean) |
| Example 6.4 | `example_6_4`, `example_6_4_homeomorph` | [`Polygon.lean`](EuclideanRips/Polygon.lean) |

**Not formalized:** Proposition 2.3 for `k ≥ 2` and for cellular triads, the cited theorem of tom
Dieck, of which Theorem I uses only the case `k = 1`; Theorem 1.3, the cited theorem of Chambers,
de Silva, Erickson and Ghrist, which no formalized result uses; Problem 7.3, an open question.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, finite strict Rips complex | `Rips` | [`Basic.lean`](EuclideanRips/Basic.lean) |
| Definition 1.2, shadow `S(X; r)` of a finite set | `shadow` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Definition 1.2, projection `p` | `proj` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Definition 1.2, projection onto the shadow | `projShadow` | [`Defs.lean`](EuclideanRips/Defs.lean) |
| Section 5, Rips complex `R(F; r)` of an arbitrary set | `RipsSet` | [`NerveModel.lean`](EuclideanRips/NerveModel.lean) |
| Lemma 5.1, crushing (Hausmann) | `TopComb.Rips.IsCrushing`, `starCrushing` | [`Rips/Hausmann.lean`](../../lib/TopComb/Rips/Hausmann.lean), [`Infinite.lean`](EuclideanRips/Infinite.lean) |
| Remark 1.4, non-strict Rips complex | `RipsLE` | [`Scale.lean`](EuclideanRips/Scale.lean) |
| Notation 2.1, `X^v` and `X_v` | `starPts`, `linkPts` | [`Shadow.lean`](EuclideanRips/Shadow.lean) |
| Section 2, `0`- and `1`-connected maps | `TopComb.IsZeroConnected`, `TopComb.IsOneConnected` | [`Homotopy/Triad.lean`](../../lib/TopComb/Homotopy/Triad.lean) |
| Definition 3.3, apex | `IsApex` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 3.5, the metric on `ℝ × ℝ²` | `L1Space` | [`Apex.lean`](EuclideanRips/Apex.lean) |
| Remark 4.4, `ξ`, the points `v₀, …, v₅` of `ℂ²` and their set | `remarkXi`, `remarkPt`, `remarkSet` | [`Dimension4.lean`](EuclideanRips/Dimension4.lean) |
| Theorem III, the `2`-complex of a presentation and its realization in `ℝ⁴` | `TopComb.PresentationComplex.complex`, `TopComb.PresentationComplex.geomComplex` | [`Simplicial/PresentationComplex.lean`](../../lib/TopComb/Simplicial/PresentationComplex.lean), [`Simplicial/PresentationR4.lean`](../../lib/TopComb/Simplicial/PresentationR4.lean) |
| Section 5, open star | `openStar`, `coordStar` | [`OpenStars.lean`](EuclideanRips/OpenStars.lean) |
| Section 5, barycenter of a face | `faceBarycenter`, `coordBarycenter` | [`OpenStars.lean`](EuclideanRips/OpenStars.lean) |
| Theorem 5.4, abstract complex of a geometric complex | `TopComb.vertexComplex` | [`PLMfd/Geometric.lean`](../../lib/TopComb/PLMfd/Geometric.lean) |
| Section 6, normal pseudomanifold | `TopComb.Pseudomanifold.IsNormalPseudomanifold` | [`Pseudomanifold/Normal.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Normal.lean) |
| Section 6, simple polygon, its edges | `TopComb.Planar.IsSimplePolygon`, `TopComb.Planar.polygon`, `TopComb.Planar.edge` | [`Planar/SimplePolygon.lean`](../../lib/TopComb/Planar/SimplePolygon.lean) |
| Section 6, boundary `O_d` of the crosspolytope | `TopComb.Nerve.crossBoundary` | [`Nerve/Models.lean`](../../lib/TopComb/Nerve/Models.lean) |
| Example 6.4, regular polygon | `regularPolygon`, `polygonPoint`, `crossVertex` | [`Polygon.lean`](EuclideanRips/Polygon.lean) |
| Conjecture 7.1 | `Conjecture_7_1` | [`Defs.lean`](EuclideanRips/Defs.lean) |
| Conjecture 7.2 | `Conjecture_7_2` | [`Defs.lean`](EuclideanRips/Defs.lean) |

**Rips complexes.** `Rips X r` is a precomplex on the ambient metric space: its faces are
nonempty subsets of the finite set `X` with pairwise distances below `r`. At positive scale,
`mem_Rips_iff` includes equal pairs and agrees with the paper's diameter convention.
`Nerve.Poly` is the geometric realization of a precomplex, including one with unused vertices.
`RipsSet F r` is the Rips complex of an arbitrary subset `F`, possibly infinite: its faces are
the nonempty finite subsets of `F` with pairwise distances below `r`; for finite `X`,
`RipsSet X r = Rips X r` (`RipsSet_coe`). `R(|K|; ε)` is `RipsSet L.space ε`. Realizations carry
the weak topology: a set is closed when it meets every closed simplex in a closed set.

**Crushings.** `Rips.IsCrushing H o` (in the library) says that `H : X × [0, 1] → X` is a homotopy
from the constant map at `o` (time `0`) to the identity (time `1`) along which the distance of any
two points does not decrease in time, as in the proof of Lemma 5.1. Hausmann's crushings to `o`
run in the opposite direction of time and also fix `o`; `IsCrushing` does not require
`H(o, t) = o`, so the library's form of Hausmann's theorem has a weaker hypothesis.
`starCrushing` is the linear homotopy `h(x, t) = t x + (1 − t) o` of a set star-shaped about `o`.

**Shadows.** `shadow X r` is the union of the convex hulls of the faces of `Rips X r`. The
projection `proj X r` sends a point of `Nerve.Poly (Rips X r)` with barycentric coordinates `x_v`
to `∑ x_v • v`; it is continuous (`continuous_proj`), and its image is the shadow (`range_proj`).
`S(X)` is `shadow X 1`, and `X − v` is `X.erase v`.

**Connected maps.** `IsOneConnected f` (in the library) holds when `f` is surjective and injective
on path components (`Joined`) and surjective on fundamental groups (`FundamentalGroup.map`) at
every basepoint; `IsZeroConnected f` is surjectivity on path components. These are the paper's
`k`-connected maps for `k = 1` and `k = 0`. `projShadow X` is `proj X 1` with codomain `S(X)`.

**Finitely presented groups.** `Group.IsFinitelyPresented G` (Mathlib) gives a surjection onto
`G` from the free group on finitely many generators whose kernel is the normal closure of finitely
many elements. `π₁(R(X)) = G` is stated as: the polyhedron of `R(X)` is path-connected and its
fundamental group at every point is isomorphic to `G`. A `2`-dimensional polyhedron in `ℝ⁴` is
the space `L.space` of a geometric simplicial complex `L` in `ℝ⁴` with finitely many faces, each
with at most three vertices. For a list of relators, `TopComb.PresentationComplex.complex` is a
`2`-complex on the grid points `{0, …, N} × {0, 1, 2}` and one apex per `2`-cell, every
`2`-simplex a cone over an edge of a simple cycle of the grid; `geomComplex` places the grid point
`(c, r)` at `(c, r, 0, 0)` and the apexes at `(0, 0, 1, h)` with distinct `h`.

**Normal pseudomanifolds.** `IsNormalPseudomanifold K d` (in the library) is the vendored
`IsClosedWeakPseudomanifold K d` (pure of dimension `d`, every face with `d` vertices in exactly
two faces with `d + 1` vertices), together with the library's `IsConnectedComplex K` (`K` has a
vertex and any two vertices are joined by a path of edges) and `HasConnectedLinks K d` (the link
of every face with at most `d − 1` vertices is connected).

**Simple polygons.** For `p : Fin n → ℝ²`, `polygon p` is the union of the edges
`edge p i = [p i, p (i + 1)]`, indices mod `n`. `IsSimplePolygon p` requires `n ≥ 3`, pairwise
distinct vertices `p i`, and that two distinct edges meet only in common vertices. Consecutive
edges may be collinear; the vertices are the given points `p i`. A point `v` is
outside or on the polygon if it lies on it or its component in the complement is unbounded; by
the Jordan curve theorem (`IsSimplePolygon.jordan`, from the vendored PaperLib theorem for
`O`-arcs) the complement has exactly one bounded and one unbounded component. In `lemma_6_1` the
hypothesis on rays reads: for every vertex `p j ≠ v`, a point `v + t • (p j - v)` with `t ≥ 0` on
the polygon has `t ≤ 1`.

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

**Theorem III.** The paper writes `π₁(R(X)) = G`; `theorem_III` states that the polyhedron of
`R(X)` is path-connected and that its fundamental group at every point is isomorphic to `G`. The
cited theorem of Dranishnikov and Repovš is stated by `dranishnikov_repovs` for the space of a
finite geometric simplicial complex in `ℝ⁴` whose faces have at most three vertices, which is how
"`2`-dimensional polyhedron" is read; the paper then triangulates the polyhedron, which this
form makes unnecessary. The library proves the cited theorem by an explicit construction, not by
the argument of Dranishnikov and Repovš (see the library's
[README](../../lib/README.md)). These readings and the route are confirmed by the author.

**Theorem IV.** "`R(X)` contains `K` as an induced subcomplex" is stated as `K ≤ R(X)` together
with: every face of `R(X)` whose vertices are vertices of `K` is a face of `K`. An isomorphism
with `O_d` is an injection `f` of the vertices of `O_d` with `K = (crossBoundary (d + 1)).map f`.

**Lemma 2.2.** The paper states the lemma for every `X ⊆ ℝⁿ`; `lemma_2_2` is stated for finite
`X`, as are the package's Rips complexes and shadows (Definitions 1.1 and 1.2), and in every real
normed space. Theorem I applies the lemma to finite sets. This convention is confirmed by the
author.

**Proposition 2.3.** The paper cites tom Dieck's theorem for maps of cellular triads and every
`k ≥ 1`. `proposition_2_3` is the case `k = 1`, for a map `f : X → C ∪ D` with `X = A ∪ B`,
`f(A) ⊆ C` and `f(B) ⊆ D`, where `C ∪ D` is a subset of a real normed space covered by finitely
many closed convex sets, each contained in `C` or in `D`; no structure on `X` is assumed. Linearly
triangulated targets, such as the shadows in Theorem I, are of this form. The proof is the
library's `TopComb.isOneConnected_of_triad_convexCover`. This version is confirmed by the author.

**Propositions 3.1, 3.2 and 3.6.** The paper states Proposition 3.1 in `ℝ²` and Propositions 3.2
and 3.6 in `ℝ³`. `proposition_3_1` and `proposition_3_2` hold in every real inner product space,
and `proposition_3_6` in every finite-dimensional real normed space of dimension at most `3`.

**Proposition 4.1.** The paper states that the inclusion `S(X_v) ↪ S(X^v) ∩ S(X − v)` is
`0`-connected, for a finite `X ⊆ ℝ³` and `v ∈ X`. `proposition_4_1_zerothHomotopy` states that
the induced map on path components (`ZerothHomotopy`) is surjective; `proposition_4_1` is the
pointwise form used in the proof: every point of `S(X^v) ∩ S(X − v)` is joined by a path in this
set to a point of `S(X_v)` (the inclusion is `shadow_linkPts_subset`). Both hold in every
finite-dimensional real inner product space of dimension at most `3` and for every point `v`.

**Remark 4.4.** The paper takes `c` slightly less than `1/√3` and `ε` sufficiently small. The
Lean statements assume `1/2 < c`, `ε > 0` and `c² + ε² < 1/3`, a range that contains these
choices. `ℂ²` is `EuclideanSpace ℂ (Fin 2)`, a real inner product space of dimension `4`. That
`S(X^{v₀}) ∩ S(X − v₀)` has two connected components is stated as: the set is the union of
`S(X_{v₀})`, which is path-connected, and the point `0 ∉ S(X_{v₀})` (`remark_4_4_inter`); and the
failure of Proposition 4.1 as non-surjectivity on path components (`remark_4_4`). This reading
is confirmed by the author.

**Lemma 5.1.** The paper states the lemma for a bounded star-shaped set in `ℝⁿ`. `lemma_5_1`
holds in every real normed space and does not assume `F` bounded. As `lemma_5_3_of_nonempty`, it
assumes `F` nonempty, since Mathlib's `StarConvex` admits the empty set. This convention is
confirmed by the author.

**Theorem 5.2.** As in Theorem 5.4, `theorem_5_2` takes a geometric simplicial complex `L` with
finitely many faces, here in any real normed space, and represents its abstract realization by
`Nerve.Poly (vertexComplex L)`.

**Lemma 5.3.** Mathlib's `StarConvex` admits the empty set; `lemma_5_3_of_nonempty` assumes `F`
nonempty, as star-shaped sets in the paper are. `lemma_5_3` assumes instead that `X` is
nonempty. This convention is confirmed by the author.

**Theorem 5.4.** The paper starts with a finite complex linearly embedded in Euclidean space.
`theorem_5_4` takes a geometric simplicial complex `L` with finitely many faces and represents
its abstract realization by `Nerve.Poly (vertexComplex L)`. This convention is confirmed
by the author.

**Proposition 6.2.** The paper assumes, for a finite `X ⊆ ℝ²`, that `R(X)` is homeomorphic to a
surface without boundary, and concludes that `|X| = 6` and `R(X)` is the boundary of the
octahedron. `proposition_6_2` has the same conclusion and assumes that `R(X)` is a 2-dimensional
normal pseudomanifold. This reading is confirmed by the author.

**Theorem 6.3.** The proof cites Deza et al. for the statement "the only complex in which all
vertex links are isomorphic to `O_{d−1}` is `O_d`". `exists_crossBoundary_of_links` states it for
connected Rips complexes in a metric space (which are flag complexes); connectedness is implicit
in the paper's formulation, where the complex is a normal pseudomanifold and hence connected. This
version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem I as a 1-connected map, dimension at most 3 | `isOneConnected_projShadow` | [`TheoremI.lean`](EuclideanRips/TheoremI.lean) |
| Proposition 3.6 for finite sets of any size | `convexHull_inter_cases` | [`Tetrahedra.lean`](EuclideanRips/Tetrahedra.lean) |
| Uniform scale and density thresholds | `theorem_5_4_forall` | [`Main.lean`](EuclideanRips/Main.lean) |
| Planar angular lemma for closed polygons around a point | `cycle_le_four` | [`Angles.lean`](EuclideanRips/Angles.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Simplicial.PresentationR4`, especially
  `PresentationComplex.exists_geomComplex_of_isFinitelyPresented`, built on
  `TopComb.Simplicial.PresentationComplex` (`PresentationComplex.edgePathGroupEquiv`),
  `TopComb.Simplicial.ConeGluing`, `TopComb.Simplicial.GridCycles` and
  `TopComb.Simplicial.EdgePathTree`, with Mathlib's finitely presented groups, PaperLib's
  edge-path groups and their realizations, and TauCeti's fundamental groups of homotopy
  equivalences;
* `TopComb.Homotopy.Triad`, especially `IsOneConnected` and `isOneConnected_of_triad_convexCover`;
* `TopComb.Planar.SimplePolygon`, especially `IsSimplePolygon`, `IsSimplePolygon.isOArc` and
  `IsSimplePolygon.exists_isBounded_connectedComponentIn`;
* `TopComb.Combinatorics.Pseudomanifold.Normal`, especially `IsNormalPseudomanifold` and
  `IsNormalPseudomanifold.link_singleton`, built on `IsConnectedComplex` and `HasConnectedLinks`;
* `TopComb.Nerve.Gluing`, especially `Nerve.contractibleSpace_of_deletion_dominated`;
* `TopComb.Nerve.NerveLemma`, especially `Nerve.nonempty_homotopyEquiv_nerve_of_finite_cover`;
* `TopComb.Rips.Hausmann`, especially `Rips.contractibleSpace_vietorisRipsComplex_of_isCrushing`,
  and `TopComb.Connectivity.CompactSubsets`, especially
  `contractibleSpace_of_isCompact_subset_nullhomotopic`, with TauCeti's Whitehead theorem, CW
  structure on weak realizations and compact subsets of weak realizations;
* `TopComb.Nerve.Models` and `TopComb.Nerve.Polyhedron`, especially `Nerve.crossBoundary` and
  `Nerve.relabelHomeomorph`;
* `TopComb.PLMfd.Geometric`, especially `vertexComplex`, `baryMap`, `injOn_baryMap` and
  `image_baryMap`;
* TauCeti's realizations and `PreAbstractSimplicialComplex.PLHomeomorphic`;
* `TopComb.Convex.Kirchberger`, especially `exists_isTverbergTuple_card_le`;
* Mathlib's finite nets, Lebesgue number lemma, real inner product identities, Carathéodory's
  theorem and affine bases;
* Mathlib's fundamental groups, path homotopies, complex arguments and cycle graphs
  (`SimpleGraph.IsCycles`);
* the vendored PaperLib closed weak pseudomanifolds and the PaperLib Jordan curve theorem for
  `O`-arcs in the plane, through the library;
* the vendored PaperLib definition of a nerve and its face criterion, through the library's
  nerve lemma, and its Vietoris–Rips complexes (`vietorisRipsComplex`); see
  [`NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audits
[`Audit/Hausmann.lean`](../../lib/Audit/Hausmann.lean) and
[`Audit/PresentationR4.lean`](../../lib/Audit/PresentationR4.lean) and replays
`TopComb.Nerve.FiberLemma`, `TopComb.Nerve.NerveLemma`, `TopComb.Connectivity.CompactSubsets`,
`TopComb.Rips.Hausmann` and the library modules of Theorem III, `TopComb.Simplicial.EdgePathTree`,
`TopComb.Simplicial.GridCycles`, `TopComb.Simplicial.ConeGluing`,
`TopComb.Simplicial.PresentationComplex` and `TopComb.Simplicial.PresentationR4`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
EuclideanRips/Basic.lean          finite strict Rips complexes and deletion
EuclideanRips/Scale.lean          strict and non-strict scales; homotheties
EuclideanRips/StarConvex.lean     dense samples of bounded star-shaped sets
EuclideanRips/OpenStars.lean      coordinate stars and their geometry
EuclideanRips/Sampling.lean       finite samples and Lebesgue numbers
EuclideanRips/NerveModel.lean     Rips complexes of arbitrary sets; the nerve of vertex stars
EuclideanRips/Main.lean           Theorem 5.4 and Theorem II
EuclideanRips/TheoremIII.lean     Theorem III and the theorem of Dranishnikov and Repovš
EuclideanRips/Infinite.lean       infinite vertex sets: Lemma 5.1 and Theorem 5.2
EuclideanRips/Shadow.lean         shadows, the projection and Lemma 2.2
EuclideanRips/Apex.lean           apexes: Propositions 3.1 and 3.2, Remarks 3.4 and 3.5
EuclideanRips/Tetrahedra.lean     intersecting tetrahedra: Proposition 3.6
EuclideanRips/Local.lean          local shadows: Proposition 4.1, Remarks 4.2 and 4.3
EuclideanRips/Dimension4.lean     the configuration in ℂ² of Remark 4.4
EuclideanRips/Polygon.lean        regular polygons: Example 6.4
EuclideanRips/Defs.lean           the projection onto the shadow, Conjectures 7.1, 7.2
EuclideanRips/Triad.lean          Proposition 2.3 for k = 1, from the library
EuclideanRips/TheoremI.lean       Theorem I
EuclideanRips/Crosspolytope.lean  crosspolytope characterization, links of pseudomanifolds
EuclideanRips/AnglesSector.lean   rays meeting segments, in polar form
EuclideanRips/AnglesCount.lean    lifted angle sequences
EuclideanRips/Angles.lean         polygons around a point: at most four vertices
EuclideanRips/LinkCycle.lean      the link of a vertex as a cycle
EuclideanRips/Crossing.lean       rays meeting the sides of a triangle
EuclideanRips/LinkParity.lean     parity of the link edges met by a ray
EuclideanRips/Links.lean          the links are squares
EuclideanRips/Visibility.lean     visibility in simple polygons: Lemma 6.1
EuclideanRips/TheoremIV.lean      Proposition 6.2, Theorem 6.3, Theorem IV
Audit.lean                        statements and axiom checks
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine
(build, axiom audit, kernel replay); the correspondence of the Lean statements with the paper
is described above.
