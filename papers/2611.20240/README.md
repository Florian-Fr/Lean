# A Proof of Stein's Equidissection Conjecture

> D. Krachun, *A Proof of Stein's Equidissection Conjecture*,
> [arXiv:2611.20240](https://arxiv.org/abs/2611.20240).

Theorems 2 and 3 and Propositions 7 and 8 of the paper are formalized, with Remark 4, the version of
Theorem 3 for discrete valuations in Remark 11 and the special cases of Theorem 2 that the
introduction mentions. The formal proofs of Theorems 2 and 3 follow a different route from the
printed ones, see "Differences from the paper". The rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SteinEquidissection`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2, Stein's conjecture (Conjecture 1) | `theorem_2` | [`MainTheorem.lean`](SteinEquidissection/MainTheorem.lean) |
| Section 1, balanced polygons and pairs of opposite segments | `TopComb.Planar.isBalanced_iff_exists_pairing` | [`Planar/BalancedPolygons.lean`](../../lib/TopComb/Planar/BalancedPolygons.lean) |
| Section 1, centrally symmetric polygons | `theorem_2_centrallySymmetric` | [`MainTheorem.lean`](SteinEquidissection/MainTheorem.lean) |
| Section 1, polyominoes | `theorem_2_polyomino` | [`MainTheorem.lean`](SteinEquidissection/MainTheorem.lean) |
| Section 1, the square | `theorem_2_square` | [`MainTheorem.lean`](SteinEquidissection/MainTheorem.lean) |
| Theorem 3 | `theorem_3` | [`Flows.lean`](SteinEquidissection/Flows.lean) |
| Remark 4, rational flows | `remark_4`, `remark_4_iff` | [`RationalFlows.lean`](SteinEquidissection/RationalFlows.lean) |
| Section 2, the lattices `L_v` for `A_v ≠ 0` | `isRankTwoLattice_vertexSpan` | [`LatticeFlows.lean`](SteinEquidissection/LatticeFlows.lean) |
| Proposition 7 | `proposition_7` | [`LatticeFlows.lean`](SteinEquidissection/LatticeFlows.lean) |
| Proposition 8 | `proposition_8` | [`ResidueFlows.lean`](SteinEquidissection/ResidueFlows.lean) |
| Remark 11, Theorem 3 for discrete valuations | `theorem_3_valuation` | [`Flows.lean`](SteinEquidissection/Flows.lean) |
| Remark 11, existence of the valuation | `TopComb.exists_discreteValuationRing` | [`Algebra/ResidueCharacteristic.lean`](../../lib/TopComb/Algebra/ResidueCharacteristic.lean) |

**Not formalized:** the printed proofs of Theorems 2 and 3, that is, the induction that derives
Theorem 3 from Propositions 7 and 8, and the derivation of Theorem 2 from Theorem 3 with the
trivalent graph of a dissection (Section 3); Proposition 10, the reduction to real algebraic
coordinates by the transfer principle, which the formal proof replaces by the valuations of Remark
11; the Hadwiger–Glur theorem in the footnote of Section 1, which is cited; Remark 5 on the
Bruhat–Tits tree, with Example 6 and the figure; Remark 9, which sketches another proof of
Proposition 8; and the remark in Remark 11 that not every extension of the 2-adic valuation is
discrete.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| polygon | `TopComb.Planar.polygon`, `TopComb.Planar.IsSimplePolygon` | [`Planar/SimplePolygon.lean`](../../lib/TopComb/Planar/SimplePolygon.lean) |
| balanced polygon | `TopComb.Planar.IsBalanced` | [`Planar/BalancedPolygons.lean`](../../lib/TopComb/Planar/BalancedPolygons.lean) |
| dissection into triangles | `TopComb.Planar.IsTriangleDissection` | [`Planar/TriangleDissections.lean`](../../lib/TopComb/Planar/TriangleDissections.lean) |
| equidissection | `TopComb.Planar.IsEquidissection` | [`Planar/EqualAreaDissections.lean`](../../lib/TopComb/Planar/EqualAreaDissections.lean) |
| cells of a polyomino | `TopComb.Planar.unitSquare` | [`Planar/PolyominoDissections.lean`](../../lib/TopComb/Planar/PolyominoDissections.lean) |
| multigraph, degree | `TopComb.Multigraph`, `TopComb.Multigraph.degree` | [`GraphConfiguration/Realization.lean`](../../lib/TopComb/GraphConfiguration/Realization.lean) |
| flow | `IsFlow` | [`Flows.lean`](SteinEquidissection/Flows.lean) |
| area form `ω` | `TopComb.lineAdditivePlaneDet` | [`Algebra/LineAdditiveFunctions.lean`](../../lib/TopComb/Algebra/LineAdditiveFunctions.lean) |
| numbers `A_v` | `IsVertexDet` | [`Flows.lean`](SteinEquidissection/Flows.lean) |
| valuation `ν_𝔭` | `order` | [`Flows.lean`](SteinEquidissection/Flows.lean) |
| lattice, `det L` | `IsRankTwoLattice`, `latticeDet` | [`Lattices.lean`](SteinEquidissection/Lattices.lean) |
| `L_v` | `vertexSpan` | [`Lattices.lean`](SteinEquidissection/Lattices.lean) |
| edges and vertices of `Γ_L` | `IsMarked`, `IsMarkedVertex` | [`Lattices.lean`](SteinEquidissection/Lattices.lean) |

**Polygons.** A polygon is given by its vertices `p : Fin n → EuclideanSpace ℝ (Fin 2)` in cyclic
order. `IsSimplePolygon p` states that there are at least three vertices, that they are different,
and that two different sides meet only in common vertices. The region of the polygon is
`filledHull (polygon p)`, the union of the sides with the bounded components of the complement; by
the Jordan curve theorem (`TopComb.Planar.IsSimplePolygon.jordan`) there is exactly one such
component.

**Balanced polygons.** `IsBalanced p` states that for every vector `u ≠ 0` the sum of the vectors `p
(i + 1) - p i` that are parallel to `u` is zero. Consecutive sides may be collinear: a point in a
side may be a vertex, and then the side consists of two sides. The condition does not depend on such
subdivisions (`TopComb.Planar.isBalanced_snoc_iff`), on the first vertex
(`TopComb.Planar.isBalanced_add_iff`) or on the orientation (`TopComb.Planar.isBalanced_neg_iff`). A
polygon is balanced if and only if its sides can be divided into segments that are paired into
opposite vectors (`TopComb.Planar.isBalanced_iff_exists_pairing`). In that statement the side `i` is
divided into `n` segments, some of which may have length zero, and the segment `j` of the side `i`
is paired with the segment `i` of the side `j`. Several segments of two sides that are paired with
each other are joined to one, and for `i = j` the length is zero.

**Equidissections.** An equidissection `T` of a set `P` is a family of triangles, given by their
vertices, that are not degenerate, have the union `P` and disjoint interiors, and have the same
area. The triangles need not meet along whole sides. The area is the Lebesgue measure; it is half of
the absolute value of the determinant of two sides (`TopComb.Planar.volume_convexHull_triangle`).

**Flows.** An oriented edge of the graph `Γ` is a pair `(e, b)` of an edge and a boolean value, with
the source `Γ.ends e b` and the opposite oriented edge `(e, !b)`. `IsVertexDet Γ f A` states that
every `A v` is `ω(f(x), f(y))` for two different oriented edges `x`, `y` with the source `v`, in any
order, so the signs are arbitrary as in the paper.

**Valuations.** `order 𝔭 x` is the exponent of `𝔭` in the fractional ideal `(x)`, and `∞` for
`x = 0`. It is the additive form of Mathlib's `HeightOneSpectrum.valuation`, which is written
multiplicatively and has the opposite order (`order_le_order_iff`). `theorem_3_valuation` uses the
multiplicative form, where the vertices of minimal weight are the vertices with the largest value.

**Lattices.** A lattice of rank two in `K²` is the `O`-submodule generated by two vectors that are
linearly independent over `K`. `latticeDet L` is generated by the determinants of all pairs of
vectors of `L`, and by the determinant of any basis (`latticeDet_span_pair`).

## Differences from the paper

**Theorem 2.** The paper does not define polygons. The statement is for simple closed polygons,
whose boundary is one curve without self-intersections. Regions with holes are covered if they can
be dissected into balanced simple polygons ("Beyond the paper"), for example polyominoes. The
conclusion is that the number of triangles is even. The formal proof follows a different route from
the printed one. The paper constructs a trivalent graph with a flow from the dissection, cuts the
sides of the triangles into matching pieces, passes to real algebraic coordinates by Proposition 10,
and applies Theorem 3. The formal proof does not construct the graph. It uses that the numbers of
signed crossings of a ray with the sides of the triangles add up to those with the sides of the
polygon, and derives that, for triangles with the same orientation, the sum of all sides with a
given direction is the sum of the sides of the polygon with this direction, which is zero. The
coordinates remain arbitrary real numbers: by Remark 11 there is a discrete valuation ring in `ℝ`
with a residue field of characteristic `2` such that all coordinates are fractions of its elements.
Then the relation `TopComb.sum_residue_eq_zero` between the areas of triangles whose sides have the
sum zero in every direction shows that the number of triangles is even.

**Theorem 3.** The statement is the printed one, for all graphs with three oriented edges at every
vertex; a loop is counted twice. Loops are allowed; the paper considers graphs without loops. The
printed proof is an induction on the weight with Propositions 7 and 8. The formal proof constructs,
by an induction on the weight, a function on the plane `O²` with values in `ℚ/ℤ` that is additive on
every line and whose deviation from additivity is given by the residue of the determinant
(`TopComb.exists_lineAdditive`). It uses the same lattices and the same quadratic form as the
printed proof. The sum of this function over the oriented edges is zero, and this gives the theorem.
Propositions 7 and 8 are proved separately and are not used.

**Remark 4.** `remark_4` is the theorem on the parity of the number of vertices, and `remark_4_iff`
is the equivalence, for any finite family of rational numbers with the same valuation. The valuation
is `order 𝔭` for a prime ideal `𝔭` of the ring of integers of `ℚ` that contains `2`.

**Proposition 7.** The statement is for every discrete valuation ring `O` with a residue field of
characteristic `2`, as in Remark 11. By `isDiscreteValuationRing_localization` the localization of
the ring of integers of a number field at a prime ideal over `2` is an example. The condition on the
residue field is stated as: `2` is not a unit of `O`. In (i) the degree of a vertex of `Γ_L` is the
number of oriented edges of `Γ_L` with this source. The graph may have loops.

**Proposition 8.** The print has an arbitrary graph, and by the convention of Section 2 graphs are
finite; the statement has this hypothesis. The graph may have loops. The formal proof replaces the
exact homology sequence by a direct computation with the vertex sums over the components.

**Remark 11.** `theorem_3_valuation` holds for every field with a valuation of this kind. The
existence is stated for a finite subset `S` of a field of characteristic zero and for every prime
number `p`: there is a discrete valuation ring in the field, with a residue field of characteristic
`p`, such that the elements of `S` are fractions of its elements. If `S` generates the field, this
is a discrete valuation of the field.

**Section 1, special cases.** In `theorem_2_centrallySymmetric` the reflection in the center maps
the vertex `p i` to the vertex `p (i + k)`, for a fixed `k`. For a centrally symmetric polygon
without vertices inside its sides this is always the case; vertices inside sides do not matter for
`theorem_2`, by `TopComb.Planar.isBalanced_snoc_iff`. In `theorem_2_polyomino` the union of the unit
squares may be disconnected and may have holes, so this statement is not a case of `theorem_2`; it
follows from a version for regions that are dissected into balanced polygons
(`TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection`).

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| polygons with sides parallel to the axes | `theorem_2_axisParallel` | [`MainTheorem.lean`](SteinEquidissection/MainTheorem.lean) |
| regions that are dissected into balanced polygons | `TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection` | [`Planar/EqualAreaDissections.lean`](../../lib/TopComb/Planar/EqualAreaDissections.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* [`Planar/EqualAreaDissections.lean`](../../lib/TopComb/Planar/EqualAreaDissections.lean) and
  [`Planar/PolyominoDissections.lean`](../../lib/TopComb/Planar/PolyominoDissections.lean) for the
  theorem on equidissections, with the crossing indices in
  [`Planar/CrossingIndex.lean`](../../lib/TopComb/Planar/CrossingIndex.lean) and the sums of
  parallel sides in
  [`Planar/TriangleDissections.lean`](../../lib/TopComb/Planar/TriangleDissections.lean);
* [`Algebra/LineAdditiveFunctions.lean`](../../lib/TopComb/Algebra/LineAdditiveFunctions.lean) for
  the relation between determinants (`TopComb.sum_residue_eq_zero`);
* [`Algebra/ResidueCharacteristic.lean`](../../lib/TopComb/Algebra/ResidueCharacteristic.lean) for
  the discrete valuation rings (`TopComb.exists_discreteValuationRing`);
* [`GraphConfiguration/Realization.lean`](../../lib/TopComb/GraphConfiguration/Realization.lean) for
  multigraphs (`TopComb.Multigraph`);
* TauCeti for the region of a polygon (`TauCeti.filledHull`).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. The definitions of polygons, balanced
polygons, dissections and multigraphs are checked in
[`lib/Audit/EqualAreaDissections.lean`](../../lib/Audit/EqualAreaDissections.lean).

## Layout

```
SteinEquidissection/MainTheorem.lean     Theorem 2 and its special cases
SteinEquidissection/Flows.lean           flows on trivalent graphs and Theorem 3
SteinEquidissection/RationalFlows.lean   Remark 4
SteinEquidissection/Lattices.lean        lattices of rank two and adapted bases
SteinEquidissection/LatticeFlows.lean    the lattices of the vertices and Proposition 7
SteinEquidissection/ResidueFlows.lean    Proposition 8
Audit.lean                               statements and axiom checks, an example for Theorem 2
scripts/verify.sh                        verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the paper is described above.
