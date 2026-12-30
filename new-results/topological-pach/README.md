# Topological Pach families in nonspherical manifolds

**Resolves the conjecture of Bukh and Hubard on topological Pach families.**

This package contains new results. They have not been published in a journal or on the arXiv.

Color `d + 1` sets of `n` vertices with `d + 1` different colors, and let `X` be their join: the
`d`-dimensional simplicial complex whose maximal simplices have one vertex of each color. Let `f` be
a continuous map from `X` to a `d`-dimensional manifold `M`. A *topological Pach family* of size `s`
consists of `s` vertices of each color such that the images of all simplices spanned by one chosen
vertex of each color have a common point.

B. Bukh and A. Hubard, *On a topological version of Pach's overlap theorem*
([arXiv:1708.04350](https://arxiv.org/abs/1708.04350)), determined the order of the largest size that
exists for every map to the sphere `S^d`, which is `(log n)^(1/d)`. For all surfaces except `S²` they
found the order `log n`. For every manifold of dimension `d` they proved an upper bound of
order `(log n)^(1/(d-1))`, and they conjectured that this is the right order for every manifold
that is not a sphere.

This package proves the lower bound of this order for every connected manifold of dimension `d ≥ 2`
that is not homotopy equivalent to `S^d`. For `d = 2` and for `d ≥ 5` it follows for every connected
manifold that is not homeomorphic to `S^d`. Together with the upper bound of Bukh and Hubard, which
is not formalized, this confirms their conjecture in these dimensions. In dimensions 3 and 4 the
conjecture follows in the same way from the theorems of Perelman and Freedman, which are not
formalized here either.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library, in
[`TopComb/TopologicalPach`](../../lib/TopComb/TopologicalPach); this package collects the results.
Names without a namespace are in `TopComb.TopologicalPach`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Lower bound for manifolds that are not homotopy equivalent to `S^d`, `d ≥ 2` | `sharp_pach_of_not_homotopy_sphere` | [`PachNonsphere.lean`](../../lib/TopComb/TopologicalPach/PachNonsphere.lean) |
| Lower bound for surfaces that are not homeomorphic to `S²` | `sharp_pach_of_not_sphere_two` | [`PachSphereRecognition.lean`](../../lib/TopComb/TopologicalPach/PachSphereRecognition.lean) |
| Lower bound for manifolds that are not homeomorphic to `S^d`, `d ≥ 5` | `sharp_pach_of_not_sphere_high_dim` | [`PachSphereRecognition.lean`](../../lib/TopComb/TopologicalPach/PachSphereRecognition.lean) |
| The same for `d ≥ 2`, with the Poincaré conjecture for `d = 3, 4` as a hypothesis | `sharp_pach_of_not_sphere_of_low_dim_poincare` | [`PachSphereRecognition.lean`](../../lib/TopComb/TopologicalPach/PachSphereRecognition.lean) |
| Lower bound for `S^r × S^s`, `r, s ≥ 1` | `positiveSphereProduct_sharp_pach_equal` | [`CompactManifoldPach.lean`](../../lib/TopComb/TopologicalPach/CompactManifoldPach.lean) |
| Lower bound for `S² × S²` | `sphereProduct_sharp_pach_equal`, `sphereProduct_sharp_pach` | [`SphereProductPach.lean`](../../lib/TopComb/TopologicalPach/SphereProductPach.lean) |
| Lower bound for the torus | `torus_sharp_pach_equal` | [`CompactManifoldPach.lean`](../../lib/TopComb/TopologicalPach/CompactManifoldPach.lean) |
| Criterion for compact manifolds | `compactManifold_sharp_pach_of_top_pullback_zero` | [`CompactManifoldPach.lean`](../../lib/TopComb/TopologicalPach/CompactManifoldPach.lean) |
| The top class of `S^r × S^s` pulls back to zero | `pull_sphereProduct_top_eq_zero` | [`Pullback.lean`](../../lib/TopComb/TopologicalPach/Pullback.lean) |
| Infinite fundamental group: the top class pulls back to zero | `pull_eq_zero_of_infinite_fundamentalGroup` | [`Covering.lean`](../../lib/TopComb/TopologicalPach/Covering.lean) |
| The nonzero top class modulo 2 | `modTwoTopClass_ne_zero`, `modTwoTopClass_unique` | [`CompactModTwo.lean`](../../lib/TopComb/TopologicalPach/CompactModTwo.lean) |
| The diagonal class modulo 2 of a compact manifold | `exists_normalized_manifold_diagonal` | [`DiagonalManifoldDegree.lean`](../../lib/TopComb/TopologicalPach/DiagonalManifoldDegree.lean) |
| Many simplices through a common point | `exists_large_singular_vertex_intersection` | [`ManifoldSingularOverlap.lean`](../../lib/TopComb/TopologicalPach/ManifoldSingularOverlap.lean) |
| A dense coboundary gives a Pach family | `sharp_Pach_of_dense_coboundary` | [`CochainSharp.lean`](../../lib/TopComb/TopologicalPach/CochainSharp.lean) |

## The proof

Choose a point `y` of `M` that lies in the images of a positive proportion of all maximal simplices.
Intersection numbers with `y` define a cochain on `X` that is nonzero only on such simplices. Its
cohomology class is the pullback of the top class of `M`. If this pullback is zero, the cochain is
the coboundary of a cochain on the simplices of dimension `d - 1`. There are finitely many
possible values, so a positive proportion of the maximal simplices has the same nonzero pattern of
values on its facets. The theorem of D. Mubayi on blow-ups of hypergraphs
([arXiv:2611.33108](https://arxiv.org/abs/2611.33108)), applied to the facets with these values,
yields the vertex sets. The facets have `d` vertices, and this leads to the exponent `1/(d-1)`. For a
sphere the pullback need not be zero.

The pullback is taken with coefficients in a finite field, chosen for the manifold. For an infinite
fundamental group `ℤ/2` suffices, since maps from `X` lift to the universal cover. For a nontrivial
finite fundamental group the field has characteristic `p`, a prime divisor of the order of the
group, and the degree of the universal cover is zero in it. For a simply connected compact manifold
that is not a homotopy sphere, some finite field gives a nonzero class in a degree between `0` and
`d`, and by Poincaré duality the top class is a cup product, which pulls back to zero because `X`
has no cohomology in these degrees. A noncompact manifold is treated with a relative fundamental
class for the compact image of `f`.

The intersection numbers are defined for all continuous maps, with coefficients in `ℤ/2`, by a class
of `M × M` that is supported near the diagonal. No triangulation of `M` and no general position is
used. For other finite fields the same construction is carried out with signs. The theorem of Mubayi
is also formalized (`exists_hypergraph_blowup`, `exists_partite_clique_blowup`; see
[`literature/2611.33108`](../../literature/2611.33108/README.md)).

## Not formalized

* The upper bound of Bukh and Hubard, which shows that the order of the lower bounds is optimal.
* The Poincaré conjecture in dimensions 3 and 4 (Perelman, Freedman). It is needed only to pass from
  manifolds that are not homotopy equivalent to the sphere to manifolds that are not homeomorphic to
  it, and it is an explicit hypothesis of `sharp_pach_of_not_sphere_of_low_dim_poincare`.

## Notes on the statements

* The constant `c > 0` depends on the manifold. It does not depend on `n` or on the map. The bounds
  hold for all `n ≥ 1`. For small `n` they can be trivial.
* A manifold is a Hausdorff space with charts to a finite-dimensional real vector space. It has no
  boundary. It is connected and has dimension at least 2; it is compact only where the table says
  so. It need not be orientable and need not have a triangulation or a smooth structure.
* `SharpPach d M` states the lower bound for the manifold `M` of dimension `d`: there is a constant
  `c > 0` such that for all `n ≥ 1` and all continuous maps from `X` to `M` there is a topological
  Pach family of size at least `c (log n)^(1/(d-1))`.
* The set of vertices of each color is `{0, …, n-1}`. A point of `X` lies in the simplex spanned by
  chosen vertices if and only if its support is contained in the set of these vertices.
* `positiveSphereProduct_sharp_pach_equal a b` is the statement for `S^(a+1) × S^(b+1)`.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. Further
audit files are [`PachBlowup.lean`](../../lib/Audit/PachBlowup.lean),
[`PachSphereProduct.lean`](../../lib/Audit/PachSphereProduct.lean),
[`PachCompactManifold.lean`](../../lib/Audit/PachCompactManifold.lean),
[`PachNonsphere.lean`](../../lib/Audit/PachNonsphere.lean) and
[`PachSphereRecognition.lean`](../../lib/Audit/PachSphereRecognition.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
