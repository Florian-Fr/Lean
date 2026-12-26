module

public import TopComb.LocalHomology.Balls
public import TopComb.LocalHomology.Buchsbaum
public import TopComb.LocalHomology.Examples
public import TopComb.LocalHomology.GorensteinStar
public import TopComb.LocalHomology.LinkIso
public import TopComb.LocalHomology.Munkres

/-!
# Local homology of polyhedra and topological invariance

This module collects the results on the local homology of the polyhedron `|K|` of a finite
simplicial complex `K`, and on the properties of `K` that depend only on the space `|K|`. The
polyhedron is `TopComb.Nerve.Poly K`, and `TauCeti.localHomology M {x} i` is `H_i(X, X ∖ {x}; M)`.

**Local homology and links.** Let `σ` be the carrier of a point `x` of `|K|`, the smallest face
that contains `x`. Then `H_i(|K|, |K| ∖ {x}; M) ≅ H̃_{i - |σ|}(|link σ|; M)`.

* `TopComb.LocalHomology.nonempty_iso_link`: the isomorphism for `i ≥ |σ|`.
* `TopComb.LocalHomology.isZero_of_lt`, `TopComb.LocalHomology.isZero_of_link_ne_bot`,
  `TopComb.LocalHomology.nonempty_iso_of_link_eq_bot`: the degrees `i < |σ|`. The local homology is
  zero, with the exception of the degree `|σ| - 1` for a maximal face `σ`, where it is `M`.
* `TopComb.LocalHomology.exists_support_eq`: every face is the carrier of a point.

**Cohen–Macaulay complexes** (J. Munkres). Let `K` have dimension `d`.

* `TopComb.LocalHomology.isCohenMacaulay_iff_of_homeomorph`: `K` is Cohen–Macaulay over `R` if and
  only if `H̃_i(|K|; R) = 0` and `H_i(|K|, |K| ∖ {x}; R) = 0` for all `x` and all `i < d`.
* `TopComb.LocalHomology.isCohenMacaulay_congr`, `TopComb.LocalHomology.ringIsCohenMacaulay_congr`,
  `TopComb.LocalHomology.isCohenMacaulay_subdivision_iff`: so the property depends only on `|K|`,
  and the same holds for the Cohen–Macaulay property of the face ring `k[K]`.
* `TopComb.LocalHomology.isCohenMacaulay_skeleton_iff`: the skeleta of `K` that are Cohen–Macaulay.
* `TopComb.LocalHomology.isCohenMacaulay_of_homeomorph_closedBall`: all triangulated balls are
  Cohen–Macaulay. For spheres see `TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere`.

**Buchsbaum complexes.** `TopComb.IsBuchsbaum R K` says that `K` is pure and that the reduced
homology of the links of the nonempty faces vanishes below their dimensions.

* `TopComb.LocalHomology.isBuchsbaum_iff_of_homeomorph`: this holds if and only if the local
  homology of `|K|` vanishes below the dimension.
* `TopComb.LocalHomology.isBuchsbaum_congr`: the property depends only on `|K|`.
* `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace`,
  `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace`: triangulated manifolds, without or
  with boundary, are Buchsbaum.

**Gorenstein\* complexes.** `TopComb.IsGorensteinStar k K d` says that all links, also that of the
empty face, have the homology of a sphere of their dimension.

* `TopComb.isGorensteinStar_iff`: these are the Eulerian Cohen–Macaulay complexes.
* `TopComb.LocalHomology.isGorensteinStar_iff_of_homeomorph`: they are the triangulations of the
  homology spheres (`TopComb.LocalHomology.IsHomologySphere`).
* `TopComb.IsGorensteinStar.hNumber_sub_eq`: the Dehn–Sommerville equations.

**Example.** The complex `TopComb.LocalHomology.twoEdges` of two disjoint edges is Buchsbaum, since
it is a manifold with boundary, but it is not Cohen–Macaulay, since it is not connected. Hence no
triangulation of two disjoint segments is Cohen–Macaulay
(`TopComb.LocalHomology.not_isCohenMacaulay_of_homeomorph_twoEdges`).

## References

* J. Munkres, *Topological results in combinatorics*, Michigan Math. J. 31 (1984), 113–128.
* R. P. Stanley, *Combinatorics and commutative algebra*, second edition, Birkhäuser, 1996.
-/

@[expose] public section
