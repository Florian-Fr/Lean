# Fractional Helly theorems and forbidden homological minors

**Resolves the conjecture of Kalai and Meshulam on fractional Helly theorems, and the conjectures of
Goaoc, Holmsen and Patáková and of Paták on forbidden homological minors of manifolds.**

This package contains new results. They have not been published in a journal or on the arXiv.

The fractional Helly theorem of M. Katchalski and A. Liu says that if a positive fraction of the
`(d+1)`-tuples of a finite family of convex sets in `ℝ^d` intersect, then a positive fraction of the
sets have a common point. G. Kalai and R. Meshulam conjectured that convexity can be replaced by a
bound on the homology of the intersections that may grow polynomially in the number `k` of
intersected sets (Conjectures 6 and 7 in G. Kalai, *Combinatorial expectations from commutative
algebra*, Oberwolfach Rep. 1, 2004, 1729–1734). The conjecture appears in two published forms: for
reduced Betti numbers in degrees up to `d` of size `O(k^d)` (S. Avvakumov, M. Bin and X. Goaoc,
*Intersection patterns of set systems on manifolds with slowly growing homological shatter
functions*, [arXiv:2601.02920](https://arxiv.org/abs/2601.02920), Conjecture 1), and for a sum of the
reduced Betti numbers of at most `γ k^(d+1)` (I. Bárány and G. Kalai, *Helly-type problems*,
[arXiv:2108.08804](https://arxiv.org/abs/2108.08804), Conjecture 2.6). For bounded Betti numbers the
first form was proved by X. Goaoc, A. F. Holmsen and Z. Patáková
([arXiv:2103.09286](https://arxiv.org/abs/2103.09286)), and for some functions that grow very slowly
by M. Bin ([arXiv:2411.18605](https://arxiv.org/abs/2411.18605)) and by Avvakumov, Bin and Goaoc.

Let `A_1, …, A_n` be subsets of `ℝ^d`, `d ≥ 1`, let `A_S` be the intersection of the sets `A_i` with
`i ∈ S`, and let `b_q(S)` be the dimension of `H_q(A_S; F)` over a field `F`.

**Theorem (Corollary 4).** Suppose that `b_q(S) ≤ B` for all `S ≠ ∅` and `q ≥ 0` with
`|S| + q ≤ d`. If at least `α * binom(n, d+1)` of the `(d+1)`-tuples intersect, then at least
`α n / (B (3e)^(d+1))` of the sets have a common point.

Only intersections of at most `d` sets enter the condition, and only finitely many Betti numbers.
The sets need not be open, closed or semialgebraic. Both forms of the conjecture follow over every
field, without the condition on the growth of the bound (Corollaries 5 and 6). The theorem holds for
subsets of every space that is `d`-thin, that is, whose open subsets have no homology in degrees
`d` and above (Theorem 3), and with `4e` in place of `3e` for subsets of every `d`-manifold
(Corollary 8).

The second part is about homological minors. A finite simplicial complex `K` is a homological minor
of a space `X` if there is a chain map with coefficients in `ℤ/2` from the simplicial chains of `K`
to the singular chains of `X` that sends each vertex to an odd number of points and disjoint faces
to chains with disjoint supports. Goaoc, Holmsen and Patáková conjectured that every `d`-manifold
`M` has a forbidden homological minor `K` in which the dimensions of two disjoint faces add up to at
most `d` (*Intersection patterns in spaces with a forbidden homological minor*,
[arXiv:2103.09286](https://arxiv.org/abs/2103.09286), Conjecture 7.1), and P. Paták conjectured that
every manifold has a forbidden homological minor (*A sharper Ramsey theorem for constrained
drawings*, [arXiv:1909.08489](https://arxiv.org/abs/1909.08489), Conjecture 2). Avvakumov, Bin and
Goaoc found forbidden minors for compact PL manifolds of dimension `d ≥ 3` that are
`(⌈d/2⌉ - 1)`-connected (arXiv:2601.02920, Theorem 3).

**Theorem (Theorem 11).** Let `r, s ≥ 0` with `2r + s - 1 = d ≥ 1`. The join `[3]^{*r} * Δ^s` of `r`
sets of three points and the `s`-simplex is a forbidden homological minor of every `d`-manifold. In
particular, `Δ^{d+1}` is one.

This proves both conjectures with a complex that depends only on `d`, and answers Problem 4 of Z.
Patáková (*Bounding Radon numbers via Betti numbers*,
[arXiv:1908.01677](https://arxiv.org/abs/1908.01677)) on a homological van Kampen–Flores theorem
for manifolds. Its formal proof is for finite triangulated homology manifolds and simplicial chain
maps. If a complex has a nonzero `d`-cycle modulo two, then the boundary of the `(d+1)`-simplex is a
homological minor of it (Theorem 15). With Theorem 3 this proves Conjecture 7.5 of Goaoc, Holmsen
and Patáková for all `d`-dimensional complexes with `d + 2` vertices (Corollary 16).

Every result below is proved without `sorry` and without literature hypotheses, and depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`. Theorem numbers refer to the manuscript
*Fractional Helly theorems and forbidden homological minors*. The Lean code is part of the library;
this package collects the results. Names are in `TopComb`. [`formalization.yaml`](formalization.yaml)
records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Theorem 3: `f_d ≤ ∑_{r=1}^d binom(t, r) B_{r-1}(d+1-r)` in metrizable `d`-thin spaces, over every field, and inequality (5.1) | `ShatterHelly.intersectingCount_le`, `strong_inequality` | [`Main.lean`](../../lib/TopComb/ShatterHelly/Main.lean) |
| Real normed spaces of dimension `d ≥ 1`, manifolds without compact components, and manifolds whose compact components have boundary are `d`-thin | `ShatterHelly.isThin_normedSpace`, `isThin_of_chartedSpace`, `isThin_of_manifoldWithBoundary` | [`TopThin.lean`](../../lib/TopComb/ShatterHelly/TopThin.lean), [`TopBoundary.lean`](../../lib/TopComb/ShatterHelly/TopBoundary.lean) |
| Corollary 4: at least `α n / (B (3e)^(d+1))` sets with a common point | `ShatterHelly.fractional_helly` | [`Main.lean`](../../lib/TopComb/ShatterHelly/Main.lean) |
| Corollaries 5 and 6: both forms of the conjecture of Kalai and Meshulam in `d`-thin spaces, with explicit `β(α)` | `ShatterHelly.fractional_helly_of_shatterFunction`, `fractional_helly_of_totalReducedBetti` | [`Main.lean`](../../lib/TopComb/ShatterHelly/Main.lean) |
| Conjectures 1 and 2 (Kalai and Meshulam, in the forms of arXiv:2601.02920 and arXiv:2108.08804) for subsets of `ℝ^d`, over every field | `ShatterHelly.kalai_meshulam`, `barany_kalai` | [`Main.lean`](../../lib/TopComb/ShatterHelly/Main.lean) |
| Theorem 7 and Corollary 8: subsets of `d`-manifolds, with or without boundary | `ShatterHelly.intersectingCount_le_of_manifold`, `fractional_helly_of_manifold` | [`TopManifold.lean`](../../lib/TopComb/ShatterHelly/TopManifold.lean) |
| Example 30: hyperplanes of a finite projective space | `ShatterHelly.projective_example` | [`ExProjective.lean`](../../lib/TopComb/ShatterHelly/ExProjective.lean) |
| Proposition 31: the constant of Corollary 4 is at most `2e²/(dB) < 15/(dB)` | `ShatterHelly.le_of_hasFractionalHellyConst_euclidean` | [`ExConstant.lean`](../../lib/TopComb/ShatterHelly/ExConstant.lean) |
| Proposition 33: `b_q(S) < 5B|S|^(d-q)` for open sets | `ShatterHelly.betti_inter_lt_growth` | [`ExGrowthMain.lean`](../../lib/TopComb/ShatterHelly/ExGrowthMain.lean) |
| Corollary 35: a probability measure with finite support if among any `p` sets some `d + 1` intersect | `ShatterHelly.exists_measure_euclidean` | [`ExFractional.lean`](../../lib/TopComb/ShatterHelly/ExFractional.lean) |
| Conjectures 1 and 2 over `ℤ/2` (second proof) | `AlgebraicHelly.shatter_fractionalHelly_growth`, `shatter_fractionalHelly_totalBetti` | [`ShatterTotalBetti.lean`](../../lib/TopComb/AlgebraicHelly/ShatterTotalBetti.lean) |
| Corollary 4 over `ℤ/2` with the constant `α n / (B d 2^(d+1) (d+1)!)`, for Betti numbers and for reduced Betti numbers | `AlgebraicHelly.shatter_fractionalHelly_modTwo`, `shatter_fractionalHelly_reducedModTwo`, `shatter_fractionalHelly_reducedModTwo_of_succ_le` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean), [`ShatterPolynomialHelly.lean`](../../lib/TopComb/AlgebraicHelly/ShatterPolynomialHelly.lean), [`ShatterTotalBetti.lean`](../../lib/TopComb/AlgebraicHelly/ShatterTotalBetti.lean) |
| Reduced Betti numbers at most `C|S|^d`, over `ℤ/2` | `AlgebraicHelly.shatter_fractionalHelly_polynomial` | [`ShatterPolynomialHelly.lean`](../../lib/TopComb/AlgebraicHelly/ShatterPolynomialHelly.lean) |
| Corollary 4 over a field of characteristic two with at least `n` elements | `AlgebraicHelly.shatter_fractionalHelly_charTwo` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean) |
| Vanishing of the Koszul cohomology for open sets in weights greater than `d` (used in the second proof) | `AlgebraicHelly.openSource_vandermonde_weight` | [`ShatterHellyMain.lean`](../../lib/TopComb/AlgebraicHelly/ShatterHellyMain.lean) |
| Theorem 15: a nonzero `d`-cycle gives `∂Δ^{d+1}` as a homological minor | `BoundaryMinor.nonzero_cycle_canonical_boundary_minor` | [`Minor.lean`](../../lib/TopComb/BoundaryMinor/Minor.lean) |
| Corollary 36 for subcomplexes: without the minor `∂Δ^{d+1}` all subcomplexes have no homology in degrees `q ≥ d` | `BoundaryMinor.hereditary_hZero_of_forbidden_subcomplex` | [`Minor.lean`](../../lib/TopComb/BoundaryMinor/Minor.lean) |
| Corollary 16: Conjecture 14 (Goaoc, Holmsen and Patáková, Conjecture 7.5) for complexes on `d + 2` vertices | `BoundaryMinor.forbidden_source_dplus2_fractionalHelly` | [`Helly.lean`](../../lib/TopComb/BoundaryMinor/Helly.lean) |
| Theorem 11 (i) for triangulated homology manifolds (another form) | `BorelDiagonal.forbidden_simplex_homology_manifold` | [`StandardLinks.lean`](../../lib/TopComb/BorelDiagonal/StandardLinks.lean) |
| Theorem 11 for triangulated homology manifolds and all `r, s` with `2r + s - 1 = d` (another form) | `BorelDiagonal.Pair.forbidden_triple_simplex_join` | [`BlockJoinCertificate.lean`](../../lib/TopComb/BorelDiagonal/BlockJoinCertificate.lean) |

## Idea of the proof

The homology of the intersections `A_S` is collected in a graded module over the polynomial ring
with one variable for each set, and its dimension in degree `d + 1` is compared with the dimensions
in degrees at most `d`. Since at most `t` of the sets intersect, `t` linear forms with Vandermonde
coefficients can replace the `n` variables. For open sets the Koszul complex of these forms consists
of Čech complexes, and since open subsets of a `d`-thin space have no homology in degrees `q ≥ d`,
the obstructions come in `d - 1` layers, one for each homological degree `q = r - 1` paired with
intersections of at most `d + 1 - r` sets. For arbitrary sets, finite diagrams of singular chains
are chosen in `d` stages such that each map from one stage to the next has rank at most `b_q(S)`,
and open neighborhoods of these chains have the same intersecting subfamilies. For subsets of a
manifold one point is removed from every closed component.

For Theorem 11, a homological almost embedding of `K` in `M` induces an equivariant chain map from
`K × K` to `M × M`. The pullback of the equivariant class of the diagonal vanishes on the deleted
product of `K`, and its restriction to a vertex is the nonzero class `θ^d` of `H^d(ℝP^∞; ℤ/2)`.
For contractible `K` this forces `θ^d` to vanish on the deleted product, which is not the case for
the complexes of the theorem, whose deleted joins are spheres of dimension `d + 1`.

## Not formalized

* Theorem 11 for manifolds without a triangulation, for noncompact manifolds, for manifolds with
  boundary and for singular chains, and the fact that triangulated manifolds satisfy the condition on
  links of the formal statements.
* Theorems 11 and 15 and Corollaries 16 and 36 over fields other than `ℤ/2`, the constant of
  Corollary 16 as printed, and Corollary 36 for open subsets that are not subcomplexes.
* Theorem 12 (Radon and fractional Helly numbers in manifolds) and Proposition 13.
* Corollary 34 (semialgebraic sets), Remarks 24, 28 and 32, and Example 29.

## Notes on the statements

* A space is `d`-thin over `F` if the singular homology over `F` of each of its open subsets vanishes
  in degrees `q ≥ d`; Theorem 3 assumes in addition that the space is metrizable, as the manuscript
  does. The field and the space lie in the same universe of types.
* Finite Betti numbers for `|S| + q ≤ d` are a separate hypothesis, since the dimension of a vector
  space of infinite dimension is zero in Mathlib.
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. In Theorem 7 the dimension is written `k + 1`; manifolds are
  Hausdorff and second countable, and may have a boundary.
* Proposition 31 requires the fractional Helly property only for families with at least `n₀`
  members. Proposition 33 holds for open subsets of every metrizable `d`-thin space.
* The statements in `TopComb.AlgebraicHelly` are for a real normed space of dimension `d` and
  homology with coefficients in `ℤ/2`. Those with an explicit constant assume `n ≥ 2(d+1)`, except
  `shatter_fractionalHelly_reducedModTwo_of_succ_le`.
* Theorem 15 is stated for complexes on a finite vertex set, and homological minors of a simplicial
  complex are simplicial chain maps under which disjoint faces have images without common vertices.
* Corollary 16 is stated for all complexes on `d + 2` vertices whose faces have at most `d + 1`
  vertices, for families of `n ≥ d + 1` subcomplexes and `0 < α ≤ 1`, with the conclusion that some
  `α n / ((C d^γ + 1) d 2^(d+1) (d+1)!)` members have a common point.
* The formal form of Theorem 11 is about a finite simplicial complex `T` whose faces have at most
  `d + 1` vertices and in which the link of every nonempty face with `j` vertices has the reduced
  homology of a sphere of dimension `d - j` over `ℤ/2`. It states that `[3]^{*r} * Δ^s` has no
  augmentation-preserving chain map to the simplicial chains of `T` under which disjoint faces have
  images without common vertices, and that its faces have at most `r + s + 1` vertices.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. Further audit files are
[`FractionalHellyGeneral.lean`](../../lib/Audit/FractionalHellyGeneral.lean) and
[`ShatterGeometricMain.lean`](../../lib/Audit/ShatterGeometricMain.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
