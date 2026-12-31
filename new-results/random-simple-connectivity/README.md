# Sharp thresholds for simple connectivity of random complexes

**Resolves the conjecture of Luria and Peled on the sharp threshold for simple connectivity of the
Linial–Meshulam random two-complex (Conjecture 1.3 of
[arXiv:1806.03351](https://arxiv.org/abs/1806.03351)), and determines the threshold constant for
simple connectivity of the random flag complex.**

This package contains new results. They have not been published in a journal or on the arXiv.

The Linial–Meshulam random two-complex `Y_2(n, p)` has `n` vertices, all edges, and each of the
`n(n-1)(n-2)/6` triangles independently with probability `p`. E. Babson, C. Hoffman and M. Kahle
(*The fundamental group of random 2-complexes*, J. Amer. Math. Soc. 24 (2011),
[arXiv:0711.2704](https://arxiv.org/abs/0711.2704)) showed that the threshold for simple
connectivity is `n^(-1/2)` up to factors `n^(±ε)`. Z. Luria and Y. Peled (*On simple connectivity of
random 2-complexes*, Discrete Comput. Geom. 67 (2022),
[arXiv:1806.03351](https://arxiv.org/abs/1806.03351)) proved that `p = (γn)^(-1/2)`, with
`γ = 4^4/3^3`, is a sharp threshold for the property that every triangle boundary bounds an
embedded triangulated disk. Since the graph of `Y_2(n, p)` is complete, `Y_2(n, c/√n)` is then
simply connected with high probability for every fixed `c > √27/16 = 0.3247…`, and they conjectured
that this is the sharp threshold for simple connectivity (Conjecture 1.3). A nullhomotopy of a
triangle boundary need not be an embedded disk, so the count of disks alone does not give the lower
bound.

The flag complex `X(n, p)` of the random graph `G(n, p)` has the cliques of the graph as its
simplices. M. Kahle (*Topology of random clique complexes*, Discrete Math. 309 (2009),
[arXiv:math/0605536](https://arxiv.org/abs/math/0605536), Theorem 3.4) proved that it is simply
connected with high probability for `p = ((3 log n + ω(n))/n)^(1/3)` with `ω(n) → ∞`. E. Babson
([arXiv:1207.5028](https://arxiv.org/abs/1207.5028)) proved that its fundamental group is nontrivial
for `n^(-1/2+ε) ≤ p ≤ n^(-1/3-ε)`, and A. Costa, M. Farber and D. Horak
([arXiv:1312.1208](https://arxiv.org/abs/1312.1208)) found elements of order two in part of this
range. A. Cohen Antonir, Y. Peled, A. Shapira, M. Tyomkyn and M. Zhukovskii (*When does a tree
activate the random graph?*, [arXiv:2507.05697](https://arxiv.org/abs/2507.05697), Corollary 1.6)
proved simple connectivity for `p ≥ (1+ε) n^(-1/3)`, and suggested in Section 6.3 that the sharp
threshold is `3/4^(4/3) · n^(-1/3)` (`3/4^(4/3) = 0.4724…`), the point where planar triangulations
of a cycle become frequent.

The main results are numbered as in the manuscript, in which Conjecture 1 is the conjecture of Luria
and Peled.

**Theorem 2.** Let `c > 0` be fixed and `p = c/√n`. With high probability `Y_2(n, p)` is simply
connected if `c > √27/16`, and it is not simply connected if `c < √27/16`. In the latter case all
but `o(n^3)` boundaries of absent triangles are not nullhomotopic, with high probability.

**Theorem 3.** Let `c > 0` be fixed and `p = c n^(-1/3)`. With high probability `X(n, p)` is simply
connected if `c > (4/27)^(1/3)`, and it is not simply connected if `c < (4/27)^(1/3)`. In the
latter case all but `o(n^4 p^4)` chordless squares are not nullhomotopic, with high probability.

The supercritical half of Theorem 2 is the theorem of Luria and Peled; its subcritical half is the
other half of their conjecture. Since simple connectivity of `Y_2(n, p)` is monotone in `p`, the two
halves give a sharp threshold at `(γn)^(-1/2)`. The constant `(4/27)^(1/3) = 0.5291…` of
Theorem 3 lies between the suggested `3/4^(4/3)` and the earlier upper constant 1. Nothing is
asserted at the two critical constants. Simple connectivity of `X(n, p)` is not a monotone property
of the graph, but once every pair of vertices has a common neighbor, which holds with high
probability at the scale `c n^(-1/3)`, adding edges induces a surjection on fundamental groups. So
in the random graph process simple connectivity is preserved from that moment on.

Every result below is proved without `sorry` and without literature hypotheses, and depends only on
the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is in
[`RandomThresholds`](RandomThresholds). Names are in `RandomThresholds`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Theorems 2 and 3, the four threshold assertions | `sharp_random_simple_connectivity_thresholds` | [`SharpSimpleConnectivity.lean`](RandomThresholds/SharpSimpleConnectivity.lean) |
| Theorem 3, simple connectivity for `c > (4/27)^(1/3)` | `flag_sharp_upper` | [`FlagUpperExact.lean`](RandomThresholds/FlagUpperExact.lean) |
| Theorem 2, simple connectivity for `c > √27/16` (Luria and Peled) | `LMUpperExact.lm_sharp_upper` | [`LMUpperExact.lean`](RandomThresholds/LMUpperExact.lean) |
| Theorem 3, nontrivial fundamental group for `c < (4/27)^(1/3)` | `flag_sharp_lower` | [`FlagLowerExact.lean`](RandomThresholds/FlagLowerExact.lean) |
| Theorem 2, nontrivial fundamental group for `c < √27/16` | `lm_sharp_lower` | [`LMLowerExact.lean`](RandomThresholds/LMLowerExact.lean) |
| Theorem 2, all but `o(n^3)` absent triangles not null | `lm_all_but_negligible_triangles_nonnull` | [`RootNonnullExact.lean`](RandomThresholds/RootNonnullExact.lean) |
| Theorem 3, all but `o(n^4 p^4)` chordless squares not null | `flag_all_but_negligible_squares_nonnull` | [`RootNonnullExact.lean`](RandomThresholds/RootNonnullExact.lean) |
| Remark after Theorem 3: surjection on edge-path classes under the common-neighbor property | `edgePathClassMono_surjective_commonNeighbor` | [`FlagUpperAssembly.lean`](RandomThresholds/FlagUpperAssembly.lean) |
| Remark after Theorem 3: simple connectivity is preserved | `simplyConnected_commonNeighbor_mono` | [`FlagUpperAssembly.lean`](RandomThresholds/FlagUpperAssembly.lean) |
| Remark after Theorem 3: common neighbors with high probability for `0 < c ≤ 1` | `commonNeighbor_whp` | [`FlagUpperAssembly.lean`](RandomThresholds/FlagUpperAssembly.lean) |
| Remark after Theorem 3: simple connectivity at `c` implies it at every `C ≥ c` | `flag_upper_monotone_commonNeighbor` | [`FlagUpperAssembly.lean`](RandomThresholds/FlagUpperAssembly.lean) |

The definitions in the statements are `flagGraphLaw` and `lmLaw` in
[`Model.lean`](RandomThresholds/Model.lean); `scaledParam`, `flagCritical` and `lmCritical` in
[`Probability.lean`](RandomThresholds/Probability.lean); `lmNullRootCount` and `flagNullRootCount`
in [`RootNonnullCounts.lean`](RandomThresholds/RootNonnullCounts.lean); `ActualNullTriangle`,
`ActualNullSquare` and `triangleEdgePath` in
[`RootNonnullFractions.lean`](RandomThresholds/RootNonnullFractions.lean); `allSquareCopies` in
[`AllSquareRobustness.lean`](RandomThresholds/AllSquareRobustness.lean); `squarePattern` in
[`SquareConcentration.lean`](RandomThresholds/SquareConcentration.lean); `triangleRoots` in
[`LMRootSupply.lean`](RandomThresholds/LMRootSupply.lean); `FlagSquareData` and `squareEdgePath` in
[`FlagQuotient.lean`](RandomThresholds/FlagQuotient.lean); `CommonNeighborProperty` in
[`FlagUpperAssembly.lean`](RandomThresholds/FlagUpperAssembly.lean); and `edgePathClassMono` in
[`GiantSection.lean`](RandomThresholds/GiantSection.lean). From the library they use
`TopComb.Expansion.linialMeshulam` in
[`Basic.lean`](../../lib/TopComb/Expansion/RandomComplex/Basic.lean),
`TopComb.LinialMeshulam.lmSimplicial` in
[`TorsionRandomModel.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionRandomModel.lean),
`SimpleGraph.cliqueComplex` in
[`CliqueComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/CliqueComplex.lean)
and `AbstractSimplicialComplex.edgePathGroupMulEquivFundamentalGroup` in
[`Realization.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/EdgePathGroup/Realization.lean).

## Idea of the proof

The two lower bounds use the same approach. A small subcomplex of either model may contain dense
parts that prevent a direct isoperimetric inequality. The vertex sets that support such parts are
merged, which gives a quotient in which only a vanishing fraction of the vertices lies in classes
with more than one element. In the quotient, normalized surface pieces of pure subcomplexes are
counted. In the Linial–Meshulam model the growth constant is `256/27`, that of ordinary planar
triangulations (W. T. Tutte, Canad. J. Math. 14 (1962)). In a flag complex a triangulated disk whose
boundary is a triangle can be replaced by that triangle, so only irreducible triangulations count,
and their growth constant is `27/4` by the enumeration of É. Fusy
([arXiv:math/0602163](https://arxiv.org/abs/math/0602163)); this gives `(4/27)^(1/3)`.

The counts give two complementary facts: almost every short boundary has no mod-two filling on a
polylogarithmic number of labels, and every null loop in a small subcomplex has a small null
support.
Face replacements and simultaneous collapses give substitutions of bounded length in local
universal covers. Attaching redundant disks along the resulting short null loops gives an auxiliary
complex to which the local-to-global isoperimetric theorem of P. Papasoglu applies, in the form of
Y. Ollivier ([arXiv:math/0301187](https://arxiv.org/abs/math/0301187), Theorem 51). This rules out
singular nullhomotopies, not only embedded fillings.

For the upper bound in the flag model, irreducible triangulations of a quadrangle give homotopies
between paths of two edges with fixed endpoints. A moment argument gives a large class of such paths
for almost every endpoint from a fixed root. These classes give a section of the universal cover
with too many consistent edges for the spectral expansion of the vertex links (spectral descent in
the sense of I. Oppenheim, [arXiv:1709.04431](https://arxiv.org/abs/1709.04431)), unless the cover
is trivial.

## Not formalized

* The step from the statements for each fixed `c` to a sharp threshold in the sense of the
  conjecture, with `(1 ± ε(n))` in place of fixed constants: it uses the monotonicity of simple
  connectivity of `Y_2(n, p)` in `p` and a diagonal choice of `ε(n)`.
* The lemmas and propositions of Sections 2 to 6 of the manuscript in the form stated there. The
  formal proof has its own intermediate statements, which have not been matched with these.
* The results of other authors that are cited for comparison, and the decimal values of the
  constants.

## Notes on the statements

* "With high probability" means that the probability tends to 1 for `n → ∞`, as a limit of
  `Measure.real` along `atTop`. `G(n, p)` is the binomial random graph of Mathlib on `Fin n`
  (`flagGraphLaw`, `SimpleGraph.binomialRandom`). `Y_2(n, p)` is `lmLaw`, the law
  `TopComb.Expansion.linialMeshulam` on sets of 3-element subsets of `Fin n` under which each
  3-element subset is present independently with probability `p`; its complex
  `TopComb.LinialMeshulam.lmSimplicial 2 Y` has all vertices and edges and the triangles in `Y`.
* The parameter is `scaledParam d c n`, the number `c n^(-1/d)` truncated to the interval `[0, 1]`,
  with `d = 2` for `Y_2(n, p)` and `d = 3` for `X(n, p)`. This makes no difference for `n ≥ c^2`
  and `n ≥ c^3`, respectively. `lmCritical` is `√27/16` and `flagCritical` is `(4/27)^(1/3)`.
* The flag complex is `SimpleGraph.cliqueComplex`, whose faces are the nonempty finite cliques.
  `Realization` is the geometric realization of Tau Ceti, the union of the coordinate simplices in
  `Fin n →₀ ℝ` with the weak topology; `SimplyConnectedSpace` and `FundamentalGroup` are those of
  Mathlib. A loop is nullhomotopic if the class of its edge path is trivial under the isomorphism
  `edgePathGroupMulEquivFundamentalGroup` from the edge-path group to the fundamental group of the
  realization.
* The subcritical assertions are proved in the stronger form that with high probability the
  fundamental group is nontrivial at some base point (`flag_sharp_lower`, `lm_sharp_lower`);
  `sharp_random_simple_connectivity_thresholds` states that the probability of simple connectivity
  tends to 0.
* "All but `o(n^3)`" means that for every `η > 0` the probability that at least `η n^3` sets of
  three vertices are absent triangles with nullhomotopic boundary tends to 0
  (`lm_all_but_negligible_triangles_nonnull`, with `lmNullRootCount`). "All but `o(n^4 p^4)`" means
  that for every `η > 0` the probability that at least `η n^4 p^4` sets of four vertices span a
  chordless square (an induced cycle of length four, `allSquareCopies`) with nullhomotopic boundary
  tends to 0 (`flag_all_but_negligible_squares_nonnull`, with `flagNullRootCount`).
* The supercritical assertion of Theorem 2 is the theorem of Luria and Peled. The formal proof does
  not follow their proof; it uses an independent argument with finite disk witnesses, a branching
  estimate and sprinkling.
* The supercritical assertion of Theorem 3 is proved formally for `(4/27)^(1/3) < c ≤ 1` and
  extended to `c > 1` by `flag_upper_monotone_commonNeighbor`. `commonNeighbor_whp` is stated for
  `0 < c ≤ 1`, which suffices for this extension. `simplyConnected_commonNeighbor_mono` assumes
  `n > 0` and the common-neighbor property of the smaller graph.

## Verification

`scripts/verify.sh` builds the package with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the 1,048 modules of [`RandomThresholds`](RandomThresholds)
through Lean's kernel. The modules `RandomThresholds/*Audit.lean` are part of the build and check
the axioms of intermediate results. The package requires the library [`lib/`](../../lib/README.md)
by path, with Lean `v4.36.0`, Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) at
the revisions pinned there; the library is checked by `../../lib/scripts/verify.sh`.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
