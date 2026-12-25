# Fair division and generalizations of Sperner- and KKM-type results

> M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner, *Fair division
> and generalizations of Sperner- and KKM-type results*,
> [arXiv:1701.04955](https://arxiv.org/abs/1701.04955).

This package formalizes all numbered results of the paper, with Conjecture 2.11 stated as a
definition, and the unnumbered results of Sections 2 and 4 listed below. The results of Section 3
proved in the formalization of arXiv:1702.07325 ([`papers/1702.07325`](../1702.07325/README.md),
namespace `SecretPreferences`) and in the shared library ([`lib/`](../../lib/README.md), namespace
`TopComb.FairDivision`), among them Theorem 3.5 (Bapat) with the count of at least `(d+1)!` colorful
pairs, are stated in the paper's numbering; most results of Section 4 are proved by the library's
pseudomanifold and polytope modules (namespaces `TopComb.Pseudomanifold` and `TopComb.Polytope`).
The rest is listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FairDivisionKKM`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 2.1 (Alon, cited) | `theorem_2_1` | [`Necklace/Alon.lean`](FairDivisionKKM/Necklace/Alon.lean) |
| §2, ham sandwich theorem | `ham_sandwich`, `massDelta_one_le` | [`Equipartition.lean`](FairDivisionKKM/Equipartition.lean) |
| §2, lower bound of Avis and Ramos | `avis_ramos` | [`Equipartition.lean`](FairDivisionKKM/Equipartition.lean) |
| Theorem 2.2, cases `k = 1` and `k = 2` | `theorem_2_2_one`, `theorem_2_2_two` | [`Equipartition.lean`](FairDivisionKKM/Equipartition.lean) |
| Theorem 2.2, case `k = 3`, `j ∈ {2, 4}` | `theorem_2_2_three` | [`Equipartition.lean`](FairDivisionKKM/Equipartition.lean) |
| Lemma 2.3, moving cuts off the beads | `lemma_2_3` | [`Necklace/Rounding.lean`](FairDivisionKKM/Necklace/Rounding.lean) |
| Theorem 2.4, cyclic splittings for four thieves | `theorem_2_4` | [`Necklace/Cyclic.lean`](FairDivisionKKM/Necklace/Cyclic.lean) |
| Example 2.5 | `example_2_5`, `example_2_5_four` | [`Necklace/Examples.lean`](FairDivisionKKM/Necklace/Examples.lean) |
| Theorem 2.7, binary splittings for two kinds | `theorem_2_7` | [`Necklace/Binary.lean`](FairDivisionKKM/Necklace/Binary.lean) |
| Lemma 2.8 | `lemma_2_8` | [`Necklace/Balanced.lean`](FairDivisionKKM/Necklace/Balanced.lean) |
| Lemma 2.9 | `lemma_2_9` | [`Necklace/Balanced.lean`](FairDivisionKKM/Necklace/Balanced.lean) |
| Example 2.10 | `example_2_10` | [`Necklace/Examples.lean`](FairDivisionKKM/Necklace/Examples.lean) |
| Summary after Example 2.10, `k = 4` | `binary_splitting_four` | [`Necklace/Cyclic.lean`](FairDivisionKKM/Necklace/Cyclic.lean) |
| Summary after Example 2.10, `q ≤ 2` | `binary_splitting_of_le_two` | [`Necklace/Gray.lean`](FairDivisionKKM/Necklace/Gray.lean) |
| Conjecture 2.11, as a definition only | `Conjecture_2_11` | [`Necklace/Examples.lean`](FairDivisionKKM/Necklace/Examples.lean) |
| Lemma 3.1 (Sperner, cited) | `lemma_3_1` | [`Sperner.lean`](FairDivisionKKM/Sperner.lean) |
| Theorem 3.2 (Knaster, Kuratowski, Mazurkiewicz, cited) | `theorem_3_2` | [`Sperner.lean`](FairDivisionKKM/Sperner.lean) |
| Theorem 3.3 (Gale, cited), colorful KKM theorem | `TopComb.FairDivision.colorful_kkm` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| Corollary 3.4, envy-free cake division for hungry players | `corollary_3_4` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 3.5 (Bapat, cited), colorful Sperner lemma | `theorem_3_5` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Remark after Theorem 3.5, Bapat's count of `(d+1)!` pairs | `theorem_3_5_count` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 3.6, strong colorful KKM | `theorem_3_6` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Corollary 3.7, secretive cake cutting | `corollary_3_7` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 3.8, strong colorful KKM for dual covers | `theorem_3_8` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Corollary 3.9, secretive rental harmony | `corollary_3_9` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| Theorem 4.1 (De Loera, Peterson, Su, cited), polytopal Sperner lemma | `theorem_4_1`, `TopComb.Polytope.polytopal_sperner` | [`Polytopal.lean`](FairDivisionKKM/Polytopal.lean) |
| Theorem 4.2, Grünbaum's theorem, strong form | `theorem_4_2`, `TopComb.Pseudomanifold.exists_isFaceCarriedSubdivision_simplexBoundary` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| Lemma 4.3 | `lemma_4_3` | [`RainbowFacets.lean`](FairDivisionKKM/RainbowFacets.lean) |
| Theorem 4.4, rainbow facets of simplicial polytopes | `theorem_4_4` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| Remark after Theorem 4.2, `f_{d-1}(P)/(d + 1)` rainbow facets | `theorem_4_4_facets_div` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| Remark after Theorem 4.4, no stacking hypothesis | `theorem_4_4_general` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| Lemma 4.5 | `lemma_4_5`, `TopComb.Pseudomanifold.even_ncard_zeroSet_add_ncard_posBoundarySet` | [`PathFollowing.lean`](FairDivisionKKM/PathFollowing.lean) |
| Lemma 4.6 | `lemma_4_6` | [`RainbowFacets.lean`](FairDivisionKKM/RainbowFacets.lean) |
| Theorem 4.7, quantitative Sperner lemma for pseudomanifolds | `theorem_4_7`, `theorem_4_7_stacked`, `theorem_4_7_sphere` | [`RainbowFacets.lean`](FairDivisionKKM/RainbowFacets.lean) |
| Theorem 4.8, colorful quantitative Sperner lemma | `theorem_4_8` | [`RainbowFacets.lean`](FairDivisionKKM/RainbowFacets.lean) |
| Theorem 4.9, colorful quantitative KKM theorem for pseudomanifolds | `theorem_4_9`, `TopComb.Pseudomanifold.numFacets_le_kkm` | [`PseudomanifoldKKM.lean`](FairDivisionKKM/PseudomanifoldKKM.lean) |

**Not formalized:** Conjecture 2.11, which is open and is stated as the definition
`Conjecture_2_11`; the remarks of Section 2 that relate binary splittings to Ramos' conjecture
(before Definition 2.6, in the summary after Example 2.10 and after Conjecture 2.11), which are
informal and not stated as results; the remark that Theorem 3.3 is equivalent to the existence of
envy-free cake divisions (an informal remark). Of Section 4: the comparisons with Barnette's lower
bound theorem and its extensions (cited, used only to compare bounds), and with the bounds of
Meunier and Musin (cited, stated for comparison); the remark that `∂K` is the topological boundary
of `|K|` (no result uses it).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| necklace, number of beads of a kind | `beadCount`, `beadsBelow` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| `k`-splitting, its size and distribution order | `IsBeadCutSeq`, `InPiece`, `beadShare`, `IsSplitting` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| measures `μ_i` of the beads (Lemma 2.3) | `beadCDF`, `unitRamp` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| adjacent pieces | `PieceNonempty` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| cyclic `4`-splitting | `IsCyclic` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| Definition 2.6, binary necklace splitting | `IsBinary` | [`Necklace/Defs.lean`](FairDivisionKKM/Necklace/Defs.lean) |
| balanced subnecklace (Lemmas 2.8, 2.9) | `IsBalancedWindow` | [`Necklace/Balanced.lean`](FairDivisionKKM/Necklace/Balanced.lean) |
| mass, orthants, equipartition by `k` hyperplanes | `TopComb.MassPartition.IsMass`, `TopComb.MassPartition.affineOrthant`, `TopComb.MassPartition.IsEquipartitionK` | [`MassPartition/Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `Δ(j, k)` | `TopComb.MassPartition.massDelta`, `TopComb.MassPartition.MassEquipartPropK` | [`MassPartition/Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `⌈j(2^k − 1)/k⌉` | `TopComb.MassPartition.ramosBound` | [`MassPartition/Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| Sperner coloring of a triangulation of `Δ_d` | `IsSpernerColoring`, `TopComb.FairDivision.IsSpernerLabeling` | [`Sperner.lean`](FairDivisionKKM/Sperner.lean) |
| points of the simplex | `TopComb.simplex` | [`Results.lean`](FairDivisionKKM/Results.lean) |
| KKM and dual KKM covers | `TopComb.FairDivision.IsKKMCover`, `TopComb.FairDivision.IsDualKKMCover`, `TopComb.FairDivision.simplexFace` | [`FairDivision/KKM.lean`](../../lib/TopComb/FairDivision/KKM.lean) |
| `d`-polytope, its faces and vertices | `Convex.IsPolytope` with nonempty interior in `EuclideanSpace ℝ (Fin d)`, `Convex.IsFace`, `Set.extremePoints` | [`Polytopal.lean`](FairDivisionKKM/Polytopal.lean) |
| Sperner coloring of a triangulation of a polytope, rainbow facet | `IsPolytopeSpernerColoring`, `IsRainbowFacet` | [`Polytopal.lean`](FairDivisionKKM/Polytopal.lean) |
| `d`-pseudomanifold, with boundary, links, degree, `f_{d-1}` | `TopComb.Pseudomanifold.IsClosedPseudomanifold`, `TopComb.Pseudomanifold.IsPseudomanifoldWithBoundary`, `TopComb.Pseudomanifold.degree`, `TopComb.Pseudomanifold.numFacets` | [`Pseudomanifold/Basic.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Basic.lean) |
| `∂K` a subdivision of `B`, Sperner coloring, rainbow facet | `TopComb.Pseudomanifold.IsCarriedSubdivision`, `TopComb.Pseudomanifold.IsSpernerColoringWrt`, `TopComb.Pseudomanifold.IsRainbowFacet`, `TopComb.Pseudomanifold.rainbowColorSets` | [`Pseudomanifold/Carried.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Carried.lean) |
| stacking, stacking vertex, stacked complex | `TopComb.Pseudomanifold.IsStackingVertex`, `TopComb.Pseudomanifold.IsStacked` | [`Pseudomanifold/Stacking.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Stacking.lean) |
| geometric realization `\|B\|` | `polyhedron` | [`RainbowFacets.lean`](FairDivisionKKM/RainbowFacets.lean) |
| geometric realization `\|K\|` in `ℝ^V`, KKM cover of `\|K\|`, the sets `I_1, …, I_m` | `TopComb.Pseudomanifold.realization`, `stdBasisVector`, `TopComb.Pseudomanifold.IsKKMCover`, `TopComb.Pseudomanifold.kkmColorSets` | [`Pseudomanifold/KKM.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/KKM.lean) |
| facewise affine map `f : K → ℝ^d`, points of `\|K\|`, non-degenerate, `r(f)`, `r₊(f)` | `TopComb.Pseudomanifold.affineValue`, `TopComb.Pseudomanifold.IsPointOf`, `TopComb.Pseudomanifold.IsNondegenerate`, `TopComb.Pseudomanifold.zeroSet`, `TopComb.Pseudomanifold.posBoundarySet` | [`Pseudomanifold/PathFollowing.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/PathFollowing.lean) |
| simplicial `d`-polytope, its boundary complex `∂P`, the vertex set of a facet | `TopComb.Polytope.IsSimplicial`, `TopComb.Polytope.boundaryComplex`, `TopComb.Polytope.faceVertices`, `Convex.IsFacet` | [`Polytope/BoundaryComplex.lean`](../../lib/TopComb/Polytope/BoundaryComplex.lean) |
| stacking vertex of a simplicial polytope | `IsPolytopeStackingVertex` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| `∂P` a subdivision of `∂Δ_d` | `TopComb.Pseudomanifold.IsFaceCarriedSubdivision`, `TopComb.Pseudomanifold.faceCarriedSub`, `PreAbstractSimplicialComplex.simplexBoundary` | [`Pseudomanifold/Subdivision.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Subdivision.lean) |
| barycentric subdivision, rainbow faces for `c_0, …, c_d` | `TopComb.Pseudomanifold.chainSubdivision`, `TopComb.Pseudomanifold.colorfulColorSets` | [`Pseudomanifold/Barycentric.lean`](../../lib/TopComb/Combinatorics/Pseudomanifold/Barycentric.lean) |

**Masses and `Δ(j, k)`.** A mass is a finite measure on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) for
which every affine hyperplane `{y | ⟪u, y⟫ = a}`, `u ≠ 0`, is null. Affine hyperplanes
`⟪uᵢ, y⟫ = aᵢ` (`i < k`, all `uᵢ ≠ 0`) equipartition a mass if the `2^k` open orthants
`affineOrthant u a β`, where `(-1)^{βᵢ} (⟪uᵢ, y⟫ − aᵢ) > 0` for all `i`, have the same measure.
`MassEquipartPropK j k d` says that any `j` masses on `ℝ^d` have a common equipartition by `k`
hyperplanes, and `massDelta j k` is the least such `d` (an infimum of natural numbers). For `j ≥ 1`
it is attained (`TopComb.MassPartition.massEquipartPropK_massDelta`), and the property holds
exactly in the dimensions `d ≥ massDelta j k`
(`TopComb.MassPartition.massEquipartPropK_iff_massDelta_le`); `massDelta 0 k = 0`
(`massDelta_zero`). For `j ≥ 1`, `MassEquipartPropK` is equivalent to the library's equipartition
properties for absolutely continuous probability measures, `EquipartPropK`
(`massEquipartPropK_iff_equipartPropK`) and, for two hyperplanes, `EquipartProp`
(`massEquipartPropK_two_iff`), and `massDelta j 2` is the library's `delta2 j`
(`massDelta_two_eq_delta2`). `ramosBound j k` is `⌈j(2^k − 1)/k⌉`, a ceiling of a rational
number.

**Triangulations and Sperner colorings.** A triangulation of `Δ_d` is a finite Mathlib geometric
simplicial complex whose space is the standard simplex; its facets are its maximal faces. A Sperner
coloring in the paper's sense (`IsSpernerColoring`: a vertex lying in the face of `Δ_d` with vertex
set `I` has its color in `I`) is the library's `IsSpernerLabeling` (the color is a positive
coordinate of the vertex), by `isSpernerColoring_iff`. An ordering `v₀, …, v_d` of the vertices of
a facet `σ` is a tuple whose image is `σ`, and Bapat's count bounds the `Set.ncard` of the set of
colorful pairs `(σ, v)` (which is `0` for infinite sets, so the bound also shows that the set is
finite).

**Polytopes.** A `d`-polytope is a polytope `P` (the convex hull of a finite set, PaperLib's
`Convex.IsPolytope`) in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) with nonempty interior. Its faces are
its exposed faces (`Convex.IsFace`, which include `P` itself), its vertices are its extreme points,
and `n` is the number of extreme points (`Set.ncard`). A triangulation of `P` is a finite Mathlib
geometric simplicial complex whose space is `P`; its facets are its maximal faces. A Sperner
coloring (`IsPolytopeSpernerColoring`) sends each vertex `v` of the triangulation to a point that is
a vertex of every face of `P` containing `v`, and a rainbow facet (`IsRainbowFacet`) is a facet on
whose vertices the coloring is injective, as in the paper. Theorem 4.1 counts the rainbow facets
with `Set.ncard`, and its bound `n − d` is a subtraction of natural numbers.

**Necklaces.** A necklace with `N` beads of `q` kinds is a map `b : Fin N → Fin q`, beads
counted from `0`. A `k`-splitting with `s` cuts is a monotone `c : Fin (s + 2) → ℕ` from `0` to
`N`, piece `p` holding the beads `m` with `c p.castSucc ≤ m < c p.succ`, together with a map
`T : Fin (s + 1) → Fin k` giving the pieces to the thieves, such that every thief receives the same
number of beads of each kind. Repeated cuts give empty pieces, so "size at most `s`" is "exactly
`s` cuts". Thieves are numbered `0, …, k - 1`.

**Measures of the beads.** In Lemma 2.3 bead `m` is the interval `[m/N, (m+1)/N]` of `[0, 1]`, and
`beadCDF b i x` is the measure of `[0, x]` for the beads of kind `i`. Splittings of `[0, 1]` are
the library's cut sequences `TopComb.Necklace.IsCutSeq` with equal class increments
`TopComb.Necklace.classIncr`.

**Adjacency.** Two pieces are adjacent if they are consecutive and both nonempty. A `4`-splitting
is cyclic if no adjacent pieces go to the thieves `0, 2` or to the thieves `1, 3` (the paper's
pairs `1, 3` and `2, 4`). A splitting is binary if the thieves have distinct strings of length
`Nat.clog 2 k` (the `t` with `2^(t-1) < k ≤ 2^t`) such that two distinct thieves receiving adjacent
pieces have strings at Hamming distance one. This reading of adjacency is confirmed by the author.

**Balanced subnecklaces.** In Lemmas 2.8 and 2.9 the necklace of black and white beads on `[0, k]`
is given by the cumulative function `F` of the black beads, any function continuous on `[0, k]`.
The window `[x, x + b] ⊆ [0, k]` is balanced if `F (x + b) - F x = b / k · (F k - F 0)`.

**Simplex.** Points of the simplex (prices, lengths of consecutive cake pieces) are points of
the library's `TopComb.simplex (Fin (d + 1))`.

**KKM covers.** The KKM and dual KKM covers are the library's `IsKKMCover` and `IsDualKKMCover`,
stated with faces `simplexFace`. Their sets are subsets of the ambient space `Fin (d + 1) → ℝ`,
closed there; for subsets of the simplex this is the paper's condition.

**Preferences.** Preferences are set-valued and closed, allowing ties. See the README of
[`papers/1702.07325`](../1702.07325/README.md) ("Definitions") for the details of these
encodings.

**Pseudomanifolds.** Complexes are Mathlib's `PreAbstractSimplicialComplex` (faces are nonempty
finite sets). `IsPseudomanifoldWithBoundary K d` says that `K` is finite, pure of dimension `d`,
strongly connected, that every `(d - 1)`-face lies in one or two facets (PaperLib's
`IsPseudomanifold`), and that the link of every face of codimension at least two is connected
(`HasConnectedLinks`); `IsClosedPseudomanifold` adds that every `(d - 1)`-face lies in two facets.
The boundary `∂K` is PaperLib's `pseudomanifoldBoundary`. The degree of a vertex is the number of
vertices of its link, and `numFacets B (d - 1)` is `f_{d-1}(B)`.

**Subdivisions and colorings.** "`∂K` is a subdivision of `B`" is
`IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ`: `κ x` is the face of `B` subdivided by
the vertex `x` of `∂K`, every face of `∂K` is carried by a face of `B`, for every face `τ` of
`B` the faces of `∂K` carried by `τ` form a weak `(dim τ)`-pseudomanifold whose boundary consists
of the faces carried by the facets of `τ`, and every vertex of `B` is subdivided by an odd number
of vertices. A coloring `c : ι → β` is a Sperner coloring if `c x ∈ κ x` for every vertex `x` of
`∂K`. A rainbow facet is a facet on whose `d + 1` vertices `c` is injective, and
`rainbowColorSets K d c` is the set of their color sets, so its cardinality is the number of
rainbow facets with pairwise distinct sets of colors.

**Simplicial polytopes.** A polytope is simplicial (`IsSimplicial`) if the vertices of each
proper face are affinely independent. Its boundary complex `boundaryComplex P` has as faces the
nonempty sets of vertices of `P` contained in a proper face; `faceVertices P H` is the vertex set
of a facet `H`, a facet of the boundary complex. `f_{d-1}(P)` is the number of facets
(`Convex.IsFacet`). A stacking vertex of `P` is a stacking vertex of its boundary complex
(`IsPolytopeStackingVertex`), as in the paper. For `d ≥ 1` the boundary complex is a
combinatorial `(d - 1)`-sphere (TauCeti's `IsCombinatorialSphere`: stellar equivalent, up to
relabeling, to the boundary of a simplex; `TopComb.Polytope.isCombinatorialSphere_boundaryComplex`)
and a closed `(d - 1)`-pseudomanifold with connected links
(`TopComb.Polytope.isClosedPseudomanifold_boundaryComplex`).

**Subdivisions of `∂Δ_d`.** "`∂P` is a subdivision of `∂Δ_d`" is
`IsFaceCarriedSubdivision (boundaryComplex P) (simplexBoundary W) κ`, where `W` is the vertex set
of `Δ_d`: the boundary complex is finite, `κ` sends each face `ρ` of `∂P` to a face `κ ρ` of
`∂Δ_d` and is monotone, and for every face `τ` of `∂Δ_d` the faces `ρ` with `κ ρ' ⊆ τ` for all
`ρ' ⊆ ρ` (`faceCarriedSub`) form a combinatorial `(|τ| - 1)`-ball (TauCeti's
`IsCombinatorialBall`) whose boundary consists of the faces over the facets of `τ`. The carrier of
a face is not determined by the carriers of its vertices, unlike the vertex carriers of
`IsCarriedSubdivision`, where the faces over `τ` are all faces whose vertices are carried by faces
of `τ`. In the subdivision built in the paper's proof of Theorem 4.2 a face can lie over a larger
face of `Δ_d` than its vertices: for the octahedron with vertices `±e₁, ±e₂, ±e₃` with the facet
`{e₁, e₂, e₃}` stacked by a vertex `s`, `σ = {e₁, e₂, s}` and `v = e₁`, the link of `e₁` is the
cycle `e₂, s, e₃, −e₂, −e₃`, which subdivides the boundary of the triangle `{e₂, s, e₃}` with `−e₂`
and `−e₃` over the edge `{e₂, e₃}`. The edge `{e₂, e₃}` of `∂P` lies in the antistar of `e₁`, the
piece over the facet `{e₂, s, e₃}` of `Δ_3`; with vertex carriers it would lie over the edge
`{e₂, e₃}` of `Δ_3`, whose piece would then be a cycle rather than a path. If the carrier of each
face is the union of the carriers of its vertices, a subdivision with face carriers is an
`IsCarriedSubdivision` (`TopComb.Pseudomanifold.IsFaceCarriedSubdivision.isCarriedSubdivision`).

**Stacking.** Stacking a facet `σ` with a new vertex `v` is TauCeti's stellar subdivision
`stellarSubdivision B σ v`. `IsStacked n B` says that `B` arises from the boundary of an
`(n + 1)`-simplex by repeated stacking. The geometric realization `polyhedron B` is the subspace of
TauCeti's realization of `B` (with all singletons added) of the points supported on faces of `B`.

**Rainbow faces.** For colorings `c : Fin (d + 1) → ι → β`, `colorfulColorSets K d c` is the set
of the `(d + 1)`-element sets `{c 0 (v 0), …, c d (v d)}` with `v 0, …, v d` vertices of a common
face of `K`, that is, the color sets exhibited by rainbow faces with respect to `c 0, …, c d`.
The barycentric subdivision `chainSubdivision K` is the complex of nonempty chains of faces of
`K`.

**Realizations and KKM covers.** In Theorem 4.9 the vertex set of `K` is a finite type `ι`, and
`|K|` is the standard realization in `ι → ℝ`, the union of the simplices spanned by the standard
basis vectors of the vertices of the faces of `K`. A KKM cover is a family of subsets `C i` of
`ι → ℝ`, closed there, indexed by the vertices `i` of `∂K` (`C i` for other `i` is not used), whose
union contains `|K|`, and such that the simplex of every face `τ` of `∂K` is covered by the `C i`,
`i ∈ τ`; the intersections `C 0 (π 0) ∩ ⋯ ∩ C d (π d)` are taken within `|K|`.

## Differences from the paper

**Section 2.** The statements of Section 2 assume `k ≥ 1`, as the paper implicitly does. This
convention is confirmed by the author.

**Ham sandwich theorem (Section 2).** `ham_sandwich` assumes `d ≥ 1`, as the paper implicitly does.
This convention is confirmed by the author.

**Lemma 2.3.** The paper states the lemma for `k ≥ 2`, `q ≥ 1` and `(k - 1) q` cuts. `lemma_2_3`
holds for `k ≥ 1`, every `q` and every number of cuts, keeps the distribution order, and in
addition every piece that is empty in the splitting of `[0, 1]` is empty in the splitting of the
necklace. The cyclic and binary conditions of Theorems 2.4 and 2.7 carry over because of this
addition.

**Example 2.5.** The paper gives the necklace `G³R³G³` for three thieves, states that the
reasoning generalizes to every odd number of thieves, and gives `G³R⁴G⁵` for four thieves.
`example_2_5` shows for every `k ≥ 3` that the necklace `GᵏRᵏGᵏ` has no `k`-splitting of size
`2 (k - 1)` with the distribution order `1, 2, …, k, 1, 2, …` (piece `p` to thief `p mod k`),
odd or even `k`; `example_2_5_four` is the paper's necklace for four thieves.

**Definition 2.6.** The condition "any pair of robbers that receive adjacent parts" is read for
two distinct robbers: one robber may receive two adjacent pieces. Adjacent pieces are consecutive
nonempty pieces, as for cyclic splittings. The strings have length `t = ⌈log₂ k⌉`, the `t` with
`2^(t-1) < k ≤ 2^t`; for `k = 1` it is `0`. This reading is confirmed by the author.

**Lemmas 2.8 and 2.9.** The paper states the lemmas for a necklace of black and white beads on
`[0, k]`, a subnecklace `[t, t + b]` being balanced if it contains the fraction `b/k` of each
color. `lemma_2_8` and `lemma_2_9` are stated for every function `F` continuous on `[0, k]` in
place of the cumulative amount of black beads: `[x, x + b]` is balanced if
`F(x + b) − F(x) = (b/k)(F(k) − F(0))` (`IsBalancedWindow`).

**Summary after Example 2.10.** The summary states that binary splittings exist for `k = 4` and
every `q`, and for every `k` and `q ≤ 2`. `binary_splitting_four` and `binary_splitting_of_le_two`
state these with size `(k - 1) q`. This reading is confirmed by the author.

**Theorem 4.1.** The paper describes a triangulation of `P` as a complex that is topologically a
`d`-ball whose boundary subdivides the boundary of `P`. The formalization takes a geometric
triangulation: a finite geometric simplicial complex in `ℝ^d` whose space is `P`. This convention
is confirmed by the author.

**Theorem 4.2.** "`∂P` is a subdivision of `∂Δ_d` where `σ` is a facet of `Δ_d`" is read as a
subdivision with face carriers, described under "Definitions". The vertices of `Δ_d` are the
vertices of `σ` and one further vertex `w` of `P`, as in the proof of Theorem 4.4; the faces over
the facet `σ` of `Δ_d` are the faces of `σ`, and the face over each vertex of `Δ_d` is that vertex.
`theorem_4_2` assumes `d ≥ 1`, as the paper implicitly does. This reading and this convention are
confirmed by the author.

**Theorem 4.4.** The statements assume `d ≥ 2`, as the paper implicitly does (the bound divides by
`d - 1`), and give the bound in `ℚ`; the triangulation is read as for Theorem 4.1. This convention
is confirmed by the author.

**Lemma 4.5.** The statement takes `d = n + 1 ≥ 1` and a `d`-pseudomanifold with boundary
(`IsPseudomanifoldWithBoundary`); the library's version holds for every finite weak
`d`-pseudomanifold. A facewise affine map is given by its values `f v ∈ ℝ^d` at the vertices, and
the points of `|K|` are written in barycentric coordinates: functions `w : ι → ℝ`, nonnegative with
sum one, supported on a face `σ` of `K`, at which `f` takes the value `∑ v ∈ σ, w v • f v`. Zeros
are counted as sets of such points with `Set.ncard`. The paper's non-degeneracy (the zeros of `f`
are isolated and not in `∂K`, and the zeros of `(f₁, …, f_{d-1})` form disjoint embedded paths and
circles) is read as a general position condition (`IsNondegenerate`): `f` has no zero on a face
with at most `d` vertices, and `(f₁, …, f_{d-1})` has no zero on a face with at most `d - 1`
vertices. This reading is confirmed by the author.

**Lemma 4.6.** The statement assumes `d ≥ 1`, as the paper implicitly does. "`∂K` is a
subdivision of `B`" is read as the carried subdivision described under "Definitions"; the
geometric notion of subdivision is not formalized. This convention and this reading are confirmed
by the author.

**Theorem 4.7.** The statements assume `d ≥ 2`, as the paper implicitly does (the bound divides
by `d - 1`); the subdivision is read as for Lemma 4.6. The bound is stated in `ℚ`, and the
number of rainbow facets with pairwise distinct sets of colors is the number of their color sets.
"`B` is not a sphere" is read as: the geometric realization `polyhedron B` is not homeomorphic to
the unit sphere in `ℝ^d` (`theorem_4_7_sphere`). This convention and these readings are confirmed
by the author. The paper states the last two clauses for `d ≥ 4`; `theorem_4_7_stacked` and
`theorem_4_7_sphere` hold for every `d ≥ 2`.

**Theorem 4.8.** The statement assumes `d ≥ 2`, as the paper implicitly does, and the subdivision
is read as for Theorem 4.7. The number `m` of color sets is the cardinality of
`colorfulColorSets K d c`. This convention and this reading are confirmed by the author.

**Theorem 4.9.** The statement assumes `d ≥ 2`, as the paper implicitly does, and that `∂K` is a
`(d - 1)`-pseudomanifold (`IsClosedPseudomanifold`), the hypothesis on `B` of Theorem 4.8, which
the proof applies with `B = ∂K`. The paper writes `m = (f_{d-1}(∂K) - 2) / (d - 1)`; the statement
gives `m ≥ (f_{d-1}(∂K) - 2) / (d - 1)`, in `ℚ`, which is what the proof shows. `|K|` and its KKM
covers are encoded as described under "Definitions". These conventions and this reading are
confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 4.2 for combinatorial spheres | `theorem_4_2_sphere` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| strict bound of Theorem 4.4 without stacking vertices | `theorem_4_4_strict` | [`SimplicialPolytopes.lean`](FairDivisionKKM/SimplicialPolytopes.lean) |
| the two notions of Sperner coloring agree | `isSpernerColoring_iff` | [`Sperner.lean`](FairDivisionKKM/Sperner.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) and
[`papers/1702.07325`](../1702.07325/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from `papers/1702.07325`, `SecretPreferences/FairDivision.lean` and `Rental.lean`:
  `cake_cutting`, `secretive_cake_cutting`, `secretive_roommate`;
  `SecretPreferences/Parity.lean`: `sperner_parity`;
* from the library, `TopComb/MassPartition/Masses.lean`: masses, equipartitions by `k`
  hyperplanes, `massDelta`, the lower bound of Avis and Ramos for masses
  (`ramosBound_le_massDelta`), the bound of Mani-Levitska, Vrećica and Živaljević for masses
  (`massEquipartPropK_mlvz`), `massDelta_zero`, `massDelta_one` and the values of `Δ(j, 2)`
  (`massDelta_two_pow_sub_one`, `massDelta_two_pow`, `massDelta_two_pow_add_one`);
  these rest on `TopComb/MassPartition/TwoHyperplanes.lean` (`delta2_two_pow`,
  `delta2_two_pow_add_one`, `delta2_two_pow_sub_one`, the bounds of Blagojević, Frick, Haase and
  Ziegler for two hyperplanes), `TopComb/Index/Dihedral/` (the `D₄`-equivariant theorems behind
  them), `TopComb/MassPartition/MomentCurve/` (the reference maps and `avis_ramos_measure`) and
  `TopComb/MassPartition/TestMap.lean` (the test map and `exists_orthant_equipartition_mlvz`);
* from the library, `TopComb/MassPartition/OddEquiparting.lean`: the values `Δ(2, 3) = 5` and
  `Δ(4, 3) = 10` of Blagojević, Frick, Haase and Ziegler (`massDelta_two_three`,
  `massDelta_four_three`, `ramosBound_two_three`, `ramosBound_four_three`; Theorem 1.6 of
  arXiv:1509.02959); these rest on the counts of equiparting matrices
  (`TopComb/Combinatorics/GrayCode{,Count,Enum,Table,Values}.lean`), the reference maps for `k`
  hyperplanes (`TopComb/MassPartition/MomentCurve/ReferenceK*.lean`) and the degree argument for
  maps equivariant under the hyperoctahedral group (`TopComb/Index/Hyperoctahedral/`);
* from the library, `TopComb/FairDivision/Sperner.lean` and `Pseudomanifold.lean`: Sperner
  labelings, `sperner` and `odd_ncard_fullyLabeled`;
* from the library, `TopComb/Necklace/Splitting.lean` and `TopComb/Necklace/Alon.lean`: cut
  sequences of `[0, 1]`, class increments and Alon's theorem for continuous measures
  (`TopComb.Necklace.IsCutSeq`, `TopComb.Necklace.classIncr`, `TopComb.Necklace.splits`);
* from the library, `TopComb/Necklace/Beads.lean` and `TopComb/Necklace/BeadRounding.lean`:
  necklaces, discrete splittings and the bead measures with their basic facts, exported under
  their names in `FairDivisionKKM` by `Necklace/Defs.lean` and `Necklace/Rounding.lean`, and the
  proofs of Lemma 2.3 and Theorem 2.1 (`TopComb.Necklace.exists_isSplitting_of_classIncr`,
  `TopComb.Necklace.exists_isSplitting`), which `lemma_2_3` and `theorem_2_1` apply;
* from the library, `TopComb/MassPartition/TwoHyperplanes.lean` and
  `TopComb/MassPartition/MomentCurve/AvisRamos.lean`: equipartitions by two hyperplanes
  (`TopComb.MassPartition.equipartProp_two_pow`), the thickened arcs of the moment curve and the
  limit of equipartitions (`TopComb.MassPartition.arcMeasure`,
  `TopComb.MassPartition.tendsto_cond_ball_orthant`, `TopComb.MassPartition.hypPoly`);
* from the library, `TopComb/FairDivision/KKM.lean`: the KKM and dual KKM covers, the strong
  colorful KKM theorems and Gale's colorful KKM theorem; `TopComb/FairDivision/Bapat.lean`:
  Bapat's theorem and count (`exists_colorful_facet`, `factorial_le_ncard_colorful`), which
  Theorem 3.5 and its count apply directly, proved through the oriented count (see the README of
  [`papers/1702.07325`](../1702.07325/README.md), "Beyond the paper");
* from the library, `TopComb/Polytope/Sperner.lean`: the polytopal Sperner lemma
  `polytopal_sperner`, with the surjectivity of face-respecting maps of a convex body
  (`surjOn_of_le_supporting`); it rests on the pebble families of `TopComb/Polytope/Pebbles.lean`
  (`exists_pebbles`), on the vertex interpolation of `TopComb/FairDivision/Interpolation.lean`, on
  PaperLib's polytopes and faces and on TauCeti's Brouwer fixed point theorem;
* from the library, `TopComb/Combinatorics/Pseudomanifold/`: pseudomanifolds with connected
  links, carried subdivisions and Sperner colorings (`Basic.lean`, `Carried.lean`, with Lemma 4.6
  as `exists_rainbowFacet_superset`), Lemma 4.3 and stacking (`Stacking.lean`,
  `exists_degree_eq_of_facets`) and Theorem 4.7 (`Rainbow.lean`,
  `numFacets_le_of_carriedSubdivision`), Theorem 4.8 (`Barycentric.lean`,
  `numFacets_le_colorful`), Theorem 4.9 (`KKM.lean`, `numFacets_le_kkm`) and Lemma 4.5
  (`PathFollowing.lean`, `even_ncard_zeroSet_add_ncard_posBoundarySet`); these use the
  vendored PaperLib pseudomanifolds and Sperner parity (see
  [`lib/README.md`](../../lib/README.md), "Vendored code");
* from the library, for Theorems 4.2 and 4.4: combinatorial spheres as closed pseudomanifolds
  with connected links (`TopComb/Combinatorics/Pseudomanifold/Sphere.lean`), subdivisions with
  face carriers and the subdivision of the boundary of a simplex by a combinatorial sphere
  (`Subdivision.lean`, `exists_isFaceCarriedSubdivision_simplexBoundary`), triangulations of
  convex sets and boundary complexes of simplicial polytopes (`TopComb/Polytope/Triangulation.lean`,
  `BoundaryComplex.lean`, `isCarriedSubdivision_boundaryComplex`), the boundary complex as a
  combinatorial sphere (`BoundarySphere.lean`, `isCombinatorialSphere_boundaryComplex`,
  `exists_isFaceCarriedSubdivision_boundaryComplex`) and the rainbow facet bounds
  (`RainbowFacets.lean`, `numFacets_le_rainbowColorSets`); these use the vendored PaperLib
  theorem of Bruggesser and Mani (`isCombinatorialSphere_faceOrderComplex_polytopeProperFaces`),
  biased derived subdivisions, links of combinatorial spheres and Newman's theorem
  (`IsCombinatorialSphere.isCombinatorialBall_eraseFacets`);
* from TauCeti, stellar subdivisions, combinatorial spheres and
  `IsCombinatorialSphere.nonempty_homeomorph_sphere`.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. The packages it requires have their own checks
(`../1702.07325/scripts/verify.sh`, `../../lib/scripts/verify.sh`). The script also replays the
library modules imported by Section 2
(`TopComb/Necklace/{Splitting,Alon,Beads,BeadRounding}.lean`); the library modules behind
Theorem 2.2: `TopComb/MassPartition/{Masses,TestMap,TwoHyperplanes}.lean`,
`TopComb/MassPartition/MomentCurve/`, `TopComb/Index/Dihedral/` and
`TopComb/Obstruction/DegreeCalculus.lean`, and for `k = 3` the further library modules of
arXiv:1509.02959 (`TopComb/Combinatorics/GrayCode{,Count,Enum,Table,Values}.lean`,
`TopComb/Index/Hyperoctahedral/` but `TargetSigns.lean`, and
`TopComb/MassPartition/OddEquiparting.lean`; its reference maps are in `MomentCurve/`); the library
modules behind Theorem 4.1: `TopComb/Polytope/{Pebbles,Sperner}.lean` and
`TopComb/FairDivision/Interpolation.lean`; the library modules
`TopComb/Combinatorics/Pseudomanifold/*.lean` that the other results of Section 4 use; and the
modules behind Theorems 4.2 and 4.4:
`TopComb/Polytope/{Triangulation,BoundaryComplex,BoundarySphere,RainbowFacets}.lean` and the
vendored PaperLib modules on combinatorial spheres they import.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
FairDivisionKKM/Necklace/Defs.lean          cyclic and binary splittings; necklaces and
                                            splittings from the library
FairDivisionKKM/Necklace/Rounding.lean      Lemma 2.3 (proof in the library)
FairDivisionKKM/Necklace/Alon.lean          Theorem 2.1
FairDivisionKKM/Necklace/Balanced.lean      Lemmas 2.8 and 2.9
FairDivisionKKM/Necklace/Pieces.lean        splittings of intervals as lists of pieces
FairDivisionKKM/Necklace/Binary.lean        Theorem 2.7
FairDivisionKKM/Necklace/Gray.lean          binary splittings for q ≤ 2
FairDivisionKKM/Necklace/Examples.lean      Examples 2.5 and 2.10, Conjecture 2.11
FairDivisionKKM/Necklace/CyclicPieces.lean  pieces between the roots of two polynomials
FairDivisionKKM/Necklace/Cyclic.lean        Theorem 2.4, binary splittings for k = 4
FairDivisionKKM/Equipartition.lean          the ham sandwich theorem, Avis–Ramos, Theorem 2.2
FairDivisionKKM/Sperner.lean                Lemma 3.1 and Theorem 3.2
FairDivisionKKM/Results.lean                the results of Section 3 proved elsewhere
FairDivisionKKM/Polytopal.lean              Theorem 4.1
FairDivisionKKM/RainbowFacets.lean          Lemmas 4.3 and 4.6 and Theorems 4.7 and 4.8
FairDivisionKKM/PathFollowing.lean          Lemma 4.5
FairDivisionKKM/PseudomanifoldKKM.lean      Theorem 4.9
FairDivisionKKM/SimplicialPolytopes.lean    Theorems 4.2 and 4.4 and the remarks on rainbow facets
Audit.lean                                  statements and axiom checks
scripts/verify.sh                           verification of this package
verification.log                            output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
