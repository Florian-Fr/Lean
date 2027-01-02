# A counterexample to the strong Hanani–Tutte theorem in orientable genus three

**An explicit graph `K` of orientable genus four has an independently even drawing on the closed
orientable surface of genus three, so the strong Hanani–Tutte theorem fails in genus three. This
improves the genus-four counterexample of Fulek and Kynčl
([arXiv:1709.00508](https://arxiv.org/abs/1709.00508)).**

This package contains new results. They have not been published in a journal or on the arXiv.

A drawing of a graph on a surface is *independently even* if every two edges without a common
endpoint cross an even number of times. The Hanani–Tutte theorem (H. Hanani, Fund. Math. 23
(1934); W. T. Tutte, J. Combin. Theory 8 (1970)) states that a graph with an independently even
drawing in the plane is planar. On the closed orientable surface `M_g` of genus `g`, the *strong
Hanani–Tutte theorem* asserts that every graph with an independently even drawing on `M_g` embeds
in `M_g`; equivalently, the genus `g(G)` and the `Z_2`-genus `g_0(G)` of every graph agree, as
conjectured by M. Schaefer and D. Štefankovič (*Block additivity of Z_2-embeddings*, Graph Drawing
2013). R. Fulek, M. J. Pelsmajer and M. Schaefer proved the strong theorem on the torus
([arXiv:2009.01683](https://arxiv.org/abs/2009.01683)). R. Fulek and J. Kynčl (*Counterexample to
an extension of the Hanani–Tutte theorem on the surface of genus 4*, Combinatorica 39 (2019),
[arXiv:1709.00508](https://arxiv.org/abs/1709.00508)) found a graph of genus 5 with an
independently even drawing on `M_4`; adding disjoint copies of `K_5` gives counterexamples on
`M_g` for every `g ≥ 4`, and disjoint copies of their graph give graphs of genus `5k` and
`Z_2`-genus at most `4k` (their Corollary 12). G. Tóth
([arXiv:2509.14074](https://arxiv.org/abs/2509.14074), Problem 3) asks on which other surfaces
the strong theorem holds; among orientable surfaces, genera two and three remained open.

The results are numbered as in the manuscript
([manuscript and formalization](https://topcomb.org/new-results/hanani-tutte-genus-three/)).
The graph `K` is the `1001 × 1001` square grid `{0, …, 1000}²` with the sixteen horizontal edges
`{(100, j), (101, j)}` and `{(899, j), (900, j)}`, `480 ≤ j ≤ 487`, removed, and three new
vertices `U_0, U_1, U_2`, where `U_i` is joined to the four ports `(101, 486 - i)`,
`(101, 483 - i)`, `(899, 481 + i)` and `(899, 484 + i)`. It has 1,002,004 vertices and
2,001,996 edges.

**Theorem 1.** `K` has genus `g(K) = 4` and `Z_2`-genus `g_0(K) ≤ 3`: it has an independently
even drawing on `M_3` and does not embed in `M_3`.

**Corollary 2.** For every positive integer `k` there is a graph of genus `4k` and `Z_2`-genus
at most `3k`.

By the disjoint-union argument of Fulek and Kynčl, Theorem 1 gives counterexamples on `M_g` for
every `g ≥ 3`, so the orientable surface of genus two is the only one on which the question is
open, and Corollary 2 improves the ratio `5/4` of Fulek and Kynčl to `4/3`.

All results below are proved without `sorry` and depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Theorem 1 and Corollary 2 are proved in full, with no cited
input (`Embedding.HananiTutteMain_unconditional`, `Embedding.Corollary2_unconditional`). The
correspondence between topological embeddings and rotation systems, `HeffterEdmondsYoungs`,
which earlier versions of the package cited, is proved (`Embedding.heffterEdmondsYoungs`). The
earlier conditional forms `HananiTutteMain` and `Corollary.Corollary2` are kept; they take
`HeffterEdmondsYoungs`, and for Corollary 2 also the additivity statement
`Corollary.BattleHararyKodamaYoungs`, as explicit hypotheses. `BattleHararyKodamaYoungs` is a
stated proposition that is not proved and is not used by any unconditional result (see
[The formerly cited inputs](#the-formerly-cited-inputs)). The Lean code is in
[`HananiTutteGenusThree`](HananiTutteGenusThree). Names are in `HananiTutteGenusThree`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| **Theorem 1, all five parts, without cited input** | `Embedding.HananiTutteMain_unconditional` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| (5) the topological genus of `K` is four | `Embedding.K_topologicalGenus_eq_four` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| (5), lower bound: `K` does not embed in `M_g` for `g ≤ 3` | `Embedding.K_embeds_genus_ge_four` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| **Corollary 2, all six parts, for every `k ≥ 1`, without cited input** | `Embedding.Corollary2_unconditional` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| Corollary 2 (vi): the topological genus of `K_k` is `4k` | `Embedding.KkTopologicalGenus_eq` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| The correspondence between topological embeddings and rotation systems (formerly cited) | `Embedding.heffterEdmondsYoungs` | [`EmbeddingMain.lean`](HananiTutteGenusThree/EmbeddingMain.lean) |
| Its form for graphs with `c` colour classes, used for `K_k` | `Embedding.embeddingRotationPrinciple` | [`EmbeddingApprox.lean`](HananiTutteGenusThree/EmbeddingApprox.lean) |
| Theorem 1, earlier form: parts (1) to (4) below, and (5) conditional on `HeffterEdmondsYoungs` | `HananiTutteMain` | [`HananiTutteMain.lean`](HananiTutteGenusThree/HananiTutteMain.lean) |
| (1) every rotation system of `K` has genus at least four, and one has genus exactly four | `KRotationGenus_eq_four` | [`HananiTutteMain.lean`](HananiTutteGenusThree/HananiTutteMain.lean) |
| (1), lower bound: every rotation system of `K` has Euler characteristic at most `-6` | `Grid.gridRotation_eulerChar_le` | [`LowerBound.lean`](HananiTutteGenusThree/LowerBound.lean) |
| (1), upper bound: an explicit rotation system of `K` of genus four | `Upper.kRotation_genus_four` | [`UpperMain.lean`](HananiTutteGenusThree/UpperMain.lean) |
| (2) an embedding of `K` in `M_4` by arcs | `Upper.K_embedding_genus_four` | [`UpperMain.lean`](HananiTutteGenusThree/UpperMain.lean) |
| (3) the topological realization of `K` embeds in `M_4` | `Upper.K_embedsInOrientable_four` | [`UpperEmbeds.lean`](HananiTutteGenusThree/UpperEmbeds.lean) |
| (4) a proper independently even drawing of `K` on `M_3`, so `g_0(K) ≤ 3` | `Upper.K_proper_independentlyEven_genus_three` | [`UpperProper.lean`](HananiTutteGenusThree/UpperProper.lean) |
| (5), conditional form: with `HeffterEdmondsYoungs` as a hypothesis, the topological genus of `K` is four | `K_topologicalGenus_eq_four` | [`HananiTutteMain.lean`](HananiTutteGenusThree/HananiTutteMain.lean) |
| (5), lower bound, conditional form: with `HeffterEdmondsYoungs` as a hypothesis | `Grid.K_embeds_genus_ge_four` | [`LowerGenus.lean`](HananiTutteGenusThree/LowerGenus.lean) |
| Corollary 2, earlier form: parts (i) to (v) below, and (vi) conditional on two propositions | `Corollary.Corollary2` | [`Corollary2.lean`](HananiTutteGenusThree/Corollary2.lean) |
| Corollary 2 (i): every rotation system of `K_k` has genus at least `4k`, and one has genus exactly `4k` | `Corollary.KkRotationGenus_eq` | [`CorollaryRotationGenus.lean`](HananiTutteGenusThree/CorollaryRotationGenus.lean) |
| Corollary 2 (ii): an embedding of `K_k` in `M_{4k}` by arcs | `CorollaryDrawing.KUnion_embedding` | [`CorollaryDrawingMain.lean`](HananiTutteGenusThree/CorollaryDrawingMain.lean) |
| Corollary 2 (iii): the topological realization of `K_k` embeds in `M_{4k}` | `Corollary.kk_embedsInOrientable` | [`Corollary2.lean`](HananiTutteGenusThree/Corollary2.lean) |
| Corollary 2 (iv): a proper independently even drawing of `K_k` on `M_{3k}` | `CorollaryDrawing.KUnion_proper_independentlyEven` | [`CorollaryDrawingMain.lean`](HananiTutteGenusThree/CorollaryDrawingMain.lean) |
| Corollary 2 (v): `g_0(K_k) ≤ 3k` | `Corollary.KkZ2Genus_le` | [`Corollary2.lean`](HananiTutteGenusThree/Corollary2.lean) |
| Corollary 2 (vi), conditional form: with `HeffterEdmondsYoungs` and `BattleHararyKodamaYoungs` as hypotheses | `Corollary.KkTopologicalGenus_eq` | [`Corollary2.lean`](HananiTutteGenusThree/Corollary2.lean) |
| Lemma 8, the gluing: the genus of the glued rotation system is exact | `Upper.glued_surface_exact` | [`UpperExact.lean`](HananiTutteGenusThree/UpperExact.lean) |
| Lemma 8, the surface of the drawing on `M_3` | `Upper.gadgetSurface_genus_three` | [`UpperMain.lean`](HananiTutteGenusThree/UpperMain.lean) |
| Lemma 14, in the form of a reduction to a comb certificate | `Grid.combExtraction_nonempty` | [`LowerBound.lean`](HananiTutteGenusThree/LowerBound.lean) |

The unconditional theorems in the namespace `Embedding` have the same short names as some
conditional ones: `Embedding.K_topologicalGenus_eq_four` and `Embedding.KkTopologicalGenus_eq`
are unconditional, while `K_topologicalGenus_eq_four` and `Corollary.KkTopologicalGenus_eq` take
the propositions as hypotheses.

The definitions in the statements are `KVertex`, `KEdge`, `Removed`, `Dart`, `ends`, `port`,
`tail` and `rev` in [`GridGraph.lean`](HananiTutteGenusThree/GridGraph.lean) (namespace `Grid`);
`HasRotationOfGenusLE`, `rotationGenus`, `KRotationGenus`, `graphComplex`, `OrientableSurface`,
`EmbedsInOrientable`, `topologicalGenus` and `HeffterEdmondsYoungs` in
[`LowerGenus.lean`](HananiTutteGenusThree/LowerGenus.lean) (namespace `Grid`); `RibbonData` and
its capped surface in [`RibbonRealization.lean`](HananiTutteGenusThree/RibbonRealization.lean)
(namespace `Ribbon`); `KDrawing`, `KIndependent`, `KDrawing.IsEmbedding` and
`KDrawing.IndependentlyEven` in [`UpperDrawing.lean`](HananiTutteGenusThree/UpperDrawing.lean);
`TransversalAt` and `KDrawing.IsProper` in
[`UpperTransversal.lean`](HananiTutteGenusThree/UpperTransversal.lean); and `kRotation` in
[`UpperStars.lean`](HananiTutteGenusThree/UpperStars.lean) (namespace `Upper`). From the library
they use `TopComb.TriangulatedSurfaces.WordSpace` in
[`WordSpace.lean`](../../lib/TopComb/TriangulatedSurfaces/WordSpace.lean),
`TopComb.TriangulatedSurfaces.SurfaceType.word` in
[`NormalForm.lean`](../../lib/TopComb/TriangulatedSurfaces/NormalForm.lean), and
`TopComb.Nerve.Poly` and `TopComb.Nerve.generated` from `TopComb.Nerve`.

For Corollary 2 the graph `K_k` is the disjoint union of `k` copies of `K`: its vertices, edges
and darts are `Fin k × KVertex`, `Fin k × KEdge` and `Fin k × Dart`, with tails, reversal, edges
and ends taken copy by copy (`KkVertex`, `KkEdge`, `KkDart`, `kkTail`, `kkRev`, `kkEdge`,
`kkEnds`). `KkDrawing`, `KkIndependent`, `KkDrawing.IsEmbedding`, `KkDrawing.IndependentlyEven`
and `KkDrawing.IsProper` are the definitions for `K` word for word, with `ends` replaced by
`kkEnds` ([`CorollaryDefs.lean`](HananiTutteGenusThree/CorollaryDefs.lean)). The genera are
`HasRotationOfGenusLEWith` and `KkRotationGenus`
([`CorollaryRotationGenus.lean`](HananiTutteGenusThree/CorollaryRotationGenus.lean)),
`KkTopologicalGenus` and `BattleHararyKodamaYoungs`
([`CorollaryTopological.lean`](HananiTutteGenusThree/CorollaryTopological.lean)) and
`KkZ2Genus` ([`Corollary2.lean`](HananiTutteGenusThree/Corollary2.lean)), all in the namespace
`Corollary`. `EmbeddingRotationPrinciple` is defined in
[`EmbeddingReduction.lean`](HananiTutteGenusThree/EmbeddingReduction.lean) (namespace
`Embedding`).

## The formerly cited inputs

`Grid.HeffterEdmondsYoungs` is the correspondence between topological embeddings and rotation
systems, stated as follows. Let a finite nonempty connected loopless multigraph be given by darts
`D`, vertices `V` and edges `E`, with an involutive reversal `rev` on `D`, an initial vertex
`vertex d` and an edge `edge d` of every dart, such that `vertex (rev d) ≠ vertex d`, the darts
of the edge of `d` are exactly `d` and `rev d`, every edge has a dart, and every vertex is the
initial vertex of at least two darts. If the topological realization of the graph (the geometric
realization of its barycentric subdivision) has a continuous injective map into `M_g`, then the
graph has a rotation system whose capped ribbon surface has Euler characteristic at least
`2 - 2g`. Its proof combines the taming of topological embeddings of graphs in surfaces
(D. B. A. Epstein, Acta Math. 115 (1966)), the reduction to cellular embeddings in a surface of no
larger genus (J. W. T. Youngs, J. Math. Mech. 12 (1963)), and the rotation principle of Heffter
and Edmonds (see B. Mohar and C. Thomassen, *Graphs on Surfaces*, 2001, Chapter 3). It is
**proved** in Lean (`Embedding.heffterEdmondsYoungs`), by a different route that avoids taming and
cellular embeddings. The converse direction, from rotation systems to embedded graphs in actual
surfaces, is also proved (`RibbonRealization`, `Upper.kRotation_genus_four`).

The proof establishes a more general statement, `Embedding.EmbeddingRotationPrinciple`: the same
hypotheses without connectivity, together with a surjective colouring `κ : V → Fin c` of the
vertices that is constant along edges, give a rotation system whose capped ribbon surface has
Euler characteristic at least `2c - 2g`. With `c = 1` this is `HeffterEdmondsYoungs`; for `K_k`,
coloured by the copy, it gives `g ≥ 4k` for every embedding of `K_k` in `M_g`. The proof runs as
follows.

* `M_g` has a connected, coherently oriented triangulation with Euler characteristic `2 - 2g`,
  built from a dipole with two faces; its iterated barycentric subdivisions keep these
  properties (`EmbeddingDipole`, `EmbeddingSubdivision`).
* An embedding of the graph is pulled back to the triangulation. The graph is covered by disjoint
  connected compact pieces, one half-star for every vertex and one middle segment for every
  edge. A fine iterated subdivision, given by the Lebesgue-number lemma
  `exists_iteratedSubdivision_star_subset` of the library, ensures that an open star of a vertex
  that meets two pieces meets only pieces that intersect each other, that is, the piece of a
  vertex and the piece of an incident edge. The vertices whose open stars meet a piece form a
  connected set (`EmbeddingApprox`).
* The branch sets exhibit the graph as a minor of the 1-skeleton of the subdivision: spanning
  forests in the branch sets are contracted and the other edges deleted (`EmbeddingStarData`,
  `EmbeddingModel`).
* The rotation system of the triangulation, with Euler characteristic `2 - 2g`, is carried along
  the deletions and contractions. The quantity `2 · (number of colours) − χ` never increases, by
  a count of the cycles of the face permutation under transpositions (`EmbeddingFaces`,
  `EmbeddingStates`, `EmbeddingSurface`, `EmbeddingMinor`, `EmbeddingRibbon`). At the end the
  rotation system of the graph has the required Euler characteristic (`EmbeddingReduction`,
  `EmbeddingMain`).

The 12 modules `Embedding*` have 4,353 lines. Besides Mathlib, TauCeti and the modules already
used, they need the library module `TopComb.TransformationGroups.ExercisesIEquivariantApproximation`
([`ExercisesIEquivariantApproximation.lean`](../../lib/TopComb/TransformationGroups/ExercisesIEquivariantApproximation.lean)),
for `exists_iteratedSubdivision_star_subset` and the homeomorphism of iterated subdivisions.

`Corollary.BattleHararyKodamaYoungs` is the additivity of the genus over disjoint unions, stated
as follows. Let a finite index type `ι` be given and, for every `i : ι`, a graph with a finite
type of darts `D i`, vertices `V i` and edges `E i`, an initial vertex `vertex i d` and an edge
`edge i d` of every dart (no connectivity or looplessness is assumed). If the topological
realization of the disjoint union (darts `Σ i, D i`, vertices `Σ i, V i`, edges `Σ i, E i`) has a
continuous injective map into `M_g`, then the sum over `i` of the topological genera
`topologicalGenus (vertex i) (edge i)` is at most `g`. It follows from the theorem of J. Battle,
F. Harary, Y. Kodama and J. W. T. Youngs (*Additivity of the genus of a graph*, Bull. Amer. Math.
Soc. 68 (1962) 565–568) that the genus of a graph is the sum of the genera of its blocks, since
the blocks of a disjoint union are the blocks of its pieces, together with the taming theorem of
Epstein cited above. It is **not proved** in Lean, and it is **no longer used** by any
unconditional result: the lower bound `g(K_k) ≥ 4k` follows from the colour form of the
principle above. It remains only as a hypothesis of the earlier conditional form of
Corollary 2 (`Corollary.Corollary2`, part (vi), and `Corollary.KkTopologicalGenus_eq`). In full
generality (arbitrary finite graphs, upper bounds on topological genera) it would also need the
realization of rotation systems of arbitrary graphs as topological embeddings.

## Idea of the proof

The gadget is a multigraph `H` with vertices `U_0, U_1, U_2, P, Q` and twelve edges, two from each
`U_i` to `P` and two to `Q`. It has a drawing on `M_2` in which all pairs of edges at `P` and all
pairs at `Q` cross evenly, although every embedding with the same rotations at `P` and `Q` has
genus at least three (Lemmas 5 and 6). Replacing `P` and `Q` by an annulus carrying the grid costs
one handle, so the drawing of `H` becomes a drawing of `K` on `M_3` (Lemma 8). In Lean the
gluing is carried out for the rotation system of an explicit planarization of the drawing of `H`
with 301 crossing vertices; the edges are piecewise linear arcs in the triangulated glued surface,
and a chart of the star of every crossing vertex onto an open square shows that the crossings
are transversal.

For the lower bound, a count of the faces of length four in a rotation system of `K` of genus at
most three gives a block of `9 × 9` grid squares that are all faces. Inside the block the
rotations of the grid vertices are the compass rotations, and paths through the grid connect the
ports to two combs in the block. Deleting edges and suppressing vertices of degree two, which does
not increase the genus, gives a rotation system of a graph with 19 branch vertices and 28 edges,
and a finite certificate checked by `decide` shows that every such rotation system has genus at
least four. The passage from topological embeddings to rotation systems is the minor argument
described in [The formerly cited inputs](#the-formerly-cited-inputs).

## Not formalized

* Lemma 4, the criterion for drawings with prescribed rotations and crossing parities; the formal
  drawings do not use it.
* The gadget lemma (Lemma 5) in its exact form. Its finite computations are proved
  (`Certificate.ribbon_rank`, `Certificate.drawing_rank`), and its drawing assertion is proved
  with common points in place of transversal crossings
  (`Planarization.genusTwoIndependentlyEvenGadget_finite`,
  `Planarization.genusTwoGadgetEvenAwayFromTerminals_finite`). Transversality is proved for the
  glued drawing of `K` in part (4).
* The additivity statement `Corollary.BattleHararyKodamaYoungs` for arbitrary finite graphs. It
  is stated but not proved, and no unconditional result uses it.

## Notes on the statements

* The genus in part (1) is `KRotationGenus`, the least `g` such that `K` has a rotation system
  (`RibbonData` with the darts, reversal, initial vertices and edges of `K`) whose capped ribbon
  surface, a triangulated closed surface, has Euler characteristic at least `2 - 2g`. It is a
  value in `ℕ∞`.
* `M_g` is `WordSpace (SurfaceType.orientable g).word`, the quotient of a polygon by the
  normal-form word `a_1 b_1 a_1⁻¹ b_1⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹` (for `g = 0` the word `a a⁻¹`).
* A drawing (`KDrawing`) has injective vertex points and, for every edge, a closed embedding of
  the unit interval from the point of its first end to the point of its second end that passes
  through no other vertex point. `IsEmbedding` says that two distinct arcs meet exactly in the
  points of their common ends. `IsProper` says that two distinct arcs meet in finitely many
  points, each the point of a common end or a transversal crossing (`TransversalAt`: a
  neighborhood homeomorphic to the open square, with the point at the center and the two arcs
  on the two axes) through which no third arc passes. `IndependentlyEven` says that two edges
  without a common end meet in a finite set of even cardinality. On its own it counts common
  points and has no content; together with `IsProper` it is the independently even property.
  `Upper.K_independentlyEven_genus_three` is this weaker statement without `IsProper` and is
  superseded by part (4).
* The topological genus (`topologicalGenus`) is the least `g` for which the geometric
  realization of the barycentric subdivision of `K` (`graphComplex`) has a continuous injective
  map into `M_g` (`EmbedsInOrientable`).
* The lower bound follows Lemmas 9 to 13 of the manuscript up to the choice of the block, the
  compass rotations and the paths (`Grid.GridRotation.exists_all_facial_block`,
  `Grid.GridRotation.all_compass_consistent`). It then uses the comb certificate
  (`Comb.comb_cost_bound`) instead of the contraction to the graph `H⁺` of Lemma 7. Lemma 7 for
  rotation systems is also proved (`Anchor.anchor_actual_genus_bound`) but not used.
* `K_k` has `k` connected components, so a rotation system of `K_k` has a capped ribbon surface
  with `k` components, and its genus is the sum of their genera, the genus of their connected
  sum. Accordingly `KkRotationGenus k` is the least `g` such that `K_k` has a rotation system
  whose capped ribbon surface has Euler characteristic at least `2k - 2g`
  (`HasRotationOfGenusLEWith k`). Part (i) shows that this genus splits over the copies
  (`Corollary.kkRotation_split`) and is attained by `k` copies of `kRotation`.
* For parts (ii) and (iv), `k` copies of the rotation system `kRotation` of genus four, or of the
  glued rotation system of genus three that carries the drawing of part (4), are joined in a
  cycle by `k` bridge edges, which are not edges of `K_k`. The capped ribbon surface of the
  bridged rotation system has Euler characteristic `k χ - 2(k - 1)` and is connected, so it is
  `M_{4k}` or `M_{3k}` by TopComb's classification of surfaces (`CorollaryDrawingRibbon`). The
  arcs of `K` are copied into every copy; arcs of different copies are disjoint, and within one
  copy the common points and the transversal crossings are those of the drawing of `K`.
* `KkZ2Genus k` is the least `g` such that `K_k` has a drawing on `M_g` that is both proper and
  independently even; `KkTopologicalGenus k` is `topologicalGenus` for `K_k`, the least `g` such
  that the realization of `K_k` embeds in the connected surface `M_g`, as in the manuscript.
* Remark. Parts (i), (v) and (vi) give graphs whose genus and `Z_2`-genus have ratio at least
  `4k / 3k = 4/3`, which improves the ratio `5/4` of Fulek and Kynčl; this ratio is not a
  separate Lean statement.

## Verification

`scripts/verify.sh` builds the package with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the 122 modules of
[`HananiTutteGenusThree`](HananiTutteGenusThree) through Lean's kernel. The modules
`HananiTutteGenusThree/*Audit.lean` are part of the build and check the statements and axioms of
intermediate results. The finite computations are checked by the kernel with `decide`, not with
`native_decide`. The package requires the library [`lib/`](../../lib/README.md) by path, with Lean
`v4.36.0`, Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions
pinned there; the library is checked by `../../lib/scripts/verify.sh`.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
