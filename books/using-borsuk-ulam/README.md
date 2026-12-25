# Using the Borsuk–Ulam Theorem

> J. Matoušek, *Using the Borsuk–Ulam Theorem. Lectures on Topological Methods in Combinatorics
> and Geometry*, written in cooperation with A. Björner and G. M. Ziegler, Universitext, Springer,
> 2003; corrected 2nd printing 2008, ISBN 978-3-540-00362-5.

The numbered results of Chapters 1–6 of the book, stated in the book's form and named by its
numbering (`theorem_5_9_4` is Theorem 5.9.4); the proofs are in the shared library. All 69
numbered results are formalized. Corollary 3.1.3 is stated with a general-position hypothesis that
differs from the printed one, and Proposition 4.2.4 for compact sets, as explained under
"Differences from the book". Page numbers are those of the 2008 printing.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`UsingBorsukUlam`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

### Chapter 1

Chapter 1: 8 of 8 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Lemma 1.3.2, tests for affine independence | `lemma_1_3_2` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Lemma 1.3.6, faces of a simplex | `lemma_1_3_6` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Proposition 1.5.4, affine extensions of simplicial maps | `proposition_1_5_4` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Theorem 1.6.1, geometric realization in `ℝ^{2d+1}` | `theorem_1_6_1` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Lemma 1.6.2 | `lemma_1_6_2` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Lemma 1.6.4, hyperplanes and the moment curve | `lemma_1_6_4` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Proposition 1.7.3 | `proposition_1_7_3` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |
| Corollary 1.7.4 | `corollary_1_7_4` | [`Chapter1.lean`](UsingBorsukUlam/Chapter1.lean) |

### Chapter 2

Chapter 2: 4 of 4 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 2.1.1, Borsuk–Ulam theorem | `theorem_2_1_1`, `theorem_2_1_1_bu1a`, `theorem_2_1_1_bu1b`, `theorem_2_1_1_bu2a`, `theorem_2_1_1_bu2b`, `theorem_2_1_1_lsc`, `theorem_2_1_1_lso` | [`Chapter2.lean`](UsingBorsukUlam/Chapter2.lean) |
| Theorem 2.3.1, Tucker's lemma | `theorem_2_3_1` | [`Tucker.lean`](UsingBorsukUlam/Tucker.lean) |
| Theorem 2.3.2, Tucker's lemma, simplicial form | `theorem_2_3_2` | [`Tucker.lean`](UsingBorsukUlam/Tucker.lean) |
| Proposition 2.4.1, the mod-2 degree of simplicial maps | `proposition_2_4_1`, `proposition_2_4_1_i`, `proposition_2_4_1_ii`, `proposition_2_4_1_iii` | [`Degree.lean`](UsingBorsukUlam/Degree.lean) |

### Chapter 3

Chapter 3: 11 of 11 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 3.1.1, ham sandwich for measures | `theorem_3_1_1` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.1.2, ham sandwich for point sets | `theorem_3_1_2` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Corollary 3.1.3, ham sandwich in general position | `corollary_3_1_3` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.2.1, Akiyama–Alon | `theorem_3_2_1` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.2.2, necklace theorem | `theorem_3_2_2` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.2.3, Hobby–Rice theorem | `theorem_3_2_3` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.3.2, Lovász–Kneser theorem | `theorem_3_3_2` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.4.1, Dol'nikov's theorem | `theorem_3_4_1` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Proposition 3.4.2, common hyperplane transversal | `proposition_3_4_2` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Lemma 3.5.1, Gale's lemma | `lemma_3_5_1` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |
| Theorem 3.5.3, Schrijver's theorem | `theorem_3_5_3` | [`Chapter3.lean`](UsingBorsukUlam/Chapter3.lean) |

### Chapter 4

Chapter 4: 8 of 8 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Proposition 4.1.5, contracting a contractible subcomplex | `proposition_4_1_5` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Lemma 4.1.7, homotopy extension | `lemma_4_1_7` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Proposition 4.2.4, geometric join | `proposition_4_2_4` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Theorem 4.3.2, connectivity of spheres | `theorem_4_3_2` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Theorem 4.4.1, Hurewicz | `theorem_4_4_1` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Proposition 4.4.2, skeleta and connectivity | `proposition_4_4_2` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Proposition 4.4.3, connectivity of joins (CW, triangulable) | `proposition_4_4_3_cw`, `proposition_4_4_3_triangulable` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Proposition 4.4.3, finite simplicial complexes and the simplicial join | `proposition_4_4_3` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |
| Theorem 4.4.4, nerve theorem | `theorem_4_4_4` | [`Chapter4.lean`](UsingBorsukUlam/Chapter4.lean) |

### Chapter 5

Chapter 5: 20 of 20 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Theorem 5.1.1, van Kampen–Flores theorem | `theorem_5_1_1` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Theorem 5.1.2, topological Radon theorem | `theorem_5_1_2` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Theorem 5.1.3, Radon's theorem | `theorem_5_1_3` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(i) | `proposition_5_3_2_i`, `proposition_5_3_2_i_not` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(ii) | `proposition_5_3_2_ii` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(iii) | `proposition_5_3_2_iii`, `proposition_5_3_2_iii_simplicial` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(iv) | `proposition_5_3_2_iv` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(v), simplicial complexes | `proposition_5_3_2_v` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 5.3.2(v), cell complexes | `proposition_5_3_2_v_cell` | [`CellComplexes.lean`](UsingBorsukUlam/CellComplexes.lean) |
| Proposition 5.4.1, deleted product test | `proposition_5_4_1`, `proposition_5_4_1_not_injective` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Lemma 5.5.2, deleted join of a join | `lemma_5_5_2` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Corollary 5.5.3, `(σ^n)^{*2}_Δ ≅ S^n` | `corollary_5_5_3` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Lemma 5.5.4, deleted join of `ℝ^d` | `lemma_5_5_4` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Theorem 5.5.5, deleted join test | `theorem_5_5_5`, `theorem_5_5_5_not_embedding` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Theorem 5.6.2, the Bier spheres are spheres | `theorem_5_6_2` | [`BierSphere.lean`](UsingBorsukUlam/BierSphere.lean) |
| Lemma 5.6.4, facets of Bier spheres | `lemma_5_6_4` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Lemma 5.7.1 | `lemma_5_7_1`, `lemma_5_7_1_map` | [`Sarkaria.lean`](UsingBorsukUlam/Sarkaria.lean) |
| Theorem 5.7.2, Sarkaria's inequality | `theorem_5_7_2` | [`Sarkaria.lean`](UsingBorsukUlam/Sarkaria.lean) |
| Lemma 5.8.1 | `lemma_5_8_1` | [`Sarkaria.lean`](UsingBorsukUlam/Sarkaria.lean) |
| Theorem 5.8.2, Sarkaria's coloring/embedding theorem | `theorem_5_8_2` | [`Sarkaria.lean`](UsingBorsukUlam/Sarkaria.lean) |
| Lemma 5.9.2, `ind B(Kₘ) ≤ m − 2` | `lemma_5_9_2` | [`BoxComplex.lean`](UsingBorsukUlam/BoxComplex.lean) |
| Theorem 5.9.3, box complex and chromatic number | `theorem_5_9_3`, `theorem_5_9_3_hom` | [`BoxComplex.lean`](UsingBorsukUlam/BoxComplex.lean) |
| Theorem 5.9.4, Lovász's bound | `theorem_5_9_4` | [`BoxComplex.lean`](UsingBorsukUlam/BoxComplex.lean) |
| Lemma 5.9.5, the Lovász complex | `lemma_5_9_5_i`, `lemma_5_9_5_ii` | [`BoxComplex.lean`](UsingBorsukUlam/BoxComplex.lean) |
| Theorem 5.9.6, neighborhood complexes of generalized Mycielski graphs | `theorem_5_9_6` | [`Mycielski.lean`](UsingBorsukUlam/Mycielski.lean) |

### Chapter 6

Chapter 6: 18 of 18 numbered results.

| Book | Lean | File |
| --- | --- | --- |
| Observation 6.1.3 | `observation_6_1_3` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Lemma 6.2.2, simplicial complexes | `lemma_6_2_2`, `lemma_6_2_2_enG` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Lemma 6.2.2, cell complexes | `lemma_6_2_2_cell`, `lemma_6_2_2_enG_cell`, `lemma_6_2_2_enG_cell_simplicial`, `lemma_6_2_2_enG_simplicial_cell` | [`CellComplexes.lean`](UsingBorsukUlam/CellComplexes.lean) |
| Proposition 6.2.4(i)–(vi) | `proposition_6_2_4_i`, `proposition_6_2_4_ii`, `proposition_6_2_4_iii`, `proposition_6_2_4_iv`, `proposition_6_2_4_v`, `proposition_6_2_4_vi` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Proposition 6.2.4(ii), (v), cell complexes | `proposition_6_2_4_ii_cell`, `proposition_6_2_4_v_cell` | [`CellComplexes.lean`](UsingBorsukUlam/CellComplexes.lean) |
| Theorem 6.2.5, simplicial `E_n G` spaces | `theorem_6_2_5` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.2.5, cell `E_n G` spaces | `theorem_6_2_5_cell`, `theorem_6_2_5_cell_simplicial`, `theorem_6_2_5_simplicial_cell` | [`CellComplexes.lean`](UsingBorsukUlam/CellComplexes.lean) |
| Theorem 6.2.6, Dold's theorem, simplicial complexes | `theorem_6_2_6` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.2.6, Dold's theorem, cell complexes | `theorem_6_2_6_cell` | [`CellComplexes.lean`](UsingBorsukUlam/CellComplexes.lean) |
| Theorem 6.2.6, Dold's theorem, paracompact spaces | `theorem_6_2_6_paracompact` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Proposition 6.3.2, deleted products and deleted joins of `ℝ^d` | `proposition_6_3_2_deletedProduct`, `proposition_6_3_2_deletedJoin` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.3.3, `p`-fold coincidence points | `theorem_6_3_3` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.4.1, Tverberg's theorem | `theorem_6_4_1` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.4.2, topological Tverberg theorem | `theorem_6_4_2` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Lemma 6.4.3 | `lemma_6_4_3` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Corollary 6.4.4 | `corollary_6_4_4` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.5.1, many Tverberg partitions | `theorem_6_5_1` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.6.1, necklace theorem for `q` thieves | `theorem_6_6_1` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.7.1, index and `p`-fold points | `theorem_6_7_1` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Lemma 6.7.2, index bound from coloring `KG^r` | `lemma_6_7_2` (`ℤ_p`), `lemma_6_7_2_q` (`ℤ_q`) | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.7.3, Sarkaria's theorem on coloring and `p`-fold points | `theorem_6_7_3` (`r = p`), `theorem_6_7_3_r` (`r ∈ {2, …, p}`) | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.8.1, colored Tverberg theorem | `theorem_6_8_1` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.8.2, topological colored Tverberg | `theorem_6_8_2` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |

## Definitions

| Book | Lean | File |
| --- | --- | --- |
| geometric simplicial complex | `Geometry.SimplicialComplex ℝ E` | Mathlib |
| geometric realization of an abstract complex | `TopComb.Simplicial.IsGeometricRealization` | [`Simplicial/Geometric.lean`](../../lib/TopComb/Simplicial/Geometric.lean) |
| abstract simplicial complex, polyhedron `‖K‖` | `AbstractSimplicialComplex V`, `K.Realization` | TauCeti |
| complex on the vertex set `[n]`, polyhedron, face `‖F‖` | `TopComb.Cx N`, `K.space`, `TopComb.face` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| sphere `Sⁿ ⊆ ℝ^{n+1}` with the antipodal action | `TopComb.Examples.Sphere` | [`BorsukUlam.lean`](../../lib/TopComb/BorsukUlam.lean) |
| triangulation of `Bⁿ` antipodally symmetric on the boundary; faces of `◇^{n−1}` | `TopComb.BallTriangulation`, `TopComb.crossFaces` | [`Simplicial/Tucker.lean`](../../lib/TopComb/Simplicial/Tucker.lean) |
| hemispheres `Hₖ^±` of `Sⁿ⁻¹`; triangulation of `Bⁿ` "as described above" (Section 2.4) | `TopComb.Hemi.hemi n k (±1)`, `TopComb.HemisphereTriangulation` | [`Simplicial/HemisphereTriangulation.lean`](../../lib/TopComb/Simplicial/HemisphereTriangulation.lean) |
| antipodally symmetric triangulation of `Sⁿ⁻¹` (`TopComb.CSTriangulation` indexed by the ambient dimension); number of preimages of an `(n − 1)`-simplex (the book's `deg₂` is the alternative of Proposition 2.4.1(i), see below) | `TopComb.SphereTriangulation`, `TopComb.preimageCount` | [`Simplicial/DegreeModTwo.lean`](../../lib/TopComb/Simplicial/DegreeModTwo.lean) |
| Kneser graph `KG(F)`, `χ(KG^p(F))` | `TopComb.kneserGraph`, `TopComb.familyChromatic` | [`Kneser/Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| `2`-colorability defect `cd₂(F)` | `TopComb.colorabilityDefect 2` | [`Kneser/ColorabilityDefect.lean`](../../lib/TopComb/Kneser/ColorabilityDefect.lean) |
| minimal nonfaces `F(K)` | `TopComb.Cx.minNonfaces` | [`Kneser/Complex.lean`](../../lib/TopComb/Kneser/Complex.lean) |
| paracompact space (p. 96) | `ParacompactSpace Y` with `T2Space Y` | Mathlib |
| covering dimension `dim Y ≤ n` (p. 96) | `TopComb.CoveringDimLE Y n` | [`Dimension/Covering.lean`](../../lib/TopComb/Dimension/Covering.lean) |
| join `X * Y` of spaces, union `Z` of segments | `TopComb.QuotientJoin`, `TopComb.segmentJoin` | [`Spaces/GeometricJoin.lean`](../../lib/TopComb/Spaces/GeometricJoin.lean) |
| `p`-fold join `X^{*p}` and deleted join `X^{*p}_Δ` of a space | `TopComb.PFoldJoin.Join`, `TopComb.PFoldJoin.DeletedJoin` | [`Index/PFoldSpaceJoin.lean`](../../lib/TopComb/Index/PFoldSpaceJoin.lean) |
| join `K * L` of simplicial complexes | `AbstractSimplicialComplex.join` (`K.join L`) | TauCeti |
| `k`-connected space | `TopologicalSpace.IsConnBelow (k + 1)`, `TopComb.ConnGE · k` | [`Index/Conn.lean`](../../lib/TopComb/Index/Conn.lean) |
| `ℤ₂`-index `ind` | `TopComb.Z2.ind` | [`Index/Invariants.lean`](../../lib/TopComb/Index/Invariants.lean) |
| Alexander dual `B(K)`, Bier sphere `Bier_n(K)` | `TopComb.Bier.alexanderDual`, `TopComb.Bier.bierComplex` | [`Simplicial/BierComplex.lean`](../../lib/TopComb/Simplicial/BierComplex.lean) |
| polyhedron of a set system on a finite set (used for `Bier_n(K)`) | `TopComb.Realization` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| deleted product `‖K‖²_Δ` | `TopComb.Z2.DeletedProduct` | [`Index/DeletedProductTest.lean`](../../lib/TopComb/Index/DeletedProductTest.lean) |
| deleted joins `K^{*2}_Δ`, `(σ^n)^{*2}_Δ` in coordinates | `TopComb.Z2.complexDeletedJoin`, `TopComb.Z2.SimplexDeletedJoin` | [`Index/EmbeddingTest.lean`](../../lib/TopComb/Index/EmbeddingTest.lean), [`Index/Spaces.lean`](../../lib/TopComb/Index/Spaces.lean) |
| `(ℝ^d)^{*2}_Δ` | `TopComb.Z2.EuclideanDeletedJoin` | [`Index/EuclideanDeletedJoin.lean`](../../lib/TopComb/Index/EuclideanDeletedJoin.lean) |
| `Δ₀(L)` for a part `L` of the faces; invariant subcomplex and its polyhedron | `TopComb.Sarkaria.FacesIn`, `TopComb.Sarkaria.polyhedron` | [`Index/SarkariaInequality.lean`](../../lib/TopComb/Index/SarkariaInequality.lean) |
| `(σ^{n−1})^{*2}_Δ` and `K^{*2}_Δ` as simplicial complexes | `TopComb.Sarkaria.deletedJoinCx`, `TopComb.Sarkaria.deletedJoinSub` | [`Kneser/SarkariaIndex.lean`](../../lib/TopComb/Kneser/SarkariaIndex.lean) |
| box complex `B(G)` | `TopComb.Lovasz.boxComplex` | [`Index/BoxComplexB.lean`](../../lib/TopComb/Index/BoxComplexB.lean) |
| neighborhood complex `N(G)` | `TopComb.neighborhoodPre`, `TopComb.Nerve.Poly` | [`Nerve/NeighborhoodComplex.lean`](../../lib/TopComb/Nerve/NeighborhoodComplex.lean) |
| the complex `L(G)` of Lemma 5.9.5 | `TopComb.Lovasz.lovaszComplex` | [`Index/LovaszComplex.lean`](../../lib/TopComb/Index/LovaszComplex.lean) |
| generalized Mycielski graph `M_r(G)` | `TopComb.mycielskiGraph r G` | [`Nerve/MycielskiSuspension.lean`](../../lib/TopComb/Nerve/MycielskiSuspension.lean) |
| suspension `susp(K)` of a simplicial complex | `TopComb.Nerve.suspension` (the join with `S⁰`) | [`Nerve/Stable.lean`](../../lib/TopComb/Nerve/Stable.lean) |
| `G`-index `ind_G` | `TopComb.GIndex.gIndex` | [`Index/GIndex.lean`](../../lib/TopComb/Index/GIndex.lean) |
| `E_n G` space (simplicial) | `TopComb.GIndex.IsSimplicialEnG` | [`Index/GIndexBounds.lean`](../../lib/TopComb/Index/GIndexBounds.lean) |
| finite CW complex (pp. 83–84); cell `G`-complex (each `g` cellular); `E_n G` space (cell) | `Topology.CWComplex (univ : Set E)` with `Topology.RelCWComplex.Finite` and `T2Space E`; `hcell` (`TopComb.CellAction.IsCellularAction`); `TopComb.CellAction.IsCellEnG` | Mathlib; [`CellAction/GIndex.lean`](../../lib/TopComb/CellAction/GIndex.lean) |
| `(ℝ^d)^p_Δ` with the cyclic shift | `TopComb.CyclicIndex.DeletedProduct` | [`Prime/DeletedProductIndex.lean`](../../lib/TopComb/Prime/DeletedProductIndex.lean) |
| `p`-fold `2`-wise deleted join `K^{*p}_{Δ(2)}` | `TopComb.PFoldDeletedJoin.deletedJoinTwo` | [`Index/PFoldDeletedJoin.lean`](../../lib/TopComb/Index/PFoldDeletedJoin.lean) |
| complex of the sets with at most one vertex of each color | `TopComb.Cx.rainbow` | [`Tverberg/Constraints/RainbowComplex.lean`](../../lib/TopComb/Tverberg/Constraints/RainbowComplex.lean) |

**Simplicial complexes.** Abstract complexes are TauCeti's `AbstractSimplicialComplex V`: faces are
nonempty and every vertex is a face, so the book's empty face is left implicit, and the monotone
assignments of Corollary 1.7.4 send nonempty faces to nonempty faces. The book's simplicial
complexes are finite (p. 9), which the statements assume where it matters (`[Finite V]`).
Complexes on the vertex set `[n]` in Sections 5.1, 5.4, 5.5, 5.8 and 6.7 are the library's
coordinate model `TopComb.Cx N` on `Fin (N + 1)`, `n = N + 1`, with polyhedron `K.space ⊆ ℝ^n`;
a map `‖K‖ → ℝ^d` is a continuous map on `K.space` (or a map `ℝ^n → ℝ^d` continuous on it), and
the support of a point is the face whose relative interior contains it. In Section 5.6 a complex
`K ⊆ 2^{[n]}` is, as in the book, a hereditary set system on `Fin n` (`IsLowerSet K`, the empty
set included), and `Bier_n(K)` is a set system on `[n] × [2] = Fin n ⊕ Fin n`, with `F ⊎ G`
written `F.disjSum G`. Its polyhedron in Theorem 5.6.2 is
`TopComb.Realization (Bier.bierComplex K)`, the nonnegative vectors in `ℝ^{[n] × [2]}` with
coordinate sum `1` whose support is a face; the sphere `S^{−1}` is the empty set (as on p. 78), so
for `n = 1` the theorem says that this polyhedron is empty. The library proves more: `Bier_n(K)` is
a combinatorial `(n − 2)`-sphere (`TopComb.Bier.isCombinatorialSphere_bierPre`), hence a PL
sphere.

**Cell complexes.** A finite CW complex (pp. 83–84; a "cell complex" has finitely many cells, p. 83)
is a Hausdorff space `E` with a finite CW structure on all of `E`: Mathlib's
`Topology.CWComplex (univ : Set E)` with `Topology.RelCWComplex.Finite`, and `T2Space E`, which the
book's CW complexes satisfy and Mathlib's class does not include. Its `k`-skeleton is
`skeleton univ k` and its `n`-cells are `cell univ n`. A cell `G`-complex (pp. 94 and 149) has an
action of `G` by homeomorphisms each of which is cellular, mapping every skeleton into itself
(`hcell`); "free" is freeness on points (`IsFreeAction G E`), and "of dimension at most `n`" means
that there are no cells of dimension above `n`. A cell `E_n G` space is
`TopComb.CellAction.IsCellEnG E G n`: finite, cellular, free, with an `n`-cell and none above, and
`(n − 1)`-connected; `hcell` is `TopComb.CellAction.IsCellularAction E G`, the field `cellular` of
`IsCellEnG`.

**Joins.** The join `X * Y` of spaces (Definition 4.2.3) is `QuotientJoin X Y`, and the join of
simplicial complexes is TauCeti's simplicial join `K.join L` on the vertex set `α ⊕ β`.
`proposition_4_4_3` and `proposition_5_3_2_iii_simplicial` are stated for its polyhedron
`(K.join L).Realization`; for finite complexes this polyhedron is homeomorphic to the join of the
polyhedra, but the library has no such homeomorphism. The CW and triangulable clauses of Proposition
4.4.3 are stated for the join of spaces `QuotientJoin X Y`, with Mathlib's
`Topology.CWComplex (univ : Set X)` and `T2Space X` (a CW complex need not be finite here), and with
TauCeti's `IsTriangulable X` (a homeomorphism with the polyhedron of a simplicial complex);
`TopComb.isConnBelow_quotientJoin` (under "Beyond the numbered results") holds without these
hypotheses. A group acting on `X` and `Y` acts on `X * Y` diagonally (Proposition 6.2.4(iii)); the
join with an empty space is empty, and `⊥ + a = ⊥` in `WithBot ℕ∞`, so the inequality holds as
printed (the additive form of Proposition 5.3.2(iii) would hold as well; for the join of spaces the
two say the same). The `p`-fold join `X^{*p}` of Proposition 6.3.2 is the quotient of
`X^p × Δ^{p−1}` whose points are the formal combinations `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p` (`xᵢ` irrelevant
where `tᵢ = 0`), with `ℤ_p` permuting the copies; `X^{*p}_Δ` omits the points
`(1/p) x ⊕ ⋯ ⊕ (1/p) x`.

**Tucker's lemma.** In `BallTriangulation` the antipodal map of the boundary is simplicial: the
vertex map `ν`, extended linearly, realizes `x ↦ −x`, as in the derivation of Tucker's lemma from
(BU2b) on p. 36.

**The mod-2 degree (Section 2.4).** In Proposition 2.4.1 the triangulation `T` of `Bⁿ` is a
`HemisphereTriangulation n V`: a `BallTriangulation` whose hemispheres
`Hₖ^± = {x ∈ Sⁿ⁻¹ : ±x_{k+1} ≥ 0, x_{k+2} = ⋯ = xₙ = 0}` (`k < n`; in Lean the coordinates are
`x₀, …, xₙ₋₁`, so these are `hemi n k (±1)`) are triangulated by subcomplexes `T.P k`, `T.N k`, in
the same way as `T.boundary` triangulates `Sⁿ⁻¹`. The book's `K` is `T.boundary`, and a simplicial
map `f : V(K) → V(L)` is a map `f : V → W` sending the faces of `T.boundary` to faces of `L`; its
values off `V(K)` play no role. The book defines `deg₂(f)` through the alternative of part (i), and
the statement says it in those words: `deg₂(f) = 0` is "every `(n − 1)`-simplex `τ` of `L` (a face
with `n` vertices) has an even number `preimageCount T f τ` of preimages", `deg₂(f) = 1` the same
with "odd".

**Three models of the deleted join.** Corollary 5.5.3, Theorem 5.5.5 and Theorem 5.8.2 use the
coordinate model `TopComb.Z2.complexDeletedJoin K` (points `t x ⊕ (1 − t) y` of `(Δ_N)^{*2}_Δ`
with `x`, `y` supported on faces of `K`); Lemma 5.8.1 uses the simplicial complex `deletedJoinCx`
on `Fin 2 × [n]`; Lemma 5.5.2, Lemma 6.4.3 and Corollary 6.4.4 use `deletedJoinTwo ι K` on
`Σ _ : V, ι`, with the copies labelled by `ι` (two copies, or `ℤ_p` acting by translation). The
deleted product `‖K‖²_Δ` of Proposition 5.4.1 is the book's description
`{(x₁, x₂) : supp x₁ ∩ supp x₂ = ∅}`, and `(ℝ^d)^{*2}_Δ` is the join `ℝ^d * ℝ^d` (the quotient of
Definition 4.2.3) without the points `½ y ⊕ ½ y`.

**Indices.** `ℤ₂`-spaces are spaces with an action of `ℤˣ`, whose element `-1` is the involution;
`ℤ₂`-maps are `EquivariantMap ℤˣ`. `TopComb.Z2.ind X : WithBot ℕ∞` takes `⊥` for the empty space
and `⊤` for `∞`; inequalities that would subtract are stated additively through `WithBot.succ`,
which sends `⊥` to `0` and `n` to `n + 1`. For a finite group `G`, `TopComb.GIndex.gIndex G X` is
the least `n` with a `G`-map `X → G^{*(n+1)}`. `ℤ_p` is `Multiplicative (ZMod p)` with generator
`ofAdd 1`; on `(ℝ^d)^p_Δ` it acts by `(k • x)_i = x_{i − k}`, whose element `-1` is the book's `ν`.
An `E_n G` space is a finite simplicial complex with a simplicial `G`-action, free on the
realization, of dimension `n` and `(n − 1)`-connected (`IsSimplicialEnG`).

**Connectivity.** "`X` is `k`-connected" is `TopologicalSpace.IsConnBelow (k + 1) X`; Theorem 5.9.4
uses the library's `ConnGE X k` with `k : ℤ`, `k ≥ −1`, the range of Definition 4.3.1.

**Graphs.** Chromatic numbers are `SimpleGraph.chromaticNumber : ℕ∞`. The Kneser graph `KG_{n,k}`
is `SimpleGraph.kneserGraph (Fin n) k`, the stable Kneser graph `SG_{n,k}` is
`SimpleGraph.schrijverGraph n k`, and Dol'nikov's `cd₂(F)` is `colorabilityDefect 2 F`, the least
number of points to delete so that the rest is the union of two sets containing no member of `F`.
`B(G)` and `N(G)` are built on the vertices that are not isolated, which are exactly their
vertices in the book; `B(G)` lives on two copies of them, with the exchange of the copies as the
action of `ℤˣ`. `L(G)` is the order complex of the closed sets (`A = CN(CN(A))`), with `CN` as the
action of `ℤˣ`; in Lemma 5.9.5(i) it is a subspace of `‖N(G)‖` through the embedding
`‖L(G)‖ → ‖sd N(G)‖ ≅ ‖N(G)‖`. The generalized Mycielski graph `M_r(G)` of Theorem 5.9.6 has the
vertex type `Option (V × Fin r)`: `none` is the vertex `z`, and `some (v, i)` is the book's
`(v, i + 1)`.

**Measures and necklaces.** Continuous probability measures on `[0, 1]` are measures on
`unitInterval` with `IsProbabilityMeasure` and `NullSingletonClass`; cuts are monotone sequences
`0 = t₀ ≤ ⋯ ≤ t_{N+1} = 1`, and the pieces are the closed intervals between consecutive cuts. In
Theorem 3.2.2 a necklace is a word `b : Fin N → Fin d` and cuts are positions between beads.

## Differences from the book

**Theorems 3.1.1 and 3.1.2, Proposition 3.4.2.** The statements assume `d ≥ 1`: `ℝ⁰` has no
hyperplane. This convention is confirmed by the maintainer.

**Corollary 3.1.3.** The book asks that no hyperplane contain more than `d` points of the union
`A₁ ∪ ⋯ ∪ A_d`. When some classes are empty this does not suffice: in `ℝ⁴`, four points on a line
in classes of sizes 1, 1, 2 and 0 satisfy it, but a hyperplane through the two singleton classes
contains the line and so does not separate the class of size 2. `corollary_3_1_3` assumes that any
`d + 1` or fewer points of the union are affinely independent; when the classes are nonempty and
the union has at least `d + 1` points, the printed hypothesis implies this one
(`TopComb.Transversal.inGeneralPosition_of_card_hyperplane_le`). This correction is confirmed by
the maintainer.

**Theorem 3.2.1.** "Each `Aᵢ` has its own colour" is read as: the sets `Aᵢ` are the colour
classes, so they are pairwise disjoint (`hdisj`). This reading is confirmed by the maintainer.

**Theorem 3.4.1.** The set system `F` has no empty member (`∅ ∉ F`): the empty set survives every
deletion, so for `∅ ∈ F` the minimum defining `cd₂(F)` would be over the empty set. This
convention is confirmed by the maintainer.

**Lemma 3.5.1.** For `d ≥ 1` the `2k + d` points are distinct; for `d = 0` they form a family with
repetitions (points of `S⁰ = {±1}`), as the proof produces them and as the application to
`n = 2k` uses them. This convention is confirmed by the maintainer.

**Theorem 3.5.3.** The statement assumes `k ≥ 1`, as Theorem 3.3.2 does; for `k = 0` the graph has
one vertex, while the formula gives `n + 2`. This convention is confirmed by the maintainer.

**Proposition 4.2.4.** The book takes `X` and `Y` bounded; `proposition_4_2_4` takes them compact.
For bounded sets that are not compact the union `Z` of the segments need not be homeomorphic to
the join: for the points `1/n` (`n ≥ 1`) on an axis joined to a point, the join is not first
countable at the apex, while `Z ⊆ ℝ²` is. The later uses of the proposition in the book
(Lemma 5.5.4, Proposition 6.3.2) need only the continuity of the map from the join to `Z`, which
holds for all `X` and `Y`. This correction is confirmed by the maintainer.

**Definitions 5.3.1 and 6.2.3; Lemma 5.9.2; Theorem 5.9.3.** The index of the empty space is `−1`
(`⊥`), for the `ℤ₂`-index and for the `G`-index; Definitions 5.3.1 and 6.2.3 as printed take the
minimum over `n ≥ 0`, which would give `0`. With this convention Lemma 5.9.2 holds for `m ≥ 1` and
Theorem 5.9.3 for graphs with at least one vertex (for a graph with vertices and no edges, `B(G)`
is empty). This convention is confirmed by the maintainer.

**Proposition 5.3.2(iii); Theorems 5.7.2 and 5.8.2; Proposition 6.2.4(vi).** The inequalities are
stated additively, so that infinite and empty indices are allowed:
`ind (X * Y) + 1 ≤ (ind X + 1) + (ind Y + 1)`, `ind L₀ + 1 ≤ (ind L + 1) + (ind Δ(L₀ ∖ L) + 1)`,
`ind_G L₀ + 1 ≤ (ind_G L + 1) + (ind_G Δ(L₀ ∖ L) + 1)` and `n ≤ ind K^{*2}_Δ + 1 + χ(KG(F))`, with
`+ 1` the map `WithBot.succ`; in Theorem 5.8.2 the hypothesis `d ≤ n − χ(KG(F)) − 2` becomes
`d + 2 + χ(KG(F)) ≤ n`. This convention is confirmed by the maintainer.

**Theorem 5.6.2.** `theorem_5_6_2` assumes that `K` is nonempty (`hne : K.Nonempty`; for a
hereditary `K` this says `∅ ∈ K`). Definition 1.5.1 (p. 13) also allows the empty set system, whose
Bier complex has no faces, so that for `n ≥ 2` it is not an `(n − 2)`-sphere; on p. 9 every
simplicial complex contains the empty face, and the proof of the theorem starts from `K = {∅}`.
This convention is confirmed by the maintainer.

**Lemmas 5.8.1 and 6.7.2.** The book's `ind Δ(…) ≤ χ(KG(F)) − 1` is stated as
`ind Δ(…) + 1 ≤ χ(KG(F))` in `ℕ∞`, and likewise `ind Δ(…) ≤ (r − 1) χ(KG^r(F)) − 1` in Lemma 6.7.2
as `ind Δ(…) + 1 ≤ (r − 1) χ(KG^r(F))`. This convention is confirmed by the maintainer.

**Section 5.8 and Theorem 6.7.3.** A complex `K` on the vertex set `[n]` is a `TopComb.Cx N` with
`n = N + 1 ≥ 1`. A vertex of `[n]` that is not a face of `K` is allowed and counts as a minimal
nonface, a slight generalization of the book's setting. This convention is confirmed by the
maintainer.

**Theorem 5.9.6.** `theorem_5_9_6` uses the simplicial suspension `N(G) * S⁰`, the join with the
two-point complex (`TopComb.Nerve.suspension`); its polyhedron is homeomorphic to the suspension of
p. 76 when `G` is finite and has an edge. For a graph with vertices and no edges, `N(G)` is empty
and its simplicial suspension is `S⁰`, while `N(M_r(G))` is a simplex and the point `z`; with the
suspension of p. 76, the suspension of the empty space would be empty. The statement assumes that
`G` has at least one vertex, as Theorem 5.9.3 does: for the graph with no vertices `N(M_r(G))` is
empty while `N(G) * S⁰` is `S⁰` (with the suspension of p. 76 both sides are empty). The graph may
be infinite. This convention is confirmed by the maintainer.

## Beyond the numbered results

| Result | Lean | File |
| --- | --- | --- |
| Proposition 4.4.3 for all topological spaces: `conn (X * Y) ≥ conn X + conn Y + 2` | `TopComb.isConnBelow_quotientJoin`, `TopComb.isNConnected_quotientJoin` | [`Connectivity/SpaceJoin.lean`](../../lib/TopComb/Connectivity/SpaceJoin.lean) |
| Proposition 5.3.2(v) for paracompact spaces (footnote, p. 96) | `proposition_5_3_2_v_paracompact` | [`Chapter5.lean`](UsingBorsukUlam/Chapter5.lean) |
| Proposition 6.2.4(v) for paracompact spaces (footnote, p. 151) | `proposition_6_2_4_v_paracompact` | [`Chapter6.lean`](UsingBorsukUlam/Chapter6.lean) |
| Theorem 6.8.1 with `t = 2r − 2` | `TopComb.colored_tverberg_affine` | [`Tverberg/AffineColored.lean`](../../lib/TopComb/Tverberg/AffineColored.lean) |
| Tverberg partitions of `(r−1)(d+1)+1` or more points | `TopComb.exists_tverberg_partition_finset` | [`Tverberg/AffineColored.lean`](../../lib/TopComb/Tverberg/AffineColored.lean) |
| `CN` acts freely on `L(G)` (p. 131) | `TopComb.Lovasz.isFreeAction_lovaszComplex` | [`Index/LovaszComplex.lean`](../../lib/TopComb/Index/LovaszComplex.lean) |
| `ind L(G) ≤ ind B(G)` | `TopComb.Lovasz.ind_lovaszComplex_le` | [`Index/LovaszComplex.lean`](../../lib/TopComb/Index/LovaszComplex.lean) |
| a free cellular action of a finite group carries each open cell onto an open cell of the same dimension and no open cell onto itself unless `g = 1` (the form used on pp. 98 and 150) | `TopComb.CellAction.exists_smul_openCell_eq`, `TopComb.CellAction.eq_one_of_smul_openCell_eq` | [`CellAction/PermuteCells.lean`](../../lib/TopComb/CellAction/PermuteCells.lean), [`CellAction/CellStabilizer.lean`](../../lib/TopComb/CellAction/CellStabilizer.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses the
library modules listed in `lib/README.md` under "Results of J. Matoušek, *Using the Borsuk–Ulam
Theorem*", and in addition:

* `TopComb/BorsukUlam.lean`, `Index/Invariants.lean`, `Index/Relations.lean`,
  `Index/JoinBounds.lean` and `Index/JoinQuotient.lean`: the Borsuk–Ulam theorem, the `ℤ₂`-index
  and the index of joins;
* `Index/GIndex.lean` and the vendored PaperLib's `SimplicialDold.lean`: the `G`-index and Dold's
  theorem;
* `Dimension/` with `Index/GroupGenus*.lean`: covering dimension, the genus of a free action on a
  paracompact space and Dold's theorem for paracompact spaces;
* `CellAction/` with TauCeti's classical CW complexes (`Skeleton/`, `OpenCells.lean`,
  `CellAction.lean`, `FreeAction.lean`) and `Prime/Cyclic.lean` (a `ℤ/p`-map to `W_p^{⊕D}` from a
  `((p−1)D − 1)`-connected space has a zero): the cell complexes;
* `Index/EmbeddingTest.lean`, `Kneser/Sarkaria.lean`, `Kneser/Product.lean`,
  `Tverberg/Tverberg.lean` and `ColoredTverberg/`: the deleted join test, Sarkaria's coloring
  theorem, Dol'nikov's bound, the topological Tverberg theorem and the colored Tverberg theorem;
* `Nerve/NeighborhoodComplex.lean` and `Nerve/NerveLemma.lean`: Lovász's bound and the nerve
  theorem;
* `Nerve/TwoCones.lean`, `Nerve/Gluing.lean` and the vendored PaperLib's
  `ContiguityRealization.lean`: a complex covered by two contractible subcomplexes is the
  suspension of their intersection, and contiguous simplicial maps are homotopic;
* `MassPartition/HamSandwich.lean` and `Connectivity/` with `Spaces/QuotientJoinTopology.lean`: the ham
  sandwich theorem for measures and the connectivity of joins;
* the vendored PaperLib's Kneser and Schrijver graphs, the Hurewicz theorem and stellar moves of
  combinatorial spheres, and TauCeti's realizations, subdivisions and homotopy extension;
* `PLMfd/` and `Unknot/CubeBridge.lean`: combinatorial spheres are PL spheres (Theorem 5.6.2).
* `Simplicial/SphereCyclesModTwo.lean`, `Simplicial/BallCyclesModTwo.lean` and
  `Simplicial/ChainMapModTwo.lean`, with `Simplicial/Homology/Bridge.lean`,
  `Manifold/FundamentalClassModTwo.lean` and `Manifold/OpenSubset.lean`: the mod-2 top cycles of
  triangulated spheres and balls, through TauCeti's comparison of simplicial and singular homology
  (Proposition 2.4.1).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
and the audit file of each module (`AuditChapter1.lean` … `AuditChapter6.lean`,
`AuditTucker.lean`, `AuditDegree.lean`, `AuditSarkaria.lean`, `AuditBoxComplex.lean`,
`AuditMycielski.lean`, `AuditBierSphere.lean`, `AuditCellComplexes.lean`: the statement of
every result and a `#print axioms` guard for each), and replays the modules of this package
through Lean's kernel with `leanchecker`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
UsingBorsukUlam/Chapter1.lean      Chapter 1: simplicial complexes
UsingBorsukUlam/Chapter2.lean      Theorem 2.1.1
UsingBorsukUlam/Tucker.lean        Section 2.3: Tucker's lemma
UsingBorsukUlam/Degree.lean        Section 2.4: Proposition 2.4.1, the mod-2 degree
UsingBorsukUlam/Chapter3.lean      Chapter 3: direct applications
UsingBorsukUlam/Chapter4.lean      Chapter 4: a topological interlude
UsingBorsukUlam/Chapter5.lean      Sections 5.1–5.6: the ℤ₂-index, deleted products and joins
UsingBorsukUlam/BierSphere.lean    Theorem 5.6.2: the Bier spheres are spheres
UsingBorsukUlam/Sarkaria.lean      Sections 5.7–5.8: Sarkaria's inequality and Kneser colorings
UsingBorsukUlam/BoxComplex.lean    Section 5.9: the box complex and the chromatic number
UsingBorsukUlam/Mycielski.lean     Section 5.9: Theorem 5.9.6, generalized Mycielski graphs
UsingBorsukUlam/Chapter6.lean      Chapter 6: multiple points of coincidence
UsingBorsukUlam/CellComplexes.lean Propositions 5.3.2(v), 6.2.4(ii), (v), Lemma 6.2.2 and
                                   Theorems 6.2.5, 6.2.6 for cell complexes
UsingBorsukUlam/Basic.lean         the namespace
UsingBorsukUlam.lean               imports every module
Audit*.lean                        statements and axiom checks, one file per module
scripts/verify.sh                  verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The package contains no text of the
book: statements are paraphrased and cited by number and page. The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the book is described
above.
