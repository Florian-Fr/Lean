# Covering and labeling generalizations of the Borsuk–Ulam theorem

> F. Frick, Z. Wellner, *Covering and labeling generalizations of the Borsuk–Ulam theorem*,
> [arXiv:2509.07247](https://arxiv.org/abs/2509.07247).

For closed sets `A₁, …, A_m ⊆ Sᵈ` with `Aᵢ ∩ (−Aᵢ) = ∅` whose copies `±Aᵢ` cover `Sᵈ`, and for
`m` points in `ℝ^{d−1}`, some Radon pair `(S, T)` of the points has
`⋂_{i∈S} Aᵢ ∩ ⋂_{i∈T} (−Aᵢ) ≠ ∅`. The formalization follows version 1 of the paper
([arXiv:2509.07247v1](https://arxiv.org/abs/2509.07247v1)) and covers Theorems 1.1 and 1.2,
Lemmas 2.1 and 2.4, Theorem 2.2, Remark 2.3, Theorems 2.5 and 2.6, Remark 2.7(2),
Corollaries 3.1–3.3, Examples 3.4–3.6, Corollary 3.7, Theorem 3.8, Corollary 3.9, Remark 3.10,
the consequence stated in Remark 4.1, Theorems 4.2–4.4, Example 4.5, Corollary 4.6, Remark 4.7,
Theorem 4.8, Lemma 4.9,
Theorem 4.10, Lemma 4.11, Corollary 4.12, Corollary 5.1, Example 5.2 for `d`, `d + 1` and `d + 2`
masses, Corollary 5.3, Theorems 6.1–6.5 with the consequence of Theorem 6.3 for `m = 2d − 1`,
Theorems 7.1–7.3 and the statement on tidy spaces in Section 7. Corollary 5.3 and Theorem 6.5
are proved in corrected forms, the count of Remark 2.3 with an added hypothesis, and the statement
of Example 5.2 on `d + 2` masses in the form that its argument proves (see
"Differences from the paper"). The other results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FanCovering`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 (Fan, cited), alternating intersection patterns | `theorem_1_1` | [`Cyclic.lean`](FanCovering/Cyclic.lean) |
| Theorem 1.2, Radon pairs and sphere coverings | `theorem_1_2`, `theorem_1_2_nonempty` | [`Main.lean`](FanCovering/Main.lean) |
| Lemma 2.1, Radon pairs and lifted points | `lemma_2_1` | [`Radon.lean`](FanCovering/Radon.lean) |
| Theorem 2.2, `2k` facets capturing `0` with `k` odd, for a generic odd labelling of a centrally symmetric triangulation of `Sᵈ`; labels in any `d`-dimensional space | `theorem_2_2`, `theorem_2_2_of_finrank` | [`OddLabeling.lean`](FanCovering/OddLabeling.lean) |
| Remark 2.3, existence part: a facet of a centrally symmetric triangulation with a Radon partition | `remark_2_3` | [`Triangulation.lean`](FanCovering/Triangulation.lean) |
| Remark 2.3, the count: `2k` such facets with `k` odd, for generic points and a triangulation fine relative to the cover | `remark_2_3_count` | [`OddLabeling.lean`](FanCovering/OddLabeling.lean) |
| Lemma 2.4, labeled faces of `ℤ/2`-complexes | `lemma_2_4` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Theorem 2.5, continuous maps of the simplex | `theorem_2_5` | [`Main.lean`](FanCovering/Main.lean) |
| Theorem 2.6, the colorful covering theorem: one point set; different point sets | `theorem_2_6_eq`, `theorem_2_6` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| Remark 2.7(2), without cross-disjointness for generic points | `remark_2_7_2` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| Corollary 3.1, colorful Fan theorem | `corollary_3_1` | [`ColorfulCorollaries.lean`](FanCovering/ColorfulCorollaries.lean) |
| Corollary 3.2 | `corollary_3_2` | [`ColorfulCorollaries.lean`](FanCovering/ColorfulCorollaries.lean) |
| Corollary 3.3, colorful Lusternik–Schnirelmann, `d ≥ 1`; with signs; for `d = 0` | `corollary_3_3`, `corollary_3_3_signed`, `corollary_3_3_zero` | [`ColorfulCorollaries.lean`](FanCovering/ColorfulCorollaries.lean) |
| Example 3.4, Radon and topological Radon | `capCover`, `example_3_4_radon`, `example_3_4` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.5, van Kampen's theorem | `example_3_5`, `example_3_5_points` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.6, Flores's theorem: two disjoint faces with meeting images; no injective map | `example_3_6`, `example_3_6_not_injOn` | [`Examples.lean`](FanCovering/Examples.lean) |
| Corollary 3.7, odd maps without common zero | `corollary_3_7` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Theorem 3.8 (Komiya, cited) | `theorem_3_8` | [`Komiya.lean`](FanCovering/Komiya.lean) |
| Corollary 3.9, equivariant KKM | `corollary_3_9` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Remark 3.10, every sign pattern for `m = d + 1` | `remark_3_10` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Remark 4.1, the consequence: a `ℤ/2`-map `Sᵈ → B(G)` gives a `ℤ/2`-map `S^{d+1} → B₀(G)` | `remark_4_1` | [`LocalChromatic.lean`](FanCovering/LocalChromatic.lean) |
| Theorem 4.2 (Simonyi–Tardos, cited), derived in Remark 4.7: `c` alternating colors on a complete bipartite subgraph of `KG(F)` | `theorem_4_2` | [`Zigzag.lean`](FanCovering/Zigzag.lean) |
| Theorem 4.3 (Simonyi–Tardos, cited), derived in Remark 4.7: the local chromatic number | `theorem_4_3`, `theorem_4_3_coloring` | [`Cyclic.lean`](FanCovering/Cyclic.lean) |
| Theorem 4.4 (topological Hall theorem; Aharoni–Haxell, Meshulam, cited), derived from Lemma 4.9 and Corollary 4.6(iii) | `theorem_4_4` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Example 4.5, `N(G)` has no colorful face and `B(G) ⊆ Λ(N(G), f)` | `example_4_5` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(i), labeled faces with intersecting hulls | `corollary_4_6_i` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(ii), colorings and the box complex `B₀(G)` | `corollary_4_6_ii`, `corollary_4_6_ii_of_map` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Corollary 4.6(iii), a face with all labels | `corollary_4_6_iii` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Remark 4.7, a `ℤ/2`-map `S^{c−1} → B₀(KG(F))` for `cd(F) = c` | `TopComb.BoxComplex.coindexGE_kneserGraph` | [`Index/KneserBoxComplex.lean`](../../lib/TopComb/Index/KneserBoxComplex.lean) |
| Theorem 4.8 (Simonyi–Tardos–Vrećica, cited): `ψ(G) ≥ ⌊d/2⌋ + 3` for a `ℤ/2`-map `Sᵈ → B(G)`, `d ≥ 1`; for each coloring; the case `d = 0` | `theorem_4_8`, `theorem_4_8_coloring`, `theorem_4_8_zero` | [`LocalChromatic.lean`](FanCovering/LocalChromatic.lean) |
| Lemma 4.9, equivariant maps into `Λ(Σ, f)` from connectivity | `lemma_4_9` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Theorem 4.10 (Aharoni–Haxell, cited), derived from Theorem 4.4 and Lemma 4.11 | `theorem_4_10` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Lemma 4.11, flag complexes and matching complexes of families of large width | `lemma_4_11`, `lemma_4_11_matching` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Corollary 4.12, systems of disjoint representatives with intersecting hulls | `corollary_4_12` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 5.1, halfspace partitions of masses | `corollary_5_1` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, the ham sandwich theorem | `example_5_2` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, `d + 1` masses are well separated | `example_5_2_separated` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, `d + 2` masses: `d + 1` of them, in any order, alternate across a hyperplane | `example_5_2_fan` | [`Masses.lean`](FanCovering/Masses.lean) |
| Corollary 5.3, colorful ham sandwich; the printed hypothesis | `corollary_5_3`, `corollary_5_3_hypothesis_empty` | [`ColorfulMasses.lean`](FanCovering/ColorfulMasses.lean) |
| Theorem 6.1 (Ramos, cited) | `theorem_6_1`, `theorem_6_1_zero` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.2, coverings of `Sᵈ × S^{d−1}` | `theorem_6_2` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.3, chessboard partitions | `theorem_6_3` | [`Masses.lean`](FanCovering/Masses.lean) |
| After Theorem 6.3, chessboard partitions of `2d − 1` masses | `theorem_6_3_chessboard` | [`Masses.lean`](FanCovering/Masses.lean) |
| Theorem 6.4, colorful coverings of `Sᵈ × S^{d−1}` | `theorem_6_4` | [`ColorfulProduct.lean`](FanCovering/ColorfulProduct.lean) |
| Theorem 6.5, colorful chessboard partitions; the printed hypothesis | `theorem_6_5`, `theorem_6_5_hypothesis_empty` | [`ColorfulProductMasses.lean`](FanCovering/ColorfulProductMasses.lean) |
| Theorem 7.1, zero sets of equivariant maps | `theorem_7_1` | [`Main.lean`](FanCovering/Main.lean) |
| Theorem 7.2, a `ℤ/2`-map `K^c → S^{d−1}` makes `K` Fan; a `ℤ/2`-map `Sᵈ → K^c` makes it not Fan | `theorem_7_2_fan`, `theorem_7_2_not_fan` | [`Fan.lean`](FanCovering/Fan.lean) |
| Theorem 7.3, all Radon pairs but one minimal pair are not Fan | `theorem_7_3` | [`Fan.lean`](FanCovering/Fan.lean) |
| Section 7, Fan families for tidy `K^c` | `isFan_iff_of_isTidy` | [`Fan.lean`](FanCovering/Fan.lean) |

**Not formalized:** Remark 2.7(1), which states no result; in Remark 4.1 (Csorba, Živaljević,
cited), the equivariant homotopy equivalence of `B₀(G)` with the suspension of `B(G)`, which no
proof uses (its consequence for `ℤ/2`-maps from spheres is `remark_4_1`).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| closed `Aᵢ ⊆ Sᵈ`, `Aᵢ ∩ (−Aᵢ) = ∅`, `±Aᵢ` cover | `AntipodalCover` | [`Defs.lean`](FanCovering/Defs.lean) |
| `(ℤ/2)²` acting on `Sᵈ × S^{d−1}` | `g₁`, `g₂`, `act₁₂`, `act₀₃` | [`Defs.lean`](FanCovering/Defs.lean) |
| coverings of `Sᵈ × S^{d−1}` in Theorem 6.2 | `ProductCover` | [`Defs.lean`](FanCovering/Defs.lean) |
| the linear map `Δ_{m−1} → ℝ^{d−1}` of `X` | `TopComb.affMap` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| sphere `Sⁿ ⊆ ℝ^{n+1}` | `TopComb.Examples.Sphere` | [`BorsukUlam.lean`](../../lib/TopComb/BorsukUlam.lean) |
| simplex `Δ_M ⊆ ℝ^{M+1}` | `TopComb.Simplex` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| face of `Δ_M` spanned by `σ` | `TopComb.face` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| `(Δ_{m−1})^{*2}_Δ`, boundary of the crosspolytope | `TopComb.CrosspolytopeBoundary` | [`Constraints/Crosspolytope.lean`](../../lib/TopComb/Tverberg/Constraints/Crosspolytope.lean) |
| face `σ ∪ (−τ)` of a point of `(Δ_{m−1})^{*2}_Δ` | `TopComb.posSupp`, `TopComb.negSupp` | [`Index/Crosspolytope.lean`](../../lib/TopComb/Index/Crosspolytope.lean) |
| `(d+1)`-fold join of a 3-point space | `TopComb.Embedding.threeJoin` | [`Embedding/Complexes.lean`](../../lib/TopComb/Embedding/Complexes.lean) |
| simplicial complex `Λ` on `V × {−1, +1}` and its realization | `AbstractSimplicialComplex (V ⊕ V)`, `Realization` | TauCeti |
| labeling complexes `Λ(Σ, f)` and `Λ₀(Σ, f)` | `labelingComplex`, `labelingComplexZero` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| neighborhood complex `N(G)`, box complex `B(G)` | `neighborhoodComplex`, `boxComplex` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| matching complex `M(F)` | `matchingComplex` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| box complex `B₀(G)`; a `ℤ/2`-map `Sᵈ → B₀(G)` | `TopComb.BoxComplex.involution`, `TopComb.CoindexGE` | [`Index/BoxComplex.lean`](../../lib/TopComb/Index/BoxComplex.lean), [`Index/Sphere.lean`](../../lib/TopComb/Index/Sphere.lean) |
| moment curve `γ(t) = (t, t², …, t^{d−1})` | `TopComb.MomentCurve.point` | [`Convex/MomentCurve.lean`](../../lib/TopComb/Convex/MomentCurve.lean) |
| Kneser graph `KG(F)` of a set system `F` on `[n]` | `TopComb.kneserGraph` | [`Kneser/Family.lean`](../../lib/TopComb/Kneser/Family.lean) |
| colorability defect `cd(F)`; equal to the library's defect | `cd`, `cd_eq_colorabilityDefect`, `TopComb.colorabilityDefect` | [`Zigzag.lean`](FanCovering/Zigzag.lean), [`Kneser/ColorabilityDefect.lean`](../../lib/TopComb/Kneser/ColorabilityDefect.lean) |
| local chromatic number `ψ(G)` | `localChromaticNumber` | [`Cyclic.lean`](FanCovering/Cyclic.lean) |
| induced subcomplex `Σ[W]` | `TopComb.Nerve.fullSub` | [`Nerve/MappingCylinder.lean`](../../lib/TopComb/Nerve/MappingCylinder.lean) |
| `X` is `(k − 2)`-connected | `TopologicalSpace.IsConnBelow (k − 1) X` | [`GroupComplexity.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/GroupComplexity.lean) |
| flag complex of a graph | `TopComb.CliqueConn.cliqueCx` | [`Connectivity/CliqueConn.lean`](../../lib/TopComb/Connectivity/CliqueConn.lean) |
| width `w(F)` of a family of sets | `width` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| polytope, its nonempty faces | `Convex.IsPolytope`, `TopComb.Polytope.NonemptyFace` | [`Polytope/ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean) |
| mass on `ℝᵈ` | `IsMass` | [`Masses.lean`](FanCovering/Masses.lean) |
| halfspaces `H⁺`, `H⁻` | `upperHalf`, `lowerHalf` | [`Masses.lean`](FanCovering/Masses.lean), [`MassPartition/HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| chessboard defect `ρ_μ(H₁, H₂)` | `chess` | [`Masses.lean`](FanCovering/Masses.lean) |
| centrally symmetric triangulation of `Sᵈ` | `TopComb.CSTriangulation` | [`Simplicial/CSTriangulation.lean`](../../lib/TopComb/Simplicial/CSTriangulation.lean) |
| generic labelling, facets capturing `0` (Theorem 2.2) | `IsGenericLabeling`, `capturingFacets` | [`OddLabeling.lean`](FanCovering/OddLabeling.lean) |
| `Σ` fine relative to the cover (the count of Remark 2.3) | `AntipodalCover.IsFine` | [`OddLabeling.lean`](FanCovering/OddLabeling.lean) |
| `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` for `j ≠ ℓ` | `CrossDisjoint` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| colorful Radon pair `conv{x_{ι j}^{(j)} : j ∈ S} ∩ conv{x_{ι j}^{(j)} : j ∈ T} ≠ ∅` | `ColorfulRadon` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| generic family of points (Remark 2.7(2)) | `IsGenericFamily` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| Fan for `Sᵈ` | `IsFan` | [`Fan.lean`](FanCovering/Fan.lean) |
| `K` and its complement `K^c` in `(Δ_{m−1})^{*2}_Δ` | `UpClosed`, `SwapInvariant`, `complSpace` | [`Fan.lean`](FanCovering/Fan.lean) |
| tidy space | `HasSphereMap`, `IsTidy` | [`Fan.lean`](FanCovering/Fan.lean) |
| Radon pair, generic points, minimal Radon pair | `IsRadon`, `IsGeneric`, `IsMinimalRadon` | [`Fan.lean`](FanCovering/Fan.lean) |
| the family of Theorem 7.3 | `radonFamily` | [`Fan.lean`](FanCovering/Fan.lean) |

**Points.** A point set `X = {x₁, …, x_m} ⊆ ℝ^{d−1}` is a family `x : Fin (M + 1) → Fin e → ℝ`
with `m = M + 1` and `d = e + 1`; the points need not be distinct. Index sets `S, T ⊆ [m]` are
`Finset (Fin (M + 1))`, and `conv{xᵢ | i ∈ S}` is `convexHull ℝ (x '' S)`.

**Coverings.** `AntipodalCover n M` consists of sets `A : Fin (M + 1) → Set (Sphere n)` that are
closed, contain no pair of antipodes, and satisfy `∀ y, ∃ i, y ∈ A i ∨ −y ∈ A i`. A point `y` in
`⋂_{i∈S} Aᵢ ∩ ⋂_{i∈T} (−Aᵢ)` is written `(∀ i ∈ S, y ∈ A i) ∧ ∀ i ∈ T, −y ∈ A i`.
`ProductCover d M` is the analogue on `Sphere d × Sphere (d − 1)` with `Aᵢ ∩ g₁Aᵢ = ∅`,
`Aᵢ ∩ g₂Aᵢ = ∅` and orbits covering. In Theorem 6.2, the functions `α : S → {g₁, g₂}` and
`β : T → {1, g₁g₂}` are functions `α β : Fin (M + 1) → Bool` on all indices, read through
`act₁₂` and `act₀₃`; the point `v` of the intersection satisfies `act₁₂ (α i) v ∈ Aᵢ` for `i ∈ S`
and `act₀₃ (β i) v ∈ Aᵢ` for `i ∈ T`, which says `v ∈ α(i)·Aᵢ` and `v ∈ β(i)·Aᵢ`, since every
group element is an involution.

**Maps of the simplex.** A continuous map `h : Δ_{m−1} → ℝ^{d−1}` is a function
`h : (Fin (M + 1) → ℝ) → Fin e → ℝ` with `ContinuousOn h (Simplex M)`; the face spanned by `σ` is
`face σ`, the set of points of the simplex supported in `σ`. In Example 3.6 the join
`threeJoin k` has the `k + 1` blocks `{3a, 3a + 1, 3a + 2}` of vertices of `Δ_{3k+2}`.

**Complexes on `V × {±1}`.** The vertex `(v, +1)` is `Sum.inl v` and `(v, −1)` is `Sum.inr v`. In
Lemma 2.4, Corollaries 4.6(i) and 4.12 (maps from `S^{e+1}`), Corollary 4.6(iii) (from `Sᵉ`),
Lemma 4.9 (from `Sᵈ`), Remark 4.1 (from `Sⁿ`) and Theorem 4.8 (from `S^{e+1}`), the map `g` into
the TauCeti realization is equivariant in barycentric coordinates, `g(−x)(v, ±1) = g(x)(v, ∓1)`.
`CoindexGE (BoxComplex.involution G) d` says that there is a `ℤ/2`-map from `Sᵈ` to the
realization of `B₀(G)`, the flag complex of the signed vertices `V ⊕ V`
(`Index/BoxComplex.lean`), whose faces are the sets `σ × {+1} ∪ τ × {−1}` with `σ` and `τ`
completely joined in `G`. In Remark 4.1 and Theorem 4.8 a `ℤ/2`-map `Sᵈ → B(G)` is such a map `g`
into the realization of `boxComplex G hG`.

**Labeling complexes.** For a complex `Σ` on `V` and a labeling `f`, `labelingComplex Σ f`
(the library's `TopComb.LabelingComplex.labelingComplex`) has signed faces whose two parts are
empty or faces of `Σ`, with disjoint label images. `labelingComplexZero Σ f` also contains every
nonempty finite set lying entirely on one signed side, even when its underlying vertex set is not
a face of `Σ`. Both complexes omit the empty face, following the convention of
`AbstractSimplicialComplex`.

**Graphs and families.** `neighborhoodComplex G hG` has the nonempty sets of vertices with a
common neighbor; `boxComplex G hG` has the signed sets whose two parts are empty or faces of
`N(G)` and completely joined in `G`. A family of sets is indexed, `A : V → Set α`; the faces of
`matchingComplex A` are the nonempty sets of indices whose sets are pairwise disjoint. In
`corollary_4_12` the representatives are `A (a i)` with `f (a i) = i` for `i ∈ S ∪ T`.

**Fan's theorem.** In `theorem_1_1` the indices `i₁ < ⋯ < i_{d+1}` are a strictly increasing
`i : Fin (d + 1) → Fin m`, counted from `0`. The paper's condition `y ∈ (−1)ʲ A_{i_j}` for
`j = 1, …, d + 1` reads `−y ∈ A_{i j}` for even `j` and `y ∈ A_{i j}` for odd `j`, written
`(if Even j then -y else y) ∈ C.A (i j)`.

**Local chromatic number.** `localChromaticNumber G` is the least value of `ℓ(c) + 1` over the
proper colorings `c : G.Coloring ℕ` of a finite graph `G`, where `ℓ(c)` is the largest number
`(c '' G.neighborSet v).ncard` of colors in the neighborhood of a vertex; colors in `ℕ` cover
every proper coloring of a finite graph. `theorem_4_3_coloring` gives the bound of Theorem 4.3 for
each coloring: some vertex sees at least `⌈(d + 1)/2⌉` colors.

**Kneser graphs.** A set system on `[n]` is `F : Set (Finset (Fin n))`, and "of non-empty sets"
is `∅ ∉ F`. `kneserGraph F` has the members of `F` as vertices (the type `F`), two of them
adjacent when they are different and disjoint; for nonempty sets this is disjointness. `cd F` is
the printed formula, with `sSup` for the maximum; `cd_eq_colorabilityDefect` identifies it with
`colorabilityDefect 2 F`, where the two sets are disjoint. A proper coloring with `m` colors is
`f : (kneserGraph F).Coloring (Fin m)`, with the natural order of `Fin m`. In `theorem_4_2` the
subgraph `K_{⌈c/2⌉,⌊c/2⌋}` is given by vertices `u 0, …, u (c − 1)` with
`f(u 0) < ⋯ < f(u (c − 1))`, so the `c` colors are different; every `u k` with `k` even is adjacent
to every `u l` with `l` odd, so the two sides `{u k | k even}` and `{u k | k odd}`, of `⌈c/2⌉` and
`⌊c/2⌋` vertices, carry alternating colors.

**Connectivity.** For a complex `Σ` on `V` and `W ⊆ V`, the induced subcomplex `Σ[W]` is
`Nerve.fullSub Σ.toPreAbstractSimplicialComplex W`, the precomplex of the faces of `Σ` contained
in `W`, and its polyhedron is `Nerve.Poly`. A space is `(k − 2)`-connected if `IsConnBelow (k − 1)`
holds: it is nonempty and `π_j` is trivial for `j ≤ k − 2`. The hypothesis of Lemma 4.9 and
Theorem 4.4 for `A = ∅` (`(−2)`-connected) is empty and is omitted.

**Families of sets.** A flag complex is the clique complex `CliqueConn.cliqueCx Γ W` of a graph `Γ`
on a finite vertex set `W`. The matching complex `matchingComplex B` of an indexed family
`B : V → Set α` is the clique complex of the disjointness graph `disjGraph B`. `width F` takes
values in `ℕ∞`; it is `⊤` when no finite subfamily meets every member, for instance when
`∅ ∈ F`. In `theorem_4_10` the families are `F : Fin d → Set (Set α)`, and the vertices of the
matching complex are the pairs `(i, A)` with `A ∈ Fᵢ`, labeled by `i`.

**Polytopes.** In `theorem_3_8` the faces of `P` are its nonempty faces `NonemptyFace P`, with `P`
itself as `NonemptyFace.top`, and the faces `σ₁, …, σ_k` are a function `Fin k → NonemptyFace P`.

**Masses.** `IsMass μ` says that `μ` is a probability measure on `EuclideanSpace ℝ (Fin d)`, that
`μ Kᶜ = 0` for a compact `K`, and that `μ {x | ⟨x, z⟩ = b} = 0` for `z ≠ 0`. Measures of sets are
taken as real numbers (`μ.real`). A hyperplane `H(z, b)` is a pair `(z, b)` with `z ≠ 0`.
`upperHalf z b = {x | b ≤ ⟨x, z⟩}` and `lowerHalf z b = {x | ⟨x, z⟩ ≤ b}`, for any `z`, as in
Section 5.1. `chess μ z b w` is `ρ_μ(H₁, H₂)` for `H₁ = H(z, b)` and `H₂ = H(w, 0)`, with the
closed halfspaces of Section 6.

**Triangulations.** A centrally symmetric triangulation of `Sᵈ` is a `TopComb.CSTriangulation d V`:
an abstract complex `K` on `V` with a simplicial involution `ι` and a homeomorphism
`h : |K| ≃ₜ Sᵈ` with `h(ι x) = −h x`. In `remark_2_3` a vertex `v` is the point `h v` of the
sphere, a facet is a maximal face of `K`, and the index `i_v` is `C.firstIndex (h v)`.

**Colorful coverings.** A colorful family of coverings is
`A : Fin k → Fin (M + 1) → Set (Sphere n)`, with the color `j` first and the index `i` second, so
`A j i` is `A_i^{(j)}`. In Theorem 2.6 and Remark 2.7(2) there are `d + 1 = e + 2` colors on
`S^{e+1}`, and each color covers in the sense of `AntipodalCover`:
`∀ j y, ∃ i, y ∈ A j i ∨ −y ∈ A j i`. In Corollaries 3.2 and 3.3 the sets of each color cover `Sᵈ`
themselves, `∀ j y, ∃ i, y ∈ A j i`, as printed. Different point sets `X^{(j)}` are
`x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ`; `ColorfulRadon x S T ι` says that the sets `S`, `T` of
colors are disjoint and `conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T}` is nonempty. For
one point set, `π : Fin (M + 1) → Fin (e + 2)` assigns colors to the indices and is injective on
`S ∪ T`. `IsGenericFamily X` says that every Radon pair of the family `X` involves at least `e + 2`
of its members. In `remark_2_7_2` this is assumed for the family of all points `x_i^{(j)}`,
indexed by the pairs `(j, i)`; then the colors used form a partition `S ⊔ T` of `[d + 1]`.

**Colorful coverings of `Sᵈ × S^{d−1}`.** In Theorems 6.4 and 6.5, `d = 2ᵗ`, the `2d` colors are
`Fin (2 * 2 ^ t)` and the points lie in `ℝ^{2d−2}`. The hypothesis
`A_i^{(j)} ∩ g₁A_i^{(k)} = A_i^{(j)} ∩ g₂A_i^{(k)} = ∅` for `j ≠ k` reads
`v ∈ A j i → g₁ v ∉ A k i ∧ g₂ v ∉ A k i`, and the orbits of the sets of each color cover. The
group elements `α(i)` and `β(i)` are read through `act₁₂` and `act₀₃`, as in Theorem 6.2.

**Fan families.** A pair `(σ, τ)` of index sets stands for the face `σ ∪ −τ` of
`(Δ_{m−1})^{*2}_Δ`, and a family is `K : Set (Finset (Fin (M + 1)) × Finset (Fin (M + 1)))`.
`IsFan d K` is the conclusion of Theorem 7.1: every `AntipodalCover d M` has disjoint
`(σ, τ) ∈ K` with `⋂_{i∈σ} Aᵢ ∩ ⋂_{i∈τ} (−Aᵢ) ≠ ∅`. `UpClosed K` says that `K` contains every
face containing a face of `K`, and `SwapInvariant K` that `K` is invariant under
`σ ∪ −τ ↦ τ ∪ −σ`. For such `K` the faces not in `K` form a subcomplex, and the realization of its
barycentric subdivision `K^c` is the union of these faces,
`complSpace K = {z ∈ ∂◇ | (posSupp z, negSupp z) ∉ K}`. A `ℤ/2`-map into or out of `K^c` is a
continuous odd map, and a `ℤ/2`-map `K^c → S^{d−1}` is a continuous odd map `K^c → ℝᵈ ∖ {0}`.
`HasSphereMap n X` says that there is a `ℤ/2`-map `Sⁿ → X`, and `IsTidy X` that for the largest
such `n` there is a `ℤ/2`-map `X → Sⁿ`. In Theorem 7.3 the points are
`x : Fin (M + 1) → Fin e → ℝ` with `d = e + 1`; `IsRadon x S T` says that `S`, `T` are disjoint
with intersecting convex hulls, `IsGeneric x` that every Radon pair involves at least `d + 1`
points, and `IsMinimalRadon x A B` that no proper subpair of `(A, B)` is a Radon pair.

## Differences from the paper

**Remark 2.3.** `remark_2_3` holds for any points `x₀, …, x_M`, not only for generic ones.
The count of Remark 2.3, `remark_2_3_count`, assumes in addition that `Σ` is fine relative to
the cover: no face of `Σ` has a vertex `v ∈ Aᵢ` and a vertex `w ∈ −Aᵢ` with `i` the first index
of both `v` and `w` (`AntipodalCover.IsFine`). This makes the labelling generic, as Theorem 2.2
requires: a face with at most `d` vertices capturing `0` would give, by Lemma 2.1, a Radon pair
of at most `d` points. Without it, a face can carry the labels `(xᵢ, 1)` and `(−xᵢ, −1)`, whose
convex hull contains `0`. The hypothesis holds for every triangulation whose faces have diameter
less than the distance between `Aᵢ` and `−Aᵢ` for all `i`, as in the proof of Theorem 1.2. This
version is confirmed by the author.

**Lemma 2.4.** `lemma_2_4` does not assume that `(v, +1) ↦ (v, −1)` induces a simplicial action
on `Λ`; it needs only the map `g` that is equivariant in barycentric coordinates. With such an
action, this is equivariance in the usual sense.

**Theorem 2.6.** The proof gives a colorful Radon pair: disjoint sets `S`, `T` of colors, an
index `ι j` for each color, `conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T} ≠ ∅`, and
`ι(S) ∩ ι(T) = ∅`. One index can occur for two colors on the same side, with two different points
when the `X^{(j)}` differ. `theorem_2_6` states this form for different point sets, and
`theorem_2_6_eq` the printed form for one point set, where a repeated index on one side is
dropped. This version is confirmed by the author. The hypothesis `A_i^{(j)} ∩ (−A_i^{(ℓ)}) = ∅` is
used only for `j ≠ ℓ` (`CrossDisjoint`).

**Corollary 3.3.** `corollary_3_3` assumes `d ≥ 1`, as the paper implicitly does, as the cited
uncolored result does: for `d = 0` the printed form does not hold (`corollary_3_3_zero`; for
`m = 2`, three colors and `A_0^{(j)} = {1}`, `A_1^{(j)} = {−1}` on `S⁰`, no point lies in two of
the sets with different indices). The formal proof uses a different argument: the antipodal
coincidence theorem for maps of spheres into complexes (E. V. Shchepin, 1974; J. Jaworowski, 2000;
see also H. Hopf, 1937), as Chase, Chornomaz, Moran and Yehudayoff do for the uncolored statement
(arXiv:2311.01599), through `TopComb.AntipodalCoincidence.exists_rainbow`. The signed pattern of
the paper's argument through Corollary 3.1 is `corollary_3_3_signed`. This convention is confirmed
by the author.

**Example 3.5.** The covering used in the proof consists of the sets where one of the functions
`y₀, …, y_{2d+1}, −∑ⱼ yⱼ` on `S^{2d+1}` has the largest absolute value, in place of the balls of
the paper.

**Remark 4.1.** `remark_4_1` assumes, as Example 4.5, that `G` has no isolated vertex (`hG`). The
paper obtains the map `S^{d+1} → B₀(G)` by suspending, through the cited equivariant homotopy
equivalence of `B₀(G)` with the suspension of `B(G)`. The formal proof first maps `Sᵈ` into the part
of `B₀(G)` where each half carries the weight `1/2` (`BoxB.exists_balanced_map`), using that each
nonempty half of a face of `B(G)` has a common neighbor, and suspends that map. This reading is
confirmed by the author.

**Theorem 4.3.** `theorem_4_3` assumes `d ≥ 1` (an equivariant map from `S^{e+1}`, `d = e + 1`),
as the paper implicitly does: Remark 4.7 places the colors in `ℝ^{d−1}`. This convention is
confirmed by the author.

**Theorem 4.4.** `theorem_4_4` takes `d = e + 1` labels, so `d ≥ 1`, as the paper implicitly
does: for `d = 0` the face in the conclusion is empty, and the faces of an
`AbstractSimplicialComplex` are nonempty. The complex is finite, as the paper implicitly assumes.
This convention is confirmed by the author.

**Example 4.5.** Every vertex of an `AbstractSimplicialComplex` is a face, so `example_4_5`
assumes that `G` has no isolated vertex (`hG`). Isolated vertices are vertices of neither `N(G)`
nor `B(G)` in the paper. The conclusion that `N(G)` has no rainbow face is proved in the stronger
form that no face of `N(G)` uses all colors. This convention is confirmed by the author.

**Corollary 4.6(ii).** The conclusion `S ∩ T = ∅` uses that `f` is a proper coloring of `G`, as
in the proof, which applies part (i) to `B₀(G) ⊆ Λ₀(N(G), f)`. `corollary_4_6_ii` takes a proper
coloring `f` and gives the printed conclusion. `corollary_4_6_ii_of_map` takes any
`f : V → [m]` and gives the conclusion without `S ∩ T = ∅` (for a constant `f`, `S = T`). This
reading is confirmed by the author.

**Corollary 4.6(iii).** The paper states part (iii) for a `ℤ/2`-map into `Λ₀(Σ, f)`. The
statement holds for `Λ(Σ, f)` (`corollary_4_6_iii`), which is what Lemma 4.9 provides for the
topological Hall theorem; for `Λ₀(Σ, f)` it does not: for `d = 2` and `Σ` two isolated vertices
`a`, `b` labeled `1`, `2`, the complex `Λ₀(Σ, f)` is the 4-cycle `(a, +1)(b, +1)(a, −1)(b, −1)`
with the antipodal action, so there is a `ℤ/2`-map `S¹ → Λ₀(Σ, f)`, while no face of `Σ` carries
both labels. The proof applies the Borsuk–Ulam theorem to the differences of the label weights,
in place of the cone over `Σ` and part (i). This correction is confirmed by the author. As in
Theorem 4.4, `corollary_4_6_iii` takes `d = e + 1 ≥ 1` labels. This convention is confirmed by the
author.

**Theorem 4.8.** `theorem_4_8` assumes `d ≥ 1` (a `ℤ/2`-map from `S^{e+1}`, `d = e + 1`): for `d =
0` the printed bound does not hold (`theorem_4_8_zero`: the graph `K₂` has a `ℤ/2`-map `S⁰ → B(K₂)`,
and `ψ(K₂) = 2 < 3`). It assumes, as Example 4.5, that `G` has no isolated vertex. The paper cites
the theorem and notes that its proof relies on the uncolored form of Corollary 3.3. The formal proof
takes the map of `BoxB.exists_balanced_map` and the closed sets of points where a color carries the
weight at least `1/(2|V|)` on the `+1` half; they cover `Sᵈ` and contain no pair of antipodes, so
`⌊d/2⌋ + 2` of them meet by the theorem of Chase, Chornomaz, Moran and Yehudayoff
(`TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover`), and a vertex of the `−1`
half at the common point sees all these colors. This reading is confirmed by the author.

**Lemma 4.9.** In the formal proof the subcomplex of `Λ(Σ, f)` induced on `f̃⁻¹(Ã)` is the join
`Σ[f⁻¹(A₊)] ∗ Σ[f⁻¹(A₋)]` of the subcomplexes induced on the labels of `Ã` with sign `+1` and
with sign `−1` (`TopologicalHall.carrier_eq_poly`); it is `(|A| − 2)`-connected by the
connectivity of joins (`TopologicalHall.isConnBelow_carrier`), which supplies the details of the
extension step. The vertex type is in `Type`, as in the library's connectivity of joins; the same
holds in Lemma 4.11 and Theorems 4.4 and 4.10.

**Theorem 4.10.** `theorem_4_10` assumes that the families `F₁, …, F_d` are finite, as the paper
implicitly does; so does `lemma_4_11_matching` (a family indexed by a finite type). This
convention is confirmed by the author.

**Lemma 4.11.** The condition "every `2k − 2` vertices of `Σ` have a common neighbor" is read for
`2k − 2` vertices that need not be distinct, that is, for every set of at most `2k − 2` vertices;
for complexes with at least `2k − 2` vertices the two readings agree. `lemma_4_11` assumes it for
the flag complex of a graph on a finite vertex set. This reading is confirmed by the author.

**Example 5.2.** For `d + 1` masses the paper assumes that no hyperplane meets the supports of all
`μᵢ`, and uses that then for every hyperplane some `μᵢ` lies entirely on one side.
`example_5_2_separated` assumes the latter: for every hyperplane `H` some `i` has `μᵢ(H⁺) = 1` or
`μᵢ(H⁻) = 1`.

For `d + 2` masses with the same hypothesis, the paper states that there is "a hyperplane that
leaves any `⌈(d + 2)/2⌉` masses to the positive side". `example_5_2_fan` formalizes this in the
form that the argument proves, Theorem 1.1 for the sets of Corollary 5.1 with `c = 1` and the
points on the moment curve: for every ordering of the masses there are indices
`i₁ < ⋯ < i_{d+1}` and a hyperplane `H` with `μ_{i_k}` entirely on the `(−1)ᵏ` side of `H`, so
`⌈(d + 1)/2⌉` masses on one side and `⌊(d + 1)/2⌋` on the other, alternating. The ordering is a
permutation `σ` of the indices, and in Lean the indices are `i 0 < ⋯ < i d`, with `μ_{σ (i k)}`
on the negative side for even `k`. Two examples for `d = 1`, with the uniform measures on
intervals of the line, show why the literal readings need this form. Read for every set of
`⌈(d + 2)/2⌉ = 2` masses, the statement does not hold for `[0, 1]`, `[2, 3]`, `[4, 5]`: no point
separates the first and third interval from the second. Read for some set, it does not hold for
`[0, 2]`, `[1, 3]`, `[2.5, 4]`: every point of `(0, 4)` lies inside one of the intervals, so no
point leaves two intervals to one side and the third interval to the other. This reading is
confirmed by the author.

**Corollary 5.3.** As printed, the hypothesis asks, for every hyperplane `H` and every color `j`,
for an `ℓ` with `μ_ℓ^{(j)}(H⁺) − μ_ℓ^{(j)}(H⁻) ≥ c` or a `k` with
`μ_k^{(j)}(H⁻) − μ_k^{(j)}(H⁺) ≥ c`, but not both. No masses satisfy it
(`corollary_5_3_hypothesis_empty`): the parameters `H` of the first alternative and those
of the second form two disjoint closed sets that cover the connected sphere of parameters, and
both are nonempty. `corollary_5_3` assumes instead the covering condition of Corollary 5.1 for
every color, some `ℓ` with `|μ_ℓ^{(j)}(H⁺) − μ_ℓ^{(j)}(H⁻)| ≥ c`, and the condition that
Theorem 2.6 needs: no `H`, index `i` and colors `j ≠ ℓ` have both
`μ_i^{(j)}(H⁺) − μ_i^{(j)}(H⁻) ≥ c` and `μ_i^{(ℓ)}(H⁻) − μ_i^{(ℓ)}(H⁺) ≥ c`. This correction is
confirmed by the author.

**Theorem 6.3.** The hyperplane `H₂` passes through the origin, as in the proof: `theorem_6_3`
assumes the hypothesis only for pairs `H₁`, `H₂ = H(w, 0)`, and its conclusion provides `H₂` of
this form. This reading is confirmed by the author.

**Theorem 6.5.** As in Corollary 5.3, the printed hypothesis, with the alternatives
`ρ_{μ_ℓ^{(j)}}(H₁, H₂) ≥ c` for some `ℓ` and `ρ_{μ_k^{(j)}}(H₁, H₂) ≤ −c` for some `k`
exclusive, holds for no masses (`theorem_6_5_hypothesis_empty`): for a fixed `H₂` they
split the connected sphere of parameters of `H₁`. `theorem_6_5` assumes the covering condition
`|ρ_{μ_ℓ^{(j)}}(H₁, H₂)| ≥ c` for some `ℓ` and every color `j`, and the condition that Theorem 6.4
needs: no pair `(H₁, H₂)`, index `i` and colors `j ≠ k` have both `ρ_{μ_i^{(j)}}(H₁, H₂) ≥ c` and
`ρ_{μ_i^{(k)}}(H₁, H₂) ≤ −c`. The hyperplane `H₂` passes through the origin, as in Theorem 6.3,
and `c` is any real number. This correction is confirmed by the author.

**Theorem 7.1.** The paper assumes a `ℤ/2`-equivariant subcomplex `K ⊆ (Δ_{m−1})^{*2}_Δ` with
`K = f⁻¹(0)` for a `ℤ/2`-map `f : (Δ_{m−1})^{*2}_Δ → ℝᵈ`, and concludes that `K` is Fan for `Sᵈ`.
`theorem_7_1` takes any set `K` of pairs of index sets, a map `f` on the boundary of the
crosspolytope that is continuous and odd there, and assumes only that every zero `z` of `f`
satisfies `(posSupp z, negSupp z) ∈ K`. For every `AntipodalCover d M` it provides disjoint
`(σ, τ) ∈ K` with `⋂_{i∈σ} Aᵢ ∩ ⋂_{i∈τ} (−Aᵢ) ≠ ∅`, which is the Fan property.

**Theorem 7.2.** The paper takes a subcomplex `K` of `(Δ_{m−1})^{*2}_Δ`. `theorem_7_2_fan` and
`theorem_7_2_not_fan` take `K` closed under enlarging faces, as the families of Radon pairs in
Theorems 1.2 and 7.3 are, and `K^c` the union of the faces not in `K` (see "Fan families"); the
first part also takes `K` invariant under the antipodal map. For such `K` the faces not in `K`
form a subcomplex, whose barycentric subdivision is `K^c`. This reading is confirmed by the
author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Haxell's matching criterion for finite families of nonempty links of size at most s. Every transversal for the links of k selected families must have more than (2s − 1)(k − 1) points for each nonempty selection. | `matching_connectivity_of_transversals`, `haxell_matching` | [`Haxell.lean`](FanCovering/Haxell.lean) |
| For d + 1 orders on a finite closed antipode-free cover of Sⁿ, there is an alternating pattern, monotone in each order, of length L with L^(2^d) ≥ n + 2; signed coverage alone gives n + 1. Proved here; it sharpens the lower bound of Chornomaz (arXiv:2507.22184v1, Theorems 2 and 3). | `SeveralOrders.closed_cover`, `SeveralOrders.signed_cover` | [`SeveralOrders.lean`](FanCovering/SeveralOrders.lean) |
| Matching examples and exact thresholds for both covering hypotheses in the several-orders problem of Chornomaz. | `SeveralOrders.closed_cover_iff`, `SeveralOrders.signed_cover_iff` | [`SeveralOrdersSharp.lean`](FanCovering/SeveralOrdersSharp.lean) |
| Radon pairs on the moment curve alternate (Gale's evenness condition) | `TopComb.MomentCurve.exists_strictMono_alternating` | [`Convex/MomentRadon.lean`](../../lib/TopComb/Convex/MomentRadon.lean) |
| Equivariant maps with connected carriers, built face by face | `TopComb.CarrierExtension.exists_equivariant` | [`Index/CarrierExtension.lean`](../../lib/TopComb/Index/CarrierExtension.lean) |
| Proof of Theorem 2.5, covering theorem for odd maps | `TopComb.exists_pattern_of_odd` | [`Index/Crosspolytope.lean`](../../lib/TopComb/Index/Crosspolytope.lean) |
| Coverings of `Sᵐ × S^q` for disjoint binary digits | `exists_pattern_product` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 2.6 for coverings of `S^{e+1}` without cross-disjointness | `colorful_pattern` | [`Colorful.lean`](FanCovering/Colorful.lean) |
| Colorful coverings of `Sᵐ × S^q` for disjoint binary digits | `colorful_product_pattern`, `colorful_product` | [`ColorfulProduct.lean`](FanCovering/ColorfulProduct.lean) |
| Corollary 3.3 with `d + 1` of the colors | `TopComb.AntipodalCoincidence.exists_rainbow` | [`AntipodalCoincidence/Rainbow.lean`](../../lib/TopComb/AntipodalCoincidence/Rainbow.lean) |
| The antipodal coincidence theorem for maps of spheres into complexes | `TopComb.AntipodalCoincidence.exists_antipodal_coincidence` | [`AntipodalCoincidence/Theorem.lean`](../../lib/TopComb/AntipodalCoincidence/Theorem.lean) |
| The staircase triangulation of a product of two order complexes | `TopComb.Staircase.stair_isChainWeight`, `continuous_stair`, `stair_map` | [`Simplicial/Staircase.lean`](../../lib/TopComb/Simplicial/Staircase.lean) |
| Continuity of masses of halfspaces and quadrants | `continuous_measureReal_setOf_forall_nonneg` | [`Masses.lean`](FanCovering/Masses.lean), [`MassPartition/HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| A `ℤ/2`-map `Sⁿ → B(G)` gives one into the part of `B₀(G)` where each half has weight `1/2` | `BoxB.exists_balanced_map` | [`LocalChromatic.lean`](FanCovering/LocalChromatic.lean) |
| Ky Fan (1982), evenly distributed families on the sphere, with colors in a finite set, and the finite coloring theorem | `theorem_1`, `theorem_2` | [`EvenDistribution.lean`](FanCovering/EvenDistribution.lean) |
| Simonyi–Tardos ([Zig-zag theorem, §3.3](https://arxiv.org/abs/math/0407075)). If the coindex of `B₀(G)` is at least `t − 1`, every proper coloring of a finite graph `G` by a linearly ordered set contains a complete bipartite subgraph on `t` distinctly colored vertices. In increasing order of color the vertices alternate between the two sides. | `zigzag` | [`Zigzag.lean`](FanCovering/Zigzag.lean) |
| Simonyi–Tardos ([Theorem 3](https://arxiv.org/abs/math/0512019)). Given `d + 1` colors and coindex at least `d` for `B₀(G)`, every prescribed bipartition of the colors occurs on a complete bipartite subgraph with one vertex of each color. | `prescribed_bipartition` | [`PrescribedBipartition.lean`](FanCovering/PrescribedBipartition.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Index/Crosspolytope.lean`: the covering map of a closed antipodal covering, the limit
  `ε → 0` (`TopComb.exists_of_forall_thickening`), the join map of a simplex
  (`TopComb.simplexJoinMap`, `TopComb.simplexJoinMap_eq_zero`), the radial projection
  `TopComb.crossNormalize` and the covering theorem for odd maps (`TopComb.exists_pattern_of_odd`);
* `TopComb/BorsukUlam.lean`: the Borsuk–Ulam theorem (`TopComb.BorsukUlam.exists_zero_of_odd`),
  spheres and the antipodal map;
* `TopComb/MassPartition/HalfSpace.lean`: half-space definitions and continuity of the masses
  of regions defined by finitely many sign conditions, and affine replacements of degenerate
  half-space pairs for bounded supports;
* `TopComb/Index/Products/Hopf.lean`: Hopf's theorem for two spheres with disjoint binary digits
  (`TopComb.hopf`);
* `TopComb/Index/BoxComplex.lean` and `Index/Sphere.lean`: the box complex `B₀(G)` and
  `TopComb.CoindexGE`; `Index/BoxCone.lean`: the radial part `‖y‖ f(y/‖y‖)` of a map into
  `B₀(G)` (`TopComb.BoxComplex.radialPart`, `headPart`), for Remark 4.1;
* `TopComb/Index/BoxComplexRadon.lean`: the topological Radon theorem behind Lemma 2.4 and
  Corollary 4.6(ii) (`TopComb.exists_convexHull_meet_of_odd`) and for the box complex
  (`TopComb.BoxComplex.exists_complete_convexHull_meet`), for Corollary 4.6(ii) and Theorems 4.2
  and 4.3;
* `TopComb/Index/KneserBoxComplex.lean`: a `ℤ/2`-map `S^{c−1} → B₀(KG(F))` for `cd(F) ≥ c`
  (`TopComb.BoxComplex.coindexGE_kneserGraph`) and the printed form of the colorability defect
  (`TopComb.isGreatest_card_union_colorabilityDefect`), for Theorem 4.2; with
  `Kneser/Family.lean` (`TopComb.kneserGraph`) and `Kneser/ColorabilityDefect.lean`
  (`TopComb.colorabilityDefect`);
* `TopComb/Embedding/Complexes.lean`: the join of three-point spaces
  (`TopComb.Embedding.threeJoin`, `threeJoin_eq_rainbowComplex`);
* `TopComb/Prescribable/Defs.lean`, `Exact.lean` and `Complex.lean`: faces of the simplex,
  linear maps of the simplex (`TopComb.affMap`, `TopComb.affMap_image_face`), padding of faces
  (`TopComb.exists_pad`) and polyhedra of subcomplexes;
* `TopComb/Tverberg/Constraints/Crosspolytope.lean`: the boundary of the crosspolytope;
* `TopComb/Convex/MomentCurve.lean` and `Convex/MomentRadon.lean`: the moment curve and its
  alternating Radon pairs (`TopComb.MomentCurve.exists_alternating`,
  `TopComb.MomentCurve.exists_strictMono_alternating`), for Theorems 1.1, 4.2 and 4.3;
* `TopComb/Index/LabelingComplex.lean`, `Index/CarrierExtension.lean` and
  `Index/TopologicalHall.lean`: Corollary 4.6(iii), Lemma 4.9 and the topological Hall theorem;
  in `Index/TopologicalHall.lean` also the boundary of the crosspolytope as a complex
  (`TopComb.TopologicalHall.crossCx`) and the radial map from the sphere (`crossPoint`), for
  Theorems 2.6 and 6.4;
* `TopComb/Connectivity/Join.lean` and `Connectivity/CliqueConn.lean`: the connectivity of joins
  and Meshulam's theorem (`TopComb.isConnBelow_cliqueCx_meshulam`), for Lemmas 4.9 and 4.11;
* `TopComb/Polytope/ColorfulKomiya.lean`: the colorful polytopal KKMS theorem
  (`TopComb.Polytope.colorful_komiya`), for Theorem 3.8;
* `TopComb/Simplicial/CSTriangulation.lean`: centrally symmetric triangulations of spheres, for
  Theorem 2.2 and Remark 2.3; `Simplicial/SphereFaces.lean`: their faces have at most `d + 1`
  vertices (`TopComb.CSTriangulation.card_le`), for Theorem 2.2;
* `TopComb/Index/BorsukDegree.lean`: an odd map `Sᵈ → ℝᵈ` that is injective near its finitely
  many zeros has `2k` zeros with `k` odd (`TopComb.BorsukDegree.exists_odd_ncard_zeros_eq_two_mul`),
  from Borsuk's odd-degree theorem for the Brouwer degree
  (`BrouwerDegree.brouwerDegree_odd_of_odd_on`, vendored from google-deepmind/formal-papers) and
  the parity of the degree at local homeomorphisms (`TopComb.odd_brouwerDegree_iff`), for
  Theorem 2.2;
* `TopComb/Simplicial/FineSubdivision.lean`: fine equivariant subdivisions by iterated barycentric
  subdivision (`TopComb.FineSubdivision.hasFineSubdivision`) and the separation of closed sets
  with empty intersection (`TopComb.FineSubdivision.exists_sep`, `exists_sep_of_embedding`), for
  Theorems 2.6 and 6.4;
* `TopComb/Simplicial/Staircase.lean`: the staircase triangulation of a product of two order
  complexes, for Theorem 6.4;
* `TopComb/AntipodalCoincidence/`: the antipodal coincidence theorem for maps of spheres into
  complexes (`TopComb.AntipodalCoincidence.exists_antipodal_coincidence`) and rainbow points of
  cross-disjoint coverings (`TopComb.AntipodalCoincidence.exists_rainbow`), for Corollary 3.3;
  the theorem of Chase, Chornomaz, Moran and Yehudayoff on antipode-free closed covers
  (`TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover`), for Theorem 4.8;
* `TopComb/Coupled/Coindex.lean`: antipodal points of a sphere are distinct
  (`TopComb.Coupled.sphere_ne_neg`), for Theorem 2.6 and Corollary 3.3;
* `TopComb/Tverberg/LinearRadon.lean`: affine dependences (`TopComb.IsAffRel`), for Theorem 7.3;
* TauCeti's realizations of abstract simplicial complexes, their maps and the ball model of a
  closed simplex, for Lemmas 2.4 and 4.9, Corollaries 4.6 and 4.12 and Theorems 2.6 and 6.4.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audits
[`Crosspolytope.lean`](../../lib/Audit/Crosspolytope.lean),
[`MomentRadon.lean`](../../lib/Audit/MomentRadon.lean),
[`LabelingComplex.lean`](../../lib/Audit/LabelingComplex.lean),
[`KneserBoxComplex.lean`](../../lib/Audit/KneserBoxComplex.lean),
[`TopologicalHall.lean`](../../lib/Audit/TopologicalHall.lean),
[`HalfSpace.lean`](../../lib/Audit/HalfSpace.lean),
[`BorsukDegree.lean`](../../lib/Audit/BorsukDegree.lean) (Borsuk's odd-degree theorem and the
faces of a triangulated sphere),
[`JoinSphere.lean`](../../lib/Audit/JoinSphere.lean) (fine subdivisions and the separation of
closed sets), [`Staircase.lean`](../../lib/Audit/Staircase.lean) (the staircase map and
centrally symmetric triangulations) and
[`AntipodalCoincidence.lean`](../../lib/Audit/AntipodalCoincidence.lean) (the antipodal
coincidence theorem and rainbow points) in `../../lib/Audit/`, and replays the library modules
`TopComb.Tverberg.Constraints.Crosspolytope`, `TopComb.Index.Crosspolytope`,
`TopComb.Convex.MomentRadon`, `TopComb.Index.LabelingComplex`, `TopComb.Index.KneserBoxComplex`,
`TopComb.Index.CarrierExtension`,
`TopComb.Index.TopologicalHall`, `TopComb.MassPartition.HalfSpace`,
`TopComb.Simplicial.CSTriangulation`, `TopComb.Simplicial.SphereFaces`,
`PaperLib.Analysis.BrouwerDegree.Borsuk`, `TopComb.Index.BorsukDegree`,
`TopComb.Simplicial.FineSubdivision`, `TopComb.Simplicial.Staircase` and the ten modules
`TopComb.AntipodalCoincidence.*`. The replay
uses [`KernelReplay.lean`](KernelReplay.lean), which calls the `replayFromImports` routine of the
installed `leanchecker` directly, one module per process; this driver is not imported by any
mathematical module.

## Layout

```
FanCovering/Defs.lean                   antipodal coverings, the (ℤ/2)²-action on Sᵈ × S^{d−1}
FanCovering/Haxell.lean                         Transversal bound for disjoint representatives
FanCovering/SeveralOrders.lean                  Alternating patterns for several orders
FanCovering/SeveralOrdersSharp.lean             Sharpness for both covering hypotheses
FanCovering/Radon.lean                  Lemma 2.1, images of faces under linear maps
FanCovering/Main.lean                   Theorems 1.2, 2.5 and 7.1
FanCovering/Product.lean                Theorems 6.1 and 6.2
FanCovering/Corollaries.lean            Corollaries 3.7 and 3.9, Remark 3.10
FanCovering/Examples.lean               Examples 3.4–3.6
FanCovering/Masses.lean                 masses, Corollary 5.1, Example 5.2, Theorem 6.3
FanCovering/Labeling.lean               Lemma 2.4, Corollary 4.6(ii)
FanCovering/LabelingComplex.lean        labeling complexes, Example 4.5, Corollaries 4.6(i) and 4.12
FanCovering/Cyclic.lean                 Theorems 1.1 and 4.3, the local chromatic number
FanCovering/Zigzag.lean                 Theorem 4.2, the colorability defect
FanCovering/TopologicalHall.lean        Corollary 4.6(iii), Lemmas 4.9, 4.11, Theorems 4.4, 4.10
FanCovering/Komiya.lean                 Theorem 3.8
FanCovering/Triangulation.lean          Remark 2.3, existence part
FanCovering/OddLabeling.lean            Theorem 2.2, the count of Remark 2.3
FanCovering/LocalChromatic.lean         the box complex B(G): Remark 4.1, Theorem 4.8
FanCovering/Colorful.lean               Theorem 2.6, Remark 2.7(2)
FanCovering/ColorfulCorollaries.lean    Corollaries 3.1–3.3
FanCovering/ColorfulMasses.lean         Corollary 5.3
FanCovering/ColorfulProduct.lean        Theorem 6.4, colorful coverings of products of spheres
FanCovering/ColorfulProductMasses.lean  Theorem 6.5
FanCovering/Fan.lean                    Theorems 7.2 and 7.3, tidy spaces
Audit.lean                              statements and axiom checks
KernelReplay.lean                       kernel replay of one module, run by scripts/verify.sh
scripts/verify.sh                       verification of this package
FanCovering/EvenDistribution.lean               Even distribution and alternating intersections
FanCovering/PrescribedBipartition.lean          Prescribed color classes on the two sides
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
