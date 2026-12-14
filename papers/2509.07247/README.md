# Covering and labeling generalizations of the Borsuk–Ulam theorem

> F. Frick, Z. Wellner, *Covering and labeling generalizations of the Borsuk–Ulam theorem*,
> [arXiv:2509.07247](https://arxiv.org/abs/2509.07247).

For closed sets `A₁, …, A_m ⊆ Sᵈ` with `Aᵢ ∩ (−Aᵢ) = ∅` whose copies `±Aᵢ` cover `Sᵈ`, and for
`m` points in `ℝ^{d−1}`, some Radon pair `(S, T)` of the points has
`⋂_{i∈S} Aᵢ ∩ ⋂_{i∈T} (−Aᵢ) ≠ ∅`. The formalization follows version 1 of the paper
([arXiv:2509.07247v1](https://arxiv.org/abs/2509.07247v1)) and covers Theorems 1.1 and 1.2,
Lemmas 2.1 and 2.4, Theorem 2.5, Examples 3.4–3.6, Corollary 3.7, Theorem 3.8, Corollary 3.9,
Remark 3.10, Theorems 4.3 and 4.4, Example 4.5, Corollary 4.6, Remark 4.7 for Theorem 4.3,
Lemma 4.9, Theorem 4.10, Lemma 4.11, Corollary 4.12, Corollary 5.1, Example 5.2 for `d` and for
`d + 1` masses, Theorems 6.1–6.3 with the consequence of Theorem 6.3 for `m = 2d − 1`, and
Theorem 7.1. The other results are listed under "Not formalized".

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
| Lemma 2.4, labeled faces of `ℤ/2`-complexes | `lemma_2_4` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Theorem 2.5, continuous maps of the simplex | `theorem_2_5` | [`Main.lean`](FanCovering/Main.lean) |
| Example 3.4, Radon and topological Radon | `capCover`, `example_3_4_radon`, `example_3_4` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.5, van Kampen's theorem | `example_3_5`, `example_3_5_points` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.6, Flores's theorem: two disjoint faces with meeting images; no injective map | `example_3_6`, `example_3_6_not_injOn` | [`Examples.lean`](FanCovering/Examples.lean) |
| Corollary 3.7, odd maps without common zero | `corollary_3_7` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Theorem 3.8 (Komiya, cited) | `theorem_3_8` | [`Komiya.lean`](FanCovering/Komiya.lean) |
| Corollary 3.9, equivariant KKM | `corollary_3_9` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Remark 3.10, every sign pattern for `m = d + 1` | `remark_3_10` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Theorem 4.3 (Simonyi–Tardos, cited), derived in Remark 4.7: the local chromatic number | `theorem_4_3`, `theorem_4_3_coloring` | [`Cyclic.lean`](FanCovering/Cyclic.lean) |
| Theorem 4.4 (topological Hall theorem; Aharoni–Haxell, Meshulam, cited), derived from Lemma 4.9 and Corollary 4.6(iii) | `theorem_4_4` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Example 4.5, `N(G)` has no colorful face and `B(G) ⊆ Λ(N(G), f)` | `example_4_5` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(i), labeled faces with intersecting hulls | `corollary_4_6_i` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(ii), colorings and the box complex `B₀(G)` | `corollary_4_6_ii`, `corollary_4_6_ii_of_map` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Corollary 4.6(iii), a face with all labels | `corollary_4_6_iii` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Lemma 4.9, equivariant maps into `Λ(Σ, f)` from connectivity | `lemma_4_9` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Theorem 4.10 (Aharoni–Haxell, cited), derived from Theorem 4.4 and Lemma 4.11 | `theorem_4_10` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Lemma 4.11, flag complexes and matching complexes of families of large width | `lemma_4_11`, `lemma_4_11_matching` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| Corollary 4.12, systems of disjoint representatives with intersecting hulls | `corollary_4_12` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 5.1, halfspace partitions of masses | `corollary_5_1` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, the ham sandwich theorem | `example_5_2` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, `d + 1` masses are well separated | `example_5_2_separated` | [`Masses.lean`](FanCovering/Masses.lean) |
| Theorem 6.1 (Ramos, cited) | `theorem_6_1`, `theorem_6_1_zero` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.2, coverings of `Sᵈ × S^{d−1}` | `theorem_6_2` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.3, chessboard partitions | `theorem_6_3` | [`Masses.lean`](FanCovering/Masses.lean) |
| After Theorem 6.3, chessboard partitions of `2d − 1` masses | `theorem_6_3_chessboard` | [`Masses.lean`](FanCovering/Masses.lean) |
| Theorem 7.1, zero sets of equivariant maps | `theorem_7_1` | [`Main.lean`](FanCovering/Main.lean) |

**Not formalized:** Theorem 2.2 and the count in Remark 2.3, which need the degree of maps
between spheres; the existence part of Remark 2.3, which needs a centrally symmetric
triangulation of `Sᵈ`;
Remark 4.1 (Csorba, cited), the equivariant homotopy equivalence of `B₀(G)` with the suspension
of `B(G)`, which no proof uses; Theorem 4.2 (Simonyi–Tardos, cited) and its derivation in
Remark 4.7, which needs an equivariant map from `S^{c−1}` to the box complex of a Kneser graph
with colorability defect `c`; Theorem 4.8 (Simonyi–Tardos–Vrećica, cited), which the paper does
not derive; the colorful results Theorem 2.6, Remark 2.7, Corollaries 3.1–3.3 and 5.3, Theorems
6.4 and 6.5, which need a colorful form of the covering argument; the statement of Example 5.2 on
`d + 2` masses not pierced by a hyperplane, which needs point sets with prescribed Radon pairs;
Theorems 7.2 and 7.3, which need maps into the barycentric subdivision of `(Δ_{m−1})^{*2}_Δ`.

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
| local chromatic number `ψ(G)` | `localChromaticNumber` | [`Cyclic.lean`](FanCovering/Cyclic.lean) |
| induced subcomplex `Σ[W]` | `TopComb.Nerve.fullSub` | [`Nerve/MappingCylinder.lean`](../../lib/TopComb/Nerve/MappingCylinder.lean) |
| `X` is `(k − 2)`-connected | `TopologicalSpace.IsConnBelow (k − 1) X` | [`GroupComplexity.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/GroupComplexity.lean) |
| flag complex of a graph | `TopComb.CliqueConn.cliqueCx` | [`Connectivity/CliqueConn.lean`](../../lib/TopComb/Connectivity/CliqueConn.lean) |
| width `w(F)` of a family of sets | `width` | [`TopologicalHall.lean`](FanCovering/TopologicalHall.lean) |
| polytope, its nonempty faces | `Convex.IsPolytope`, `TopComb.Polytope.NonemptyFace` | [`Polytope/ColorfulKomiya.lean`](../../lib/TopComb/Polytope/ColorfulKomiya.lean) |
| mass on `ℝᵈ` | `IsMass` | [`Masses.lean`](FanCovering/Masses.lean) |
| halfspaces `H⁺`, `H⁻` | `upperHalf`, `lowerHalf` | [`Masses.lean`](FanCovering/Masses.lean), [`MassPartition/HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| chessboard defect `ρ_μ(H₁, H₂)` | `chess` | [`Masses.lean`](FanCovering/Masses.lean) |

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
Lemma 2.4, Corollaries 4.6(i) and 4.12 (maps from `S^{e+1}`), Corollary 4.6(iii) (from `Sᵉ`) and
Lemma 4.9 (from `Sᵈ`), the map `g` into the TauCeti realization is equivariant in barycentric
coordinates, `g(−x)(v, ±1) = g(x)(v, ∓1)`.
`CoindexGE (BoxComplex.involution G) d` says that there is a `ℤ/2`-map from `Sᵈ` to the
realization of `B₀(G)`, the flag complex of the signed vertices `V ⊕ V`
(`Index/BoxComplex.lean`), whose faces are the sets `σ × {+1} ∪ τ × {−1}` with `σ` and `τ`
completely joined in `G`.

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

## Differences from the paper

**Lemma 2.4.** `lemma_2_4` does not assume that `(v, +1) ↦ (v, −1)` induces a simplicial action
on `Λ`; it needs only the map `g` that is equivariant in barycentric coordinates. With such an
action, this is equivariance in the usual sense.

**Example 3.5.** The covering used in the proof consists of the sets where one of the functions
`y₀, …, y_{2d+1}, −∑ⱼ yⱼ` on `S^{2d+1}` has the largest absolute value, in place of the balls of
the paper.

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
form that no face of `N(G)` uses all colors.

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

**Theorem 6.3.** The hyperplane `H₂` passes through the origin, as in the proof: `theorem_6_3`
assumes the hypothesis only for pairs `H₁`, `H₂ = H(w, 0)`, and its conclusion provides `H₂` of
this form.

**Theorem 7.1.** The paper assumes a `ℤ/2`-equivariant subcomplex `K ⊆ (Δ_{m−1})^{*2}_Δ` with
`K = f⁻¹(0)` for a `ℤ/2`-map `f : (Δ_{m−1})^{*2}_Δ → ℝᵈ`, and concludes that `K` is Fan for `Sᵈ`.
`theorem_7_1` takes any set `K` of pairs of index sets, a map `f` on the boundary of the
crosspolytope that is continuous and odd there, and assumes only that every zero `z` of `f`
satisfies `(posSupp z, negSupp z) ∈ K`. For every `AntipodalCover d M` it provides disjoint
`(σ, τ) ∈ K` with `⋂_{i∈σ} Aᵢ ∩ ⋂_{i∈τ} (−Aᵢ) ≠ ∅`, which is the Fan property.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Radon pairs on the moment curve alternate (Gale's evenness condition) | `TopComb.MomentCurve.exists_strictMono_alternating` | [`Convex/MomentRadon.lean`](../../lib/TopComb/Convex/MomentRadon.lean) |
| Equivariant maps with connected carriers, built face by face | `TopComb.CarrierExtension.exists_equivariant` | [`Index/CarrierExtension.lean`](../../lib/TopComb/Index/CarrierExtension.lean) |
| Proof of Theorem 2.5, covering theorem for odd maps | `TopComb.exists_pattern_of_odd` | [`Index/Crosspolytope.lean`](../../lib/TopComb/Index/Crosspolytope.lean) |
| Coverings of `Sᵐ × S^q` for disjoint binary digits | `exists_pattern_product` | [`Product.lean`](FanCovering/Product.lean) |
| Continuity of masses of halfspaces and quadrants | `continuous_measureReal_setOf_forall_nonneg` | [`Masses.lean`](FanCovering/Masses.lean), [`MassPartition/HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |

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
  `TopComb.CoindexGE`;
* `TopComb/Index/BoxComplexRadon.lean`: the topological Radon theorem behind Lemma 2.4 and
  Corollary 4.6(ii) (`TopComb.exists_convexHull_meet_of_odd`,
  `TopComb.BoxComplex.exists_complete_convexHull_meet`);
* `TopComb/Embedding/Complexes.lean`: the join of three-point spaces
  (`TopComb.Embedding.threeJoin`, `threeJoin_eq_rainbowComplex`);
* `TopComb/Prescribable/Defs.lean`, `Exact.lean` and `Complex.lean`: faces of the simplex,
  linear maps of the simplex (`TopComb.affMap`, `TopComb.affMap_image_face`), padding of faces
  (`TopComb.exists_pad`) and polyhedra of subcomplexes;
* `TopComb/Tverberg/Constraints/Crosspolytope.lean`: the boundary of the crosspolytope;
* `TopComb/Convex/MomentCurve.lean` and `Convex/MomentRadon.lean`: the moment curve and its
  alternating Radon pairs (`TopComb.MomentCurve.exists_alternating`,
  `TopComb.MomentCurve.exists_strictMono_alternating`), for Theorems 1.1 and 4.3;
* `TopComb/Index/BoxComplexRadon.lean`: the topological Radon theorem for the box complex
  (`TopComb.BoxComplex.exists_complete_convexHull_meet`), for Theorem 4.3;
* `TopComb/Index/LabelingComplex.lean`, `Index/CarrierExtension.lean` and
  `Index/TopologicalHall.lean`: Corollary 4.6(iii), Lemma 4.9 and the topological Hall theorem;
* `TopComb/Connectivity/Join.lean` and `Connectivity/CliqueConn.lean`: the connectivity of joins
  and Meshulam's theorem (`TopComb.isConnBelow_cliqueCx_meshulam`), for Lemmas 4.9 and 4.11;
* `TopComb/Polytope/ColorfulKomiya.lean`: the colorful polytopal KKMS theorem
  (`TopComb.Polytope.colorful_komiya`), for Theorem 3.8;
* TauCeti's realizations of abstract simplicial complexes, their maps and the ball model of a
  closed simplex, for Lemmas 2.4 and 4.9 and Corollaries 4.6 and 4.12.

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
[`TopologicalHall.lean`](../../lib/Audit/TopologicalHall.lean) and
[`HalfSpace.lean`](../../lib/Audit/HalfSpace.lean) in `../../lib/Audit/`, and replays the library
modules `TopComb.Tverberg.Constraints.Crosspolytope`, `TopComb.Index.Crosspolytope`,
`TopComb.Convex.MomentRadon`, `TopComb.Index.LabelingComplex`, `TopComb.Index.CarrierExtension`,
`TopComb.Index.TopologicalHall` and `TopComb.MassPartition.HalfSpace`. The replay uses
[`KernelReplay.lean`](KernelReplay.lean), which calls the `replayFromImports` routine of the
installed `leanchecker` directly, one module per process; this driver is not imported by any
mathematical module.

## Layout

```
FanCovering/Defs.lean             antipodal coverings, the (ℤ/2)²-action on Sᵈ × S^{d−1}
FanCovering/Radon.lean            Lemma 2.1, images of faces under linear maps
FanCovering/Main.lean             Theorems 1.2, 2.5 and 7.1
FanCovering/Product.lean          Theorems 6.1 and 6.2
FanCovering/Corollaries.lean      Corollaries 3.7 and 3.9, Remark 3.10
FanCovering/Examples.lean         Examples 3.4–3.6
FanCovering/Masses.lean           masses, Corollary 5.1, Example 5.2, Theorem 6.3
FanCovering/Labeling.lean         Lemma 2.4, Corollary 4.6(ii)
FanCovering/LabelingComplex.lean  labeling complexes, Example 4.5, Corollaries 4.6(i) and 4.12
FanCovering/Cyclic.lean           Theorems 1.1 and 4.3, the local chromatic number
FanCovering/TopologicalHall.lean  Corollary 4.6(iii), Lemmas 4.9 and 4.11, Theorems 4.4 and 4.10
FanCovering/Komiya.lean           Theorem 3.8
Audit.lean                        statements and axiom checks
KernelReplay.lean                 kernel replay of one module, run by scripts/verify.sh
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
