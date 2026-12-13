# Covering and labeling generalizations of the Borsuk–Ulam theorem

> F. Frick, Z. Wellner, *Covering and labeling generalizations of the Borsuk–Ulam theorem*,
> [arXiv:2509.07247](https://arxiv.org/abs/2509.07247).

For closed sets `A₁, …, A_m ⊆ Sᵈ` with `Aᵢ ∩ (−Aᵢ) = ∅` whose copies `±Aᵢ` cover `Sᵈ`, and for
`m` points in `ℝ^{d−1}`, some Radon pair `(S, T)` of the points has
`⋂_{i∈S} Aᵢ ∩ ⋂_{i∈T} (−Aᵢ) ≠ ∅`. The formalization follows version 1 of the paper
([arXiv:2509.07247v1](https://arxiv.org/abs/2509.07247v1)) and covers Lemmas 2.1 and 2.4,
Theorems 1.2 and 2.5, Examples 3.4–3.6, Corollaries 3.7 and 3.9, Remark 3.10, Example 4.5,
Corollary 4.6(i) and (ii), Corollary 4.12, Corollary 5.1, Example 5.2 for `d` and for `d + 1`
masses, Theorems 6.1–6.3 with the consequence of Theorem 6.3 for `m = 2d − 1`, and Theorem 7.1.
The other results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`FanCovering`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2, Radon pairs and sphere coverings | `theorem_1_2`, `theorem_1_2_nonempty` | [`Main.lean`](FanCovering/Main.lean) |
| Lemma 2.1, Radon pairs and lifted points | `lemma_2_1` | [`Radon.lean`](FanCovering/Radon.lean) |
| Lemma 2.4, labeled faces of `ℤ/2`-complexes | `lemma_2_4` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Theorem 2.5, continuous maps of the simplex | `theorem_2_5` | [`Main.lean`](FanCovering/Main.lean) |
| Example 3.4, Radon and topological Radon | `capCover`, `example_3_4_radon`, `example_3_4` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.5, van Kampen's theorem | `example_3_5`, `example_3_5_points` | [`Examples.lean`](FanCovering/Examples.lean) |
| Example 3.6, Flores's theorem: two disjoint faces with meeting images; no injective map | `example_3_6`, `example_3_6_not_injOn` | [`Examples.lean`](FanCovering/Examples.lean) |
| Corollary 3.7, odd maps without common zero | `corollary_3_7` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Corollary 3.9, equivariant KKM | `corollary_3_9` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Remark 3.10, every sign pattern for `m = d + 1` | `remark_3_10` | [`Corollaries.lean`](FanCovering/Corollaries.lean) |
| Example 4.5, `N(G)` has no colorful face and `B(G) ⊆ Λ(N(G), f)` | `example_4_5` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(i), labeled faces with intersecting hulls | `corollary_4_6_i` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 4.6(ii), colorings and the box complex `B₀(G)` | `corollary_4_6_ii`, `corollary_4_6_ii_of_map` | [`Labeling.lean`](FanCovering/Labeling.lean) |
| Corollary 4.12, systems of disjoint representatives with intersecting hulls | `corollary_4_12` | [`LabelingComplex.lean`](FanCovering/LabelingComplex.lean) |
| Corollary 5.1, halfspace partitions of masses | `corollary_5_1` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, the ham sandwich theorem | `example_5_2` | [`Masses.lean`](FanCovering/Masses.lean) |
| Example 5.2, `d + 1` masses are well separated | `example_5_2_separated` | [`Masses.lean`](FanCovering/Masses.lean) |
| Theorem 6.1 (Ramos, cited) | `theorem_6_1`, `theorem_6_1_zero` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.2, coverings of `Sᵈ × S^{d−1}` | `theorem_6_2` | [`Product.lean`](FanCovering/Product.lean) |
| Theorem 6.3, chessboard partitions | `theorem_6_3` | [`Masses.lean`](FanCovering/Masses.lean) |
| After Theorem 6.3, chessboard partitions of `2d − 1` masses | `theorem_6_3_chessboard` | [`Masses.lean`](FanCovering/Masses.lean) |
| Theorem 7.1, zero sets of equivariant maps | `theorem_7_1` | [`Main.lean`](FanCovering/Main.lean) |

**Not formalized:** Theorem 1.1 (Fan, cited), which needs Gale's evenness criterion for points
in cyclic position; Theorem 2.2 and Remark 2.3, which need the degree of maps between spheres;
Remark 4.1 (Csorba, cited), the equivariant homotopy equivalence of `B₀(G)` with the suspension
of `B(G)`, which no proof uses; Theorems 4.2–4.4, 4.8 and 4.10, which are cited; Remark 4.7,
which derives Theorems 4.2 and 4.3 and needs Gale's evenness criterion and, for Theorem 4.2, an
equivariant map from `S^{c−1}` to the box complex of a Kneser graph with colorability defect `c`;
Corollary 4.6(iii), which needs the suspension of an equivariant map into `Λ(Σ, f)`; Lemma 4.9,
which needs equivariant maps from `Sᵈ` built skeleton by skeleton; Lemma 4.11 (cited), a
connectivity bound for flag complexes that the library does not have; the colorful results Theorem 2.6, Remark 2.7,
Corollaries 3.1–3.3 and 5.3, Theorems 6.4 and 6.5, which need a colorful form of the covering
argument; Theorem 3.8 (Komiya, cited); the statement of Example 5.2 on `d + 2` masses not pierced
by a hyperplane, which needs point sets with prescribed Radon pairs; Theorems 7.2 and 7.3, which
need maps into the barycentric subdivision of `(Δ_{m−1})^{*2}_Δ`.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| closed `Aᵢ ⊆ Sᵈ`, `Aᵢ ∩ (−Aᵢ) = ∅`, `±Aᵢ` cover | `AntipodalCover` | [`Defs.lean`](FanCovering/Defs.lean) |
| `(ℤ/2)²` acting on `Sᵈ × S^{d−1}` | `g₁`, `g₂`, `act₁₂`, `act₀₃` | [`Defs.lean`](FanCovering/Defs.lean) |
| coverings of `Sᵈ × S^{d−1}` in Theorem 6.2 | `ProductCover` | [`Defs.lean`](FanCovering/Defs.lean) |
| the linear map `Δ_{m−1} → ℝ^{d−1}` of `X` | `TopComb.affMap` | [`Prescribable/Defs.lean`](../../lib/TopComb/Prescribable/Defs.lean) |
| sphere `Sⁿ ⊆ ℝ^{n+1}` | `TopComb.Examples.Sphere` | [`Index/Antipodal.lean`](../../lib/TopComb/Index/Antipodal.lean) |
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
| mass on `ℝᵈ` | `IsMass` | [`Masses.lean`](FanCovering/Masses.lean) |
| halfspaces `H⁺`, `H⁻` | `upperHalf`, `lowerHalf` | [`Masses.lean`](FanCovering/Masses.lean) |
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
Lemma 2.4 and Corollaries 4.6(i) and 4.12, the map `g : S^{e+1} → |Λ|` into the TauCeti
realization is equivariant in barycentric coordinates, `g(−x)(v, ±1) = g(x)(v, ∓1)`.
`CoindexGE (BoxComplex.involution G) d` says that there is a `ℤ/2`-map from `Sᵈ` to the
realization of `B₀(G)`, the flag complex of the signed vertices `V ⊕ V`
(`Index/BoxComplex.lean`), whose faces are the sets `σ × {+1} ∪ τ × {−1}` with `σ` and `τ`
completely joined in `G`.

**Labeling complexes.** For a complex `Σ` on `V` and a labeling `f`, `labelingComplex Σ f`
has signed faces whose two parts are empty or faces of `Σ`, with disjoint label images.
`labelingComplexZero Σ f` also contains every nonempty finite set lying entirely on one signed
side, even when its underlying vertex set is not a face of `Σ`. Both complexes omit the empty face,
following the convention of `AbstractSimplicialComplex`.

**Graphs and families.** `neighborhoodComplex G hG` has the nonempty sets of vertices with a
common neighbor; `boxComplex G hG` has the signed sets whose two parts are empty or faces of
`N(G)` and completely joined in `G`. A family of sets is indexed, `A : V → Set α`; the faces of
`matchingComplex A` are the nonempty sets of indices whose sets are pairwise disjoint. In
`corollary_4_12` the representatives are `A (a i)` with `f (a i) = i` for `i ∈ S ∪ T`.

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

**Example 4.5.** Every vertex of an `AbstractSimplicialComplex` is a face, so `example_4_5`
assumes that `G` has no isolated vertex (`hG`). Isolated vertices are vertices of neither `N(G)`
nor `B(G)` in the paper. The conclusion that `N(G)` has no rainbow face is proved in the stronger
form that no face of `N(G)` uses all colors.

**Corollary 4.6(ii).** The conclusion `S ∩ T = ∅` uses that `f` is a proper coloring of `G`, as
in the proof, which applies part (i) to `B₀(G) ⊆ Λ₀(N(G), f)`. `corollary_4_6_ii` takes a proper
coloring `f` and gives the printed conclusion. `corollary_4_6_ii_of_map` takes any
`f : V → [m]` and gives the conclusion without `S ∩ T = ∅` (for a constant `f`, `S = T`). This
reading is confirmed by the author.

**Example 3.5.** The covering used in the proof consists of the sets where one of the functions
`y₀, …, y_{2d+1}, −∑ⱼ yⱼ` on `S^{2d+1}` has the largest absolute value, in place of the balls of
the paper.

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
| Proof of Theorem 2.5, covering theorem for odd maps | `TopComb.exists_pattern_of_odd` | [`Index/Crosspolytope.lean`](../../lib/TopComb/Index/Crosspolytope.lean) |
| Coverings of `Sᵐ × S^q` for disjoint binary digits | `exists_pattern_product` | [`Product.lean`](FanCovering/Product.lean) |
| Continuity of masses of halfspaces and quadrants | `continuous_measureReal_setOf_forall_nonneg` | [`Masses.lean`](FanCovering/Masses.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Index/Crosspolytope.lean`: the covering map of a closed antipodal covering, the limit
  `ε → 0` (`TopComb.exists_of_forall_thickening`), the join map of a simplex
  (`TopComb.simplexJoinMap`, `TopComb.simplexJoinMap_eq_zero`), the radial projection
  `TopComb.crossNormalize` and the covering theorem for odd maps (`TopComb.exists_pattern_of_odd`);
* `TopComb/Index/Products/Hopf.lean`: the Borsuk–Ulam theorem (`TopComb.oddSphere_zero`) and
  Hopf's theorem for two spheres with disjoint binary digits (`TopComb.hopf`);
* `TopComb/Index/BoxComplex.lean` and `Index/Sphere.lean`: the box complex `B₀(G)` and
  `TopComb.CoindexGE`;
* `TopComb/Embedding/Complexes.lean`: the join of three-point spaces
  (`TopComb.Embedding.threeJoin`, `threeJoin_eq_rainbowComplex`);
* `TopComb/Index/Antipodal.lean`: spheres and the antipodal map;
* `TopComb/Prescribable/Defs.lean`, `Exact.lean` and `Complex.lean`: faces of the simplex,
  linear maps of the simplex (`TopComb.affMap`, `TopComb.affMap_image_face`), padding of faces
  (`TopComb.exists_pad`) and polyhedra of subcomplexes;
* `TopComb/Tverberg/Constraints/Crosspolytope.lean`: the boundary of the crosspolytope;
* TauCeti's realizations of abstract simplicial complexes, for Lemma 2.4 and Corollaries 4.6(i)
  and 4.12.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library audit
[`../../lib/Audit/Crosspolytope.lean`](../../lib/Audit/Crosspolytope.lean) and replays the
library modules `TopComb.Tverberg.Constraints.Crosspolytope` and `TopComb.Index.Crosspolytope`. The
replay uses [`KernelReplay.lean`](KernelReplay.lean), which calls the `replayFromImports` routine
of the installed `leanchecker` directly, one module per process; this driver is not imported by
any mathematical module.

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
Audit.lean                        statements and axiom checks
KernelReplay.lean                 kernel replay of one module, run by scripts/verify.sh
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
