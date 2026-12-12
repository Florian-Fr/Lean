# Barycenters of points in polytope skeleta

> M. G. Dobbins, F. Frick, *Barycenters of points in polytope skeleta*,
> [arXiv:1809.01613](https://arxiv.org/abs/1809.01613).

All numbered results of Sections 1–3 are formalized: Theorems 1.1, 2.1 and 2.2, Proposition 2.3,
Lemma 2.4 on inhomogeneous skeleta, and Theorem 3.1, Lemma 3.2, Theorem 3.3 and Corollary 3.4 on
unbalanced weights. So are the claims in the text of Section 3 that `Λ(n, k)` contains
`(1/n, …, 1/n)`, that `Λ(n, 1)` has more than one element for `n ≥ 3`, that
`Λ(2, k) = {(1/2, 1/2)}`, and that `⋂_k Λ(n, k) = {(1/n, …, 1/n)}`.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`SkeletonBarycenters`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean) |
| Theorem 2.1 (Dobbins, cited) | `theorem_2_1`, `TopComb.Polytope.exists_sum_mem_skeleton_eq` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean), [`Barycenter/Dobbins.lean`](../../lib/TopComb/Barycenter/Dobbins.lean) |
| Theorem 2.2 | `theorem_2_2` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean) |
| Proposition 2.3(a) | `proposition_2_3_a` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean) |
| Proposition 2.3(b) | `proposition_2_3_b` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean) |
| Lemma 2.4 | `lemma_2_4` | [`Simplex.lean`](SkeletonBarycenters/Simplex.lean) |
| Section 3, `(1/n, …, 1/n) ∈ Λ(n, k)` | `uniform_mem_lambda` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Section 3, `Λ(2, k) = {(1/2, 1/2)}` | `lambda_two` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Section 3, `Λ(n, 1)` is not a singleton | `exists_mem_lambda_one_ne_uniform` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Theorem 3.1 | `theorem_3_1` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Lemma 3.2 | `lemma_3_2` | [`Simplex.lean`](SkeletonBarycenters/Simplex.lean) |
| Theorem 3.3 | `theorem_3_3` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Before Corollary 3.4, `⋂_k Λ(n, k)` | `iInter_lambda` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |
| Corollary 3.4 | `corollary_3_4` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |

**Not formalized:** Nothing; every numbered result is formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| polytope | `Convex.IsPolytope` | [`Zonotope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/Zonotope.lean) |
| face of a polytope | `Convex.IsFace` | [`RegularPolytope.lean`](../../lib/Vendor/PaperLib/Geometry/Convex/RegularPolytope.lean) |
| dimension of a polytope | `Convex.affineDim` | [`Polytope.lean`](../../lib/Vendor/PaperLib/Analysis/PolyhedralBanach/Polytope.lean) |
| `k`-skeleton `P^{(k)}` | `TopComb.Polytope.skeleton` | [`Polytope/Skeleton.lean`](../../lib/TopComb/Polytope/Skeleton.lean) |
| simplex `Δ^d` | `TopComb.Simplex` | [`Basic/Defs.lean`](../../lib/TopComb/Basic/Defs.lean) |
| `𝒫(d; k₁, …, kₙ)` | `BarycenterProp` | [`Defs.lean`](SkeletonBarycenters/Defs.lean) |
| `Λ(n, k)` | `Lambda` | [`Defs.lean`](SkeletonBarycenters/Defs.lean) |
| barycenter of `Δ^d` | `ctr` | [`Defs.lean`](SkeletonBarycenters/Defs.lean) |
| target point `p` of Lemma 2.4 | `lemma24Point` | [`Defs.lean`](SkeletonBarycenters/Defs.lean) |
| tuple `(k, …, k, k+1, …, k+1)` of Theorem 2.2 | `inhomTuple` | [`Inhomogeneous.lean`](SkeletonBarycenters/Inhomogeneous.lean) |
| coefficient vector of Theorem 3.1 | `unbalanced` | [`Weights.lean`](SkeletonBarycenters/Weights.lean) |

**Polytopes and skeleta.** A polytope is the convex hull of a finite set (`Convex.IsPolytope`) in
a finite-dimensional real normed space. Its dimension `Convex.affineDim P` is the dimension of its
affine span, so a `d`-polytope is a polytope with `Convex.affineDim P = d`. Faces are the exposed
subsets (`Convex.IsFace`), and `TopComb.Polytope.skeleton P k` is the union of the nonempty faces
of dimension at most `k`, as the paper defines `P^{(k)}`. "`x` lies in a `k`-face of `P`" is
`x ∈ skeleton P k`. `ℝ^m` is `Fin m → ℝ`; `Δ^d = TopComb.Simplex d ⊂ ℝ^{d+1}` is the set of
nonnegative vectors with coordinate sum `1`, with vertices `Pi.single j 1`.

**Tuples and barycenters.** Points `x₁, …, xₙ` are a function `x : Fin n → E`, indexed from `0`,
and their barycenter is `(n : ℝ)⁻¹ • ∑ i, x i`. `BarycenterProp d κ` quantifies over all
polytopes of dimension at most `d` in all finite-dimensional real normed spaces `E : Type`. In
Theorem 2.2 and Proposition 2.3(b) the paper takes `k ∈ ℤ`; since `d = nk + r ≥ 0` with
`0 ≤ r < n`, `k ≥ 0`, and the Lean statements take `k : ℕ`.

**`Λ(n, k)`.** `Lambda n k` is the set of `λ : Fin n → ℝ` with all `λᵢ > 0`, `∑ λᵢ = 1` and
`λ` antitone, such that every polytope `P ⊂ Fin (n * k) → ℝ` with `Convex.affineDim P = n * k`
and `0 ∈ P` has `x₁, …, xₙ ∈ P^{(k)}` with `∑ λᵢ • xᵢ = 0`. It is defined for all `n` and `k`;
`iInter_lambda` intersects over `k ≥ 1`, and `corollary_3_4` states "for `k` sufficiently large"
as `∃ K, ∀ k ≥ K`.

## Differences from the paper

**Theorem 2.2 and Proposition 2.3.** The predicate `𝒫(d; k₁, …, kₙ)` asks for `xᵢ` in a
`kᵢ`-face of `P`; `BarycenterProp` reads this as `xᵢ ∈ P^{(kᵢ)}`, by the paper's definition of
the `k`-skeleton. The two readings agree when `kᵢ ≤ dim P`. For `kᵢ > dim P`, as for the entries
`d` in Proposition 2.3 and a polytope `P` of smaller dimension, `P^{(kᵢ)} = P`, so `xᵢ` may be any
point of `P`. This convention is confirmed by the author.

**Proposition 2.3(a).** `proposition_2_3_a` assumes `k ≥ 1` and `n ≥ 1`, as the paper implicitly
does: `k − 1` is the dimension of a skeleton, and there are `n ≥ 1` points. This convention is
confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Lemma 2.4 for `d ≤ n`: at most `n − d` vertices | `lemma_2_4_card` | [`Simplex.lean`](SkeletonBarycenters/Simplex.lean) |
| At the barycenter of `Δ^d`, `d ≥ nk`: supports exceed `k` | `le_card_supp_of_barycenter_ctr` | [`Simplex.lean`](SkeletonBarycenters/Simplex.lean) |
| Weighted form of the bound of Lemma 3.2 | `weight_mul_le_card_supp` | [`Simplex.lean`](SkeletonBarycenters/Simplex.lean) |
| Faces and skeleta of `Δ_N` through supports | `TopComb.Polytope.affineDim_minimalFace_simplex`, `TopComb.Polytope.mem_skeleton_simplex_iff` | [`Polytope/Simplex.lean`](../../lib/TopComb/Polytope/Simplex.lean) |
| Skeleta under injective affine maps | `TopComb.Polytope.image_skeleton_of_injective` | [`Polytope/Image.lean`](../../lib/TopComb/Polytope/Image.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from the library, `Barycenter/Dobbins.lean`: Dobbins' theorem for polytopes of dimension at most
  `nk` (`TopComb.Polytope.exists_sum_mem_skeleton_eq`);
* from the library, `Polytope/Skeleton.lean` and `Polytope/Product.lean`: skeleta, minimal faces
  and products of polytopes (`mem_skeleton_iff`, `skeleton_subset_of_isFace`, `affineDim_prod`,
  `mem_skeleton_prod_iff`);
* from the library, `Polytope/Simplex.lean`: the simplex as a polytope, its dimension, and its
  skeleta through supports (`isPolytope_simplex`, `affineDim_simplex`,
  `affineDim_minimalFace_simplex`, `mem_skeleton_simplex_iff`, `mem_skeleton_zero_simplex_iff`);
* from the library, `Polytope/Image.lean`: polytopes, dimensions and skeleta under injective
  affine maps (`isPolytope_image_affineMap`, `affineDim_image_of_injective`,
  `image_skeleton_of_injective`), for the witness of Theorem 3.3;
* from the vendored PaperLib face theory in the library: polytopes, faces, minimal faces and
  relative interiors (`Convex.IsPolytope`, `Convex.IsFace`, `Convex.minimalFace`,
  `Convex.eq_minimalFace_iff_mem_intrinsicInterior`).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`Polytope.lean`](../../lib/Audit/Polytope.lean), the library's audit of polytope skeleta and
Dobbins' theorem, and replays the library modules `Polytope/Simplex.lean` and
`Polytope/Image.lean`. [`verification.log`](verification.log) is the output of a run.

## Layout

```
SkeletonBarycenters.lean                root module; imports the files below
SkeletonBarycenters/Defs.lean           𝒫(d; k₁, …, kₙ), Λ(n, k), the points ctr and lemma24Point
SkeletonBarycenters/Simplex.lean        Lemmas 2.4 and 3.2, computations in Δ^d
SkeletonBarycenters/Inhomogeneous.lean  Theorems 1.1, 2.1, 2.2 and Proposition 2.3
SkeletonBarycenters/Weights.lean        Theorems 3.1, 3.3, Corollary 3.4 and the claims on Λ(n, k)
Audit.lean                              statements and axiom checks
scripts/verify.sh                       verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
