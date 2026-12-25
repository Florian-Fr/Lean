# Gromov–Hausdorff distance and Jung constant of finite-dimensional normed spaces

> H. Adams, S. A. Bogatyi, F. Frick, D. A. Ilyukhin, A. O. Ivanov, I. N. Mikhailov,
> A. A. Tuzhilin, A. A. Vikhrov, *Gromov–Hausdorff distance and Jung constant of
> finite-dimensional normed spaces*, [arXiv:2607.18447](https://arxiv.org/abs/2607.18447).

The formalization follows version 1 of the paper
([arXiv:2607.18447v1](https://arxiv.org/abs/2607.18447v1)). It covers Theorem 1.1 (for the
sup-norm, the Gromov–Hausdorff distance from a subset to the space equals the Hausdorff
distance), the Jung constant and the relative Jung constant with the facts of Section 2 and
Remark 2.7, the weak estimate of Section 3 (Theorem 3.1 with Lemmas 3.2–3.4 and Corollaries 3.5,
3.6), Lemmas 4.1–4.4 on the intersection property (the paper cites Lemmas 4.3 and 4.4 from
D. A. Ilyukhin, arXiv:2606.27583), Lemmas 5.1–5.3, and the strong estimate, Theorem 6.1, with
Corollary 6.2 for cylindrical norms and normed planes. The remaining results are listed under
"Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`NormedGH`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1, the sup-norm | `theorem_1_1` | [`Strong.lean`](NormedGH/Strong.lean) |
| Section 2, `1/2 ≤ J(Z) ≤ 1` | `half_le_jungConst`, `jungConst_le_one` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `R(X) ≤ J(Z) diam X` | `chebyshevRadius_le_jungConst_mul_diam` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `J(V)` over diameter-one sets | `jungConst_eq_sSup_diam_eq_one` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `J(V) = 1/2` for the sup-norm | `jungConst_pi` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, one-distance spaces | `jungConst_eq_one_of_forall_dist_eq` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `J(V) ≤ J_s(V) ≤ 1` | `jungConst_le_relJungConst`, `relJungConst_le_one` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `R_{conv X}(X) ≤ J_s(V) diam X` | `relChebyshevRadius_convexHull_le` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `R_Y(X) = R_Y(conv X)` | `relChebyshevRadius_convexHull` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `J_s(V)` over convex sets | `relJungConst_eq_sSup_convex` | [`Jung.lean`](NormedGH/Jung.lean) |
| Section 2, `J(V) ≤ n/(n+1)` (Bohnenblust, cited) | `jungConst_le_finrank_div` | [`JungValues.lean`](NormedGH/JungValues.lean) |
| Section 2, `J(ℓ₁ⁿ) = n/(n+1)` and Hadamard matrices (Dol'nikov, cited) | `jungConst_l1_eq_iff` | [`JungValues.lean`](NormedGH/JungValues.lean) |
| Section 2, `J(ℓ₁ⁿ) ≤ (n-1)/n` for even `n` (Dol'nikov, cited) | `jungConst_l1_le_of_even` | [`JungValues.lean`](NormedGH/JungValues.lean) |
| Section 2, `J(V) = 1/√2` for Hilbert spaces of infinite dimension (Routledge, cited) | `jungConst_eq_one_div_sqrt_two` | [`JungValues.lean`](NormedGH/JungValues.lean) |
| Section 2, `J_s(ℓ_∞ⁿ) = (n-1)/n` (Berdyshev, cited) | `relJungConst_pi` | [`JungValues.lean`](NormedGH/JungValues.lean) |
| Remark 2.7 | `remark_2_7` | [`Jung.lean`](NormedGH/Jung.lean) |
| Theorem 3.1 | `theorem_3_1` | [`Weak.lean`](NormedGH/Weak.lean) |
| Lemma 3.2 | `lemma_3_2` | [`Weak.lean`](NormedGH/Weak.lean) |
| Lemma 3.3 | `lemma_3_3` | [`Weak.lean`](NormedGH/Weak.lean) |
| Lemma 3.4 (Webster, cited) | `lemma_3_4` | [`Webster.lean`](NormedGH/Webster.lean) |
| Corollary 3.5 | `corollary_3_5` | [`Weak.lean`](NormedGH/Weak.lean) |
| Corollary 3.6 | `corollary_3_6_le_two`, `corollary_3_6` | [`SupNorm.lean`](NormedGH/SupNorm.lean) |
| Lemma 4.1, Euclidean spaces | `lemma_4_1` | [`Intersection.lean`](NormedGH/Intersection.lean) |
| Lemma 4.2, the sup-norm | `lemma_4_2` | [`Intersection.lean`](NormedGH/Intersection.lean) |
| Lemma 4.3, normed planes (Ilyukhin, cited) | `lemma_4_3` | [`Planar.lean`](NormedGH/Planar.lean) |
| Lemma 4.4, cylindrical norms (Ilyukhin, cited) | `lemma_4_4` | [`Cylindrical.lean`](NormedGH/Cylindrical.lean) |
| Lemma 5.1 (Hatcher, cited) | `lemma_5_1` | [`NerveLemma.lean`](NormedGH/NerveLemma.lean) |
| Lemma 5.2 (Chazal, de Silva, Oudot, cited) | `lemma_5_2` | [`Inclusions.lean`](NormedGH/Inclusions.lean) |
| Lemma 5.3 | `lemma_5_3` | [`Inclusions.lean`](NormedGH/Inclusions.lean) |
| Theorem 6.1 | `theorem_6_1` | [`Strong.lean`](NormedGH/Strong.lean) |
| Corollary 6.2 | `corollary_6_2` | [`Corollary.lean`](NormedGH/Corollary.lean) |

**Not formalized:** Theorem 2.4 (Burago, Burago, Ivanov, cited), since the Gromov–Hausdorff distance
is defined by correspondences; Theorem 2.6 (Gulevich, cited), which the proof of Theorem 3.1 here
does not use, and the Gulevich number `G(V)` with the measure of nonconvexity `λ(X)` of Section 2,
which only Theorem 2.6 uses; Theorem 2.9 (Klee, Garkavi, cited) and the remaining values
and bounds of Jung constants quoted from the literature in Section 2 (inner-product spaces of finite
dimension, Amir), which no proof here uses; Remarks 2.5 and 2.8, which are remarks on notation
and on the literature; Remark 4.5, whose examples are illustrated by figures without proofs;
Problem 4.6, which is open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Hausdorff distance `d_H` (Definition 2.1) | `Metric.hausdorffEDist` | [`Mathlib/Topology/MetricSpace/HausdorffDistance.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean) |
| distortion `dis` (Definition 2.3) | `Metric.edistortion`, `Metric.mapEDistortion` | [`Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| Gromov–Hausdorff distance `d_GH` | `Metric.correspondenceEGHDist` | [`Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| relative Chebyshev radius `R_Y(X)` | `relChebyshevRadius` | [`Jung.lean`](NormedGH/Jung.lean) |
| Chebyshev radius `R(X)` | `chebyshevRadius` | [`Jung.lean`](NormedGH/Jung.lean) |
| Jung constant `J(Z)` | `jungConst` | [`Jung.lean`](NormedGH/Jung.lean) |
| relative Jung constant `J_s(V)` | `relJungConst` | [`Jung.lean`](NormedGH/Jung.lean) |
| intersection property | `IntersectionProperty` | [`Jung.lean`](NormedGH/Jung.lean) |
| cylindrical norm | `IsCylindrical` | [`Corollary.lean`](NormedGH/Corollary.lean) |
| ambient Čech complex `Č(X; r)` | `AbstractSimplicialComplex.cechComplex` | [`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| Vietoris–Rips complex `VR(X; r)` | `AbstractSimplicialComplex.vietorisRipsComplex` | [`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| nerve of a cover | `AbstractSimplicialComplex.nerve` | [`MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| the sets `V_i = p⁻¹(U_i) ∪ {N}` in the proof of Theorem 6.1 | `outerSet` | [`Strong.lean`](NormedGH/Strong.lean) |
| the open covers in the proof of Theorem 6.1 | `ballCover` | [`Strong.lean`](NormedGH/Strong.lean) |

**Distances.** `d_GH(X, Y)` is the correspondence formulation `½ inf_R dis R` of Theorem 2.4
(`correspondenceEGHDist`, vendored from PaperLib), defined for all metric spaces with values in
`[0, ∞]`; the paper cites this formula from Burago, Burago and Ivanov, and the formalization uses
it as the definition. This convention is confirmed by the author. The Hausdorff distance is
Mathlib's `hausdorffEDist`, also with values in `[0, ∞]`; `d_H(X, V)` is
`hausdorffEDist X Set.univ`. A subset `X ⊆ V` is used as a subtype with the restricted metric.
The distortion of a map `f` is `mapEDistortion f`, the supremum of `|‖x − x'‖ − ‖f x − f x'‖|`.
A finite-dimensional normed space is a type `V` with `[NormedAddCommGroup V] [NormedSpace ℝ V]
[FiniteDimensional ℝ V]`, a Euclidean space is a finite-dimensional real inner product space
(`[InnerProductSpace ℝ V]`), and `ℝⁿ` with the sup-norm is `Fin n → ℝ` (Mathlib's norm on
function types is the sup-norm).

**Jung constants.** `R_Y(X) = inf_{y ∈ Y} sup_{x ∈ X} |xy|` takes values in `[0, ∞]`, and
`R(X) = R_Z(X)`. `jungConst Z` is the real supremum of `R(X) / diam X` over the bounded `X ⊆ Z`
with at least two points, and `relJungConst V` the real supremum of `R_{conv X}(X)` over the
`X ⊆ V` with `diam X = 1`. For a space with at most one point, which Section 2 of the paper
excludes, both are `0`, the supremum of the empty set.

**Intersection property.** For every `ρ > 0` there is `t > 0` such that for all `t' > t` and every
nonempty finite family of open balls `B(x_i; r_i)` with `r_i ≤ ρ`, the set
`(⋂ B(x_i; r_i)) ∖ B̄(0; t')` is empty or contractible (`ContractibleSpace` of the subtype). The
family is a nonempty `Finset (V × ℝ)` of centers and radii; `IntersectionProperty.iInter` gives
the form for a family indexed by a finite set of any type. For the empty family the set would be
`V ∖ B̄(0; t')`; the formalization requires the family to be nonempty, as the paper implicitly
does. This convention is confirmed by the author.

**Cylindrical norms.** Lemma 4.4 concerns the norm on `ℝⁿ` whose unit ball is `B² × K^{n−2}`, for
the unit ball `B²` of a norm on the plane and the cube `K^{n−2}`. It is stated for `P × ℝᵏ`, where
`P` is a two-dimensional real normed space (`finrank ℝ P = 2`), `ℝᵏ = Fin k → ℝ` has the sup-norm
and `k = n − 2`: Mathlib's norm on a product is the maximum of the norms, so
`‖(u, z)‖ = max (‖u‖, |z₁|, …, |zₖ|)`, as in Theorem 3.6 of D. A. Ilyukhin, arXiv:2606.27583, and
the unit ball is the product of the unit ball of `P` with `[-1, 1]ᵏ`. The cube is centered at
`0`, as the unit ball of a norm is. Every such cube is a linear image of `[-1, 1]^{n−2}`, and the
intersection property passes along linear isometries
(`IntersectionProperty.of_linearIsometryEquiv`), so `lemma_4_4` covers every such norm. In
Corollary 6.2, the norm of `V` is cylindrical (`IsCylindrical V`) when `V` is linearly isometric
to such a space `P × ℝᵏ`.

**Covers and complexes.** Čech complexes are ambient: a nonempty finite `σ ⊆ X` is a face of
`Č(X; r)` when some `z ∈ Z` has `|zx| < r` for all `x ∈ σ`. A face of `VR(X; r)` is a nonempty
finite set whose distances are all `< r`. A good open cover is a family `U : A → Set Z` of open
sets that covers `Z` and whose nonempty finite intersections are contractible (`hgood`); its
members are assumed nonempty (`hU`). The nerve has a face for each
nonempty finite `σ ⊆ A` with `⋂_{α ∈ σ} U_α` nonempty; its realization is TauCeti's
`Realization`.

**One-point compactification.** The proof of Theorem 6.1 works in `OnePoint V`, Mathlib's
one-point compactification of `V`, which is homeomorphic to the unit sphere of `ℝⁿ⁺¹` for
`n = dim V` (`onePointEquivSphereOfFinrankEq`); it plays the role of `Sⁿ` with the stereographic
projection `p`. `outerSet c T` is `{z ∈ V | ‖z − c‖ > T} ∪ {∞}`, and `ballCover p r c T`, indexed
by `ι ⊕ Unit`, consists of the open balls `B(p_i; r)` and `outerSet c T`. Homology has
coefficients `ℤ/2`.

## Differences from the paper

**Section 2.** `chebyshevRadius_le_jungConst_mul_diam` and `relChebyshevRadius_convexHull_le` hold
for every nonempty bounded `X`, not only for `X` with two points, and
`relChebyshevRadius_convexHull` holds for all `X` and `Y`.

**Theorem 3.1.** The paper prints `d_GH(V, X) ≥ d_H(V, X) / (2 J_s(V))`. `theorem_3_1` states
`d_H(V, X) ≤ 2 J_s(V) d_GH(V, X)` in `[0, ∞]`, which is the same inequality for `V ≠ 0` (then
`J_s(V) ≥ 1/2`) and holds trivially for `V = 0`.

**Lemmas 3.2 and 3.3.** The paper states them for the piecewise affine map `f*` on a
triangulation of `V`. `lemma_3_2` and `lemma_3_3` state them for every map `f* : V → V` such that
`f*(v) ∈ conv f(S_v)` for a nonempty finite set `S_v` with `diam S_v < ε` and `|vy| < ε` for
`y ∈ S_v` (for the paper's map, `S_v` is the vertex set of a simplex containing `v`): `lemma_3_2`
bounds `diam conv f(S)` for every finite `S` with `diam S < ε`, and `lemma_3_3` bounds `dis f*`;
it does not need the paper's assumption `ε < C`.

**Corollary 3.5.** "`X` is an `ε`-net in `V`" is read as: every point of `V` is at distance at most
`ε` from a point of `X`. The statement holds for every `X ⊆ V`, including the empty set, for which
all three conditions fail. This reading is confirmed by the author.

**Lemma 5.1.** The paper states the nerve lemma for paracompact spaces, citing Hatcher.
`lemma_5_1` assumes `Z` paracompact and Hausdorff, as the paper implicitly does (Mathlib's
`ParacompactSpace` does not include the Hausdorff property; the proof uses partitions of unity,
which need a normal space). It also assumes that every member of the cover is nonempty (`hU`);
empty members can be dropped without changing the union or the nerve. This convention is confirmed
by the author.

**Lemma 5.3.** The paper states it for any metric space `Z` and nonempty `X ⊆ Z`. `lemma_5_3`
assumes that `Z` has at least two points, as Section 2 does for `J(Z)`, and does not need `X`
nonempty. This convention is confirmed by the author.

**Theorem 6.1.** The paper prints `d_GH(X, V) ≥ d_H(X, V)/(2J)` for `X ⊆ V` with
`d_H(X, V) < ∞`. `theorem_6_1` states `d_H(X, V) ≤ 2 J(V) d_GH(X, V)` in `[0, ∞]`, which is the
same inequality since `J(V) ≥ 1/2` for `dim V ≥ 1`. The space `V` is a type in the lowest
universe (`V : Type`), since the homological nerve theorem used in the proof needs the index types
of the covers, `V ⊕ Unit` and `X ⊕ Unit`, in the universe of the space. Every
finite-dimensional normed space is linearly isometric to one on `Fin n → ℝ`. This version is
confirmed by the author.

**Corollary 6.2.** As for Theorem 6.1, `corollary_6_2` states `d_H(X, V) ≤ 2 J(V) d_GH(X, V)` in
`[0, ∞]`, for `V : Type`. This version is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1.1 without the hypothesis `d_H(X, V) < ∞` | `theorem_1_1_general` | [`Strong.lean`](NormedGH/Strong.lean) |
| `d_GH(V, X) = d_H(V, X)` for all `X ⊆ ℝⁿ`, sup-norm | `correspondenceEGHDist_eq_hausdorffEDist_pi` | [`SupNorm.lean`](NormedGH/SupNorm.lean) |
| Lemma 4.1 for every real inner product space | `intersectionProperty_of_innerProductSpace` | [`Intersection.lean`](NormedGH/Intersection.lean) |
| Theorem 6.1 without the hypothesis `d_H(X, V) < ∞` | `theorem_6_1_general` | [`Strong.lean`](NormedGH/Strong.lean) |
| Corollary 6.2 without the hypothesis `d_H(X, V) < ∞` | `corollary_6_2_general` | [`Corollary.lean`](NormedGH/Corollary.lean) |
| Mikhailov–Tuzhilin (arXiv:2411.13539), bounded holes criterion and Hilbert space example | `mikhailov_tuzhilin_theorem_3_1`, `mikhailov_tuzhilin_example_3_1`, `shift_range_unbounded_holes` | [`Holes.lean`](NormedGH/Holes.lean) |
| Ivanov–Mikhailov–Tuzhilin ([Theorem 9.2 and Corollary 9.3](https://arxiv.org/abs/2412.18888)). The extended Gromov–Hausdorff distance from a subset of the line to the line equals its ambient Hausdorff distance. For nonempty closed subsets at finite distance, the closed neighborhoods form a geodesic. Both are obtained here as consequences of Theorem 1.1 (`theorem_1_1_general`), not by the tree argument of arXiv:2412.18888. | `ivanov_mikhailov_tuzhilin_9_2`, `ivanov_mikhailov_tuzhilin_9_3` | [`Line.lean`](NormedGH/Line.lean) |
| Ivanov–Mikhailov–Tuzhilin ([Theorem 9.5 and Corollary 9.6](https://arxiv.org/abs/2412.18888)). The distance from the integer lattice to the ambient sup-norm space of positive dimension is `1/2`, and the closed neighborhoods form a geodesic. Both are obtained here as consequences of Theorem 1.1 (`theorem_1_1_general`). | `ivanov_mikhailov_tuzhilin_9_5`, `integerLattice_dist`, `ivanov_mikhailov_tuzhilin_9_6` | [`Lattice.lean`](NormedGH/Lattice.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/GromovHausdorff/Hausdorff.lean`: `d_GH ≤ d_H`
  (`TopComb.correspondenceEGHDist_le_hausdorffEDist_range`);
* `TopComb/Convex/RadialContraction.lean`: an open set whose sections by the rays from a point
  are convex and whose cone from that point is convex is contractible
  (`TopComb.contractibleSpace_of_convex_radialCone`), a preconnected cone without opposite
  directions in a plane is convex (`TopComb.convex_of_isPreconnected_of_finrank_eq_two`), and
  `(Y × T) ∪ (D × W)` is contractible for `Y ⊆ D`, `W ⊆ T`, convex `D`, `T` and star-convex `W`
  (`TopComb.contractibleSpace_prod_union`);
* `TopComb/Manifold/OpenSubset.lean`: `Hₖ(U) = 0` for `k ≥ n` and an open proper subset `U` of a
  connected `n`-manifold (`TopComb.isZero_singularHomology_opens_of_ne_univ`);
* `TopComb/Manifold/FundamentalClassModTwo.lean`: `Hₙ(M; ℤ/2) ≠ 0` for a closed connected
  `n`-manifold (`TopComb.not_isZero_singularHomology_zmod_two`);
* vendored code: `PaperLib.Topology.MetricSpace.Correspondence` (correspondences, distortion and
  `d_GH`), `PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex` (Čech and Vietoris–Rips
  complexes, with the invariance of homology under contiguous simplicial maps,
  `singularHomologyMap_realizationMap_eq_of_areContiguous`),
  `PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem` (the natural homological nerve
  theorem for good open covers, `nerveHomologyIsoUnion` and
  `nerveHomologyIsoUnion_hom_naturality`),
  `PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve` (Hatcher's homotopy nerve theorem)
  and `PaperLib.Combinatorics.Configuration.BorsukUlam` (the Borsuk–Ulam theorem for the sup-norm
  sphere), copied verbatim from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. [`verification.log`](verification.log)
is the output of a run.

## Layout

```
NormedGH.lean               root module; imports the files below
NormedGH/Jung.lean          Chebyshev radii, J, J_s, intersection property; Section 2, Remark 2.7
NormedGH/JungValues.lean    values and bounds of Jung constants quoted in Section 2
NormedGH/Webster.lean       Lemma 3.4
NormedGH/Weak.lean          Lemmas 3.2, 3.3, Theorem 3.1, Corollary 3.5
NormedGH/NerveLemma.lean    Lemma 5.1
NormedGH/SupNorm.lean       Corollary 3.6
NormedGH/Inclusions.lean    Lemmas 5.2, 5.3
NormedGH/Intersection.lean  Lemmas 4.1, 4.2
NormedGH/Planar.lean        Lemma 4.3 (normed planes)
NormedGH/Cylindrical.lean   Lemma 4.4 (cylindrical norms)
NormedGH/Strong.lean        good covers of OnePoint V; Theorems 6.1, 1.1
NormedGH/Corollary.lean     cylindrical norms; Corollary 6.2
Audit.lean                  statements and axiom checks
scripts/verify.sh           verification of this package
NormedGH/Holes.lean                             Hole radii and the Hilbert shift
NormedGH/Line.lean                              Geodesics to the real line
NormedGH/Lattice.lean                           Integer lattices with the sup norm
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
