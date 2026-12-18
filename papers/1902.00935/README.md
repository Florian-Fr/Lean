# Borsuk-Ulam theorems for products of spheres and Stiefel manifolds revisited

> Y. H. Chan, S. Chen, F. Frick, J. T. Hull, *Borsuk-Ulam theorems for products of spheres and
> Stiefel manifolds revisited*, Topol. Methods Nonlinear Anal. 55 (2020),
> [arXiv:1902.00935](https://arxiv.org/abs/1902.00935).

Theorem 1.1 and the numbered results of Sections 2–3 are formalized, apart from the cited
Theorem 2.2. The cited Lemma 2.1 is formalized for compact oriented manifolds with boundary, and
separately for balls and the product of upper hemispheres. The assertion before Corollary 3.5
that the restricted frame space is a submanifold of codimension `k.choose 2` of the Stiefel
manifold is formalized. The paper's degree invariant is identified with the coefficient of the
top monomial in the Euler polynomial over `ZMod 2`.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`StiefelBU`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_via_3_3` | [`Stiefel.lean`](StiefelBU/Stiefel.lean) |
| Lemma 2.1 (Outerelo–Ruiz, cited), balls and hemisphere products | `lemma_2_1`, `lemma_2_1_B` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Lemma 2.1 (Outerelo–Ruiz, cited), sum of local degrees | `lemma_2_1_localDegrees`, `lemma_2_1_B_localDegrees` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Lemma 2.1 (Outerelo–Ruiz, cited), compact oriented manifolds with boundary | `lemma_2_1_manifold`, `lemma_2_1_boundaryClass` | [`Manifold.lean`](StiefelBU/Manifold.lean) |
| Lemma 2.1, boundary and sphere orientations | `lemma_2_1_boundaryOrientation`, `lemma_2_1_sphereOrientation` | [`Manifold.lean`](StiefelBU/Manifold.lean) |
| Lemma 2.3 | `lemma_2_3` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Lemma 2.4, zero count | `lemma_2_4_odd_iff` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Lemma 2.4, zero obstruction | `lemma_2_4` | [`Products.lean`](StiefelBU/Products.lean) |
| Theorem 2.5 | `theorem_2_5`, `theorem_2_5_degree` | [`Products.lean`](StiefelBU/Products.lean), [`Degree.lean`](StiefelBU/Degree.lean) |
| Remark 2.6 | `remark_2_6_zero`, `remark_2_6_one`, `remark_2_6_ivt`, `remark_2_6_maps` | [`Products.lean`](StiefelBU/Products.lean), [`ZeroSphere.lean`](StiefelBU/ZeroSphere.lean) |
| Remark 2.6, degree values | `remark_2_6_zero_degree`, `remark_2_6_one_degree` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Remark 2.7 | `remark_2_7_eq`, `remark_2_7_zero`, `remark_2_7_one`, `remark_2_7_dii` | [`Products.lean`](StiefelBU/Products.lean) |
| Remark 2.7, degree values | `remark_2_7_eq_degree`, `remark_2_7_zero_degree`, `remark_2_7_one_degree` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Remark 2.8 | `remark_2_8_rec`, `remark_2_8_binomial`, `remark_2_8` | [`Products.lean`](StiefelBU/Products.lean) |
| Remark 2.8, degree values | `remark_2_8_rec_degree`, `remark_2_8_binomial_degree`, `remark_2_8_degree` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Remark 2.9 | `remark_2_9`, `remark_2_9_mlvz` | [`Products.lean`](StiefelBU/Products.lean) |
| Remark 2.9, degree value | `remark_2_9_degree` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Theorem 3.1 (Fadell–Husseini, cited) | `theorem_3_1` | [`Stiefel.lean`](StiefelBU/Stiefel.lean) |
| Lemma 3.2 | `lemma_3_2`, `lemma_3_2_degree` | [`Stiefel.lean`](StiefelBU/Stiefel.lean), [`Degree.lean`](StiefelBU/Degree.lean) |
| Theorem 3.3 | `theorem_3_3`, `theorem_3_3_degree` | [`Stiefel.lean`](StiefelBU/Stiefel.lean), [`Degree.lean`](StiefelBU/Degree.lean) |
| Example 3.4 | `example_3_4` | [`Stiefel.lean`](StiefelBU/Stiefel.lean) |
| Assertion before Corollary 3.5: `M ⊆ V_{n,k}` is a submanifold of codimension `k.choose 2` | `restricted_submanifold_codimension`, `isRegularLevel_gramMap`, `isRegularLevel_restrictedMap`, `restrictedHomeomorph`, `stiefelHomeomorph` | [`Codimension.lean`](StiefelBU/Codimension.lean) |
| Assertion before Corollary 3.5: `M` is `(ℤ/2)^k`-invariant | `restrictedFrameSet_negAt` | [`Restricted.lean`](StiefelBU/Restricted.lean) |
| Corollary 3.5 | `corollary_3_5` | [`Restricted.lean`](StiefelBU/Restricted.lean) |

**Not formalized:** Theorem 2.2 (Kushkuley–Balanov) is cited background and is not used by these
proofs.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| degree form of `r(n; V)` | `TopComb.Products.degParity` | [`RamosDegree/Basic.lean`](../../lib/TopComb/Index/Products/RamosDegree/Basic.lean) |
| coefficient form of `r(n; V)` | `TopComb.Products.ramosParity` | [`Ramos.lean`](../../lib/TopComb/Index/Products/Ramos.lean) |
| product of upper hemispheres | `TopComb.Products.closedBset`, `TopComb.Products.Bset`, `TopComb.Products.boundaryBset` | [`Chart.lean`](../../lib/TopComb/Index/Products/RamosDegree/Chart.lean) |
| hemisphere coordinates | `TopComb.Products.DegreeSpace`, `TopComb.Products.chartB` | [`Chart.lean`](../../lib/TopComb/Index/Products/RamosDegree/Chart.lean) |
| admissible equivariant map | `TopComb.Products.IsAdmissible` | [`RamosDegree/Basic.lean`](../../lib/TopComb/Index/Products/RamosDegree/Basic.lean) |
| local degree at a zero | `TopComb.brouwerLocalIndex` | [`LocalIndex.lean`](../../lib/TopComb/Obstruction/LocalIndex.lean) |
| sphere `Sⁿ` | `TopComb.Examples.Sphere` | [`Antipodal.lean`](../../lib/TopComb/Index/Antipodal.lean) |
| Stiefel manifold `V_{n,k}` | `TopComb.Z2.Stiefel k n` | [`Spaces.lean`](../../lib/TopComb/Index/Spaces.lean) |
| generator acting on a frame | `TopComb.Z2.Stiefel.negAt` | [`Stiefel.lean`](../../lib/TopComb/Index/Products/Stiefel.lean) |
| characters with two nonzero coordinates | `PairIndex`, `pairChars` | [`Stiefel.lean`](StiefelBU/Stiefel.lean) |
| restricted frame space `M` | `restrictedFrameSet`, `RestrictedFrame`, `restrictedNegAt` | [`Restricted.lean`](StiefelBU/Restricted.lean) |
| `k`-tuples of vectors `(ℝⁿ)ᵏ`, Gram map | `FrameSpace`, `gramMap`, `gramTarget` | [`Codimension.lean`](StiefelBU/Codimension.lean) |
| Gram map with the map `h` of Corollary 3.5 | `restrictedMap`, `restrictedTarget`, `VanishIndex` | [`Codimension.lean`](StiefelBU/Codimension.lean) |
| inclusion `M → V_{n,k}` of level sets | `restrictedInclusion` | [`Codimension.lean`](StiefelBU/Codimension.lean) |
| normalized map `f/|f|` on the boundary | `TopComb.BoundaryDegree.boundaryMap` | [`BoundaryDegree.lean`](../../lib/TopComb/Index/BoundaryDegree.lean) |
| boundary orientation class `∂[W, ∂W]` | `TopComb.BoundaryDegree.boundaryClass` | [`BoundaryDegree.lean`](../../lib/TopComb/Index/BoundaryDegree.lean) |
| orientation class of the sphere | `TopComb.BoundaryDegree.sphereClass` | [`BoundaryDegree.lean`](../../lib/TopComb/Index/BoundaryDegree.lean) |
| regular level set | `TopComb.Manifold.IsRegularLevel` | [`RegularLevel.lean`](../../lib/TopComb/Manifold/RegularLevel.lean) |

**Characters and parity.** A character is a finite set of generator indices: membership records
where that generator acts by `-1`. For `χ : ι → Finset (Fin k)`, `ramosParity` is the coefficient
of `∏ i, uᵢ^(n i)` in `∏ j, ∑ i ∈ χ j, uᵢ`, with coefficients in `ZMod 2`. Coordinates and
generators are numbered from zero. Sum types and dependent pairs index direct sums of character
representations; `twoChars a b c` groups the two-factor characters into blocks of types `{0,1}`,
`{0}` and `{1}`.

**Degree coordinates.** `closedBset` is the paper's product `B` of closed upper hemispheres,
`Bset` is its interior, and `boundaryBset` is its boundary. The chart `chartB` identifies the
closed unit ball in `DegreeSpace n = ∏ i, ℝ^(n i)`, with the product supremum norm, with `B`.
For a linear identification `L : ℝ^N ≃L[ℝ] DegreeSpace n`, `degParity n L F` is the Brouwer
degree of `L ∘ F ∘ chartB` on the open unit ball at zero, reduced modulo two. The boundary
comparison identifies it with the normalized boundary degree in positive dimension. Its
value is independent of `L` and of the admissible map, and `degree_eq_coefficient` identifies
it with `ramosParity`. Admissibility means continuity, generator equivariance and absence of
zeros on `boundaryBset`; it places no regularity condition on interior zeros.

**Zero counts.** `lemma_2_4_odd_iff` counts the finite zero set in `closedBset`. Its
local-homeomorphism condition is stated for `L ∘ F ∘ chartB` at the zeros in the open unit
ball. Admissibility makes the zero sets in the closed and open hemisphere products equal.
The sum identities in Lemma 2.1 use the local homological index `brouwerLocalIndex` in fixed
Euclidean coordinates and do not require regular zeros.

**Theorem 3.3.** `theorem_3_3` writes the positive ambient dimension `n` as `m + 1`. Its
target-dimension condition is `N + k.choose 2 = k * m`, the paper's equality without subtraction.

**Restricted frames.** `RestrictedFrame k n` is the subtype of orthonormal frames whose vector
`j` is supported on the first `n - k + j + 1` coordinates. This is the carrier of the paper's
`M ⊆ S^(n-k) × S^(n-k+1) × ⋯ × S^(n-1)` with its subspace topology.

**Manifolds with boundary.** In `lemma_2_1_manifold` the compact manifold `W` is a compact
Hausdorff space containing its interior, an oriented `(m + 2)`-manifold `M`, as an open subset
`ι(M)` whose complement `∂W` is collared and is a manifold of dimension `m + 1`. The relative
fundamental class `[W, ∂W]` goes to the boundary orientation class `∂[W, ∂W]` under the connecting
morphism; the hypothesis `hB` says that the orientation of `∂W` is the one it induces, and
`lemma_2_1_boundaryOrientation` provides it. The sphere `S(V)`, `dim V = m + 2`, is oriented as
the boundary of the unit ball by `sphereClass`, the radial image of the local orientation of `V`
at `0`; `lemma_2_1_sphereOrientation` provides this orientation for `m ≥ 1`. Local degrees are
the local homological indices of `f ∘ ι` at its zeros. `lemma_2_1_boundaryClass` states the same
identity in homology, `f̂_*∂[W, ∂W] = (∑ local degrees) • sphereClass`, without orientations of
`∂W` or `S(V)` as manifolds. The boundary may be disconnected.

**Regular level sets.** `FrameSpace k n` is `(ℝⁿ)ᵏ` with its Euclidean inner product. The Stiefel
manifold is the level set of the Gram map `x ↦ (⟪x_i, x_j⟫)_{i ≤ j}` at the identity matrix, and
`M` is the level set of the Gram map together with the coordinates `t ≥ n - k + j + 1` of vector
`j` (the paper's map `h`). Both are regular level sets, so they are `C^∞` manifolds of dimensions
`k * n - (k + 1).choose 2` and `k * (n - k)`; `stiefelHomeomorph` and `restrictedHomeomorph`
identify them with `Z2.Stiefel k n` and `RestrictedFrame k n`.

## Differences from the paper

**Lemma 2.1.** The paper states, for a compact oriented `(n+1)`-manifold `W` with boundary `X` and a
continuous `f : W → ℝ^{n+1}` with finitely many zeros, none on `X`, that the degree of `x ↦
f(x)/|f(x)|` on `X` is the sum of the local degrees of `f` at its zeros. `lemma_2_1_manifold`
assumes `n ≥ 1`. A compact manifold with boundary is given by its oriented interior, an open subset
whose complement is collared and is a manifold (for topological manifolds with boundary the collar
exists by Brown's theorem). The orientations of `X` and `Sⁿ` are the boundary orientations, stated
as hypotheses whose existence is proved for `X` and, for `n ≥ 2`, for `Sⁿ`; for `n = 1`,
`lemma_2_1_boundaryClass` states the identity in homology. The target is a real inner product space
`V` of dimension `n + 1`. These readings are confirmed by the author.

**Codimension of `M`.** The paper asserts that `M` is a submanifold of `V_{n,k}` of codimension
`k.choose 2`. `restricted_submanifold_codimension` assumes `k ≤ n` and states this for the manifold
structures of `M` and `V_{n,k}` as regular level sets in `(ℝⁿ)ᵏ`: their dimensions differ by
`k.choose 2`, and the inclusion is a topological embedding and a `C^∞` immersion. These readings are
confirmed by the author.

**Lemma 2.3.** The paper states that the degree modulo `2` of `f̂ : ∂B → S(V)` is the same for
all `(ℤ/2)^k`-equivariant maps `f` that have no zero on `∂B` and only isolated zeros. `lemma_2_3`
applies to all admissible maps (equivariant, without zeros on `∂B`), without the condition on
isolated zeros. This stronger form is confirmed by the author.

**Lemma 2.4, Remark 2.6, Theorem 3.3 and Example 3.4.** The paper states nonexistence of
equivariant maps to a representation sphere. `lemma_2_4`, `theorem_3_3` and `example_3_4`
state the equivalent zero property for maps to the representation, and `remark_2_6_maps`
states the corresponding existence equivalence for maps without zeros. Radial normalization
relates these formulations. This reading is confirmed by the author.

**Theorem 2.5 and Remarks 2.7–2.8.** The recursion of Theorem 2.5 expresses
`r(n_1, …, n_k; ⊕_{i≤n} V_{α_i})` as the sum over `j` of
`⟨α_n, ε_j⟩ r(n_1, …, n_j − 1, …, n_k; ⊕_{i<n} V_{α_i})`; for `n_j = 0` the term has a sphere of
dimension `−1`. Such a term is read as zero: `theorem_2_5` omits these terms; `remark_2_7_eq` treats
positive dimension, `remark_2_7_zero` treats dimension zero, and `remark_2_8_rec` uses explicit zero
branches. Their degree forms use the same convention. This convention is confirmed by the author.

**Remark 2.6.** If `t` of the factors are `S⁰`, the boundary `∂B` has `2^t` components, and the
paper defines the degree on `∂B` as `f̂_*(1, …, 1)` over these components. In Lean the closed
upper hemisphere of `S⁰` is its positive point `{+1}`, so `B` and the zero count use the
component on which every `S⁰` coordinate is `+1`. This is the reading that gives
`lemma_3_2_degree`. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Degree parity equals the Euler polynomial coefficient | `degree_eq_coefficient` | [`Degree.lean`](StiefelBU/Degree.lean) |
| Degree parity is independent of target coordinates | `TopComb.Products.degParity_independent_targetEquiv` | [`RamosDegree/Basic.lean`](../../lib/TopComb/Index/Products/RamosDegree/Basic.lean) |
| Moment-curve reference map and its exact zero count | `TopComb.Products.RamosReference.ncard_referenceZeros`, `TopComb.Products.RamosReference.degParity_referenceMap_eq_ramosParity` | [`RamosReference.lean`](../../lib/TopComb/Index/Products/RamosReference.lean), [`RamosReferenceDegree.lean`](../../lib/TopComb/Index/Products/RamosReferenceDegree.lean) |
| Parity criterion for finite character index types | `theorem_3_3_of_parity` | [`Stiefel.lean`](StiefelBU/Stiefel.lean) |
| Parity preserved by reindexing factors or summands | `TopComb.Products.ramosParity_reindex_factors`, `TopComb.Products.ramosParity_reindex` | [`Ramos.lean`](../../lib/TopComb/Index/Products/Ramos.lean) |
| Equivariant extension from closed invariant frame sets | `TopComb.Z2.Stiefel.exists_equivariant_extension` | [`StiefelExtension.lean`](../../lib/TopComb/Index/Products/StiefelExtension.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.Index.Products.Ramos` for the parity invariant, recursion and coefficient obstruction;
* `TopComb.Index.Products.RamosDegree.Basic`, `RamosDegree.Chart`, `RamosDegree.Invariant` and
  `RamosDegreeComparison` for hemisphere coordinates, boundary degree, parity independence
  and the degree/coefficient identification;
* `TopComb.Obstruction.LocalIndex` for the sum of local homological indices;
* `TopComb.Index.BoundaryDegree` and `TopComb.Index.SphereDegree` for the boundary degree of
  compact manifolds with boundary, the boundary orientations and sphere orientations;
* `TopComb.Manifold.RegularLevel` for regular level sets and maps into them;
* `TopComb.Index.Hyperoctahedral.Avoid`, `Collar`, `TopComb.Obstruction.RadialCollar`,
  `TopComb.Index.Products.SphereStrata`, `RamosDegree.Avoid` and `RamosInvariance` for finite-group
  approximation, small coordinate strata and the pairing of collar pieces;
* `TopComb.Index.Products.RamosReference`, `RamosReferenceRegular` and `RamosReferenceDegree`
  for the reference map, its regular zeros and its degree computation;
* `TopComb.Index.Products.Stiefel` for the Stiefel action, Vandermonde coefficient and
  zero theorems;
* `TopComb.Index.Products.StiefelExtension` for equivariant Tietze extension;
* `TopComb.Index.Products.Count`, `Hopf` and `TopComb.Combinatorics.Binary` for choice counts,
  the Borsuk–Ulam theorem and Lucas's parity criterion;
* Mathlib's polynomial, linear-algebra, Tietze, smooth approximation, Hausdorff-dimension and
  inverse-function APIs, and TauCeti's degree theory, local and relative fundamental classes,
  level-set charts and Stiefel manifold;
* the transitive vendored topology used by the shared library, with attribution in
  [`lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs
[`lib/Audit/BoundaryDegree.lean`](../../lib/Audit/BoundaryDegree.lean),
[`lib/Audit/RegularLevel.lean`](../../lib/Audit/RegularLevel.lean),
[`lib/Audit/Ramos.lean`](../../lib/Audit/Ramos.lean) and
[`lib/Audit/RamosDegree.lean`](../../lib/Audit/RamosDegree.lean) and replays the shared library
modules it uses. [`verification.log`](verification.log) is the output of a run.

## Layout

```
StiefelBU/Products.lean    parity recursion and sphere-product consequences
StiefelBU/ZeroSphere.lean  maps with a zero-dimensional sphere factor
StiefelBU/Stiefel.lean     Stiefel zero theorems and the power-of-two example
StiefelBU/Restricted.lean  restricted frames and Corollary 3.5
StiefelBU/Degree.lean      boundary degree, invariant comparison and degree consequences
StiefelBU/Manifold.lean    Lemma 2.1 for compact oriented manifolds with boundary
StiefelBU/Codimension.lean the restricted frames as a submanifold of codimension k.choose 2
Audit.lean                 statements and axiom checks
scripts/verify.sh          verification of this package
verification.log           output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
