# Colorful Borsuk–Ulam theorems and applications

> F. Frick, Z. Wellner, *Colorful Borsuk–Ulam theorems and applications*, Journal of Fixed
> Point Theory and Applications 27 (2025), [arXiv:2309.14539](https://arxiv.org/abs/2309.14539).

This package formalizes Theorem 1.1, the covering and triangulation results of Section 3,
the simplex results of Section 4, the mass-partition results of Section 5, and the `ℤ/p`
results of Section 6, together with Theorem 2.1 and Corollary 2.2. The
other results are listed under "Not formalized". The statements concerning hyperplanes and
prescribed mass fractions use the corrections described under "Differences from the paper".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ColorfulBU`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | [`Core.lean`](ColorfulBU/Core.lean) |
| Theorem 2.1(a), (c) (Borsuk–Ulam, cited) | `theorem_2_1_a`, `theorem_2_1_c` | [`Basic.lean`](ColorfulBU/Basic.lean) |
| Theorem 2.1(b) (Borsuk, cited): odd self-maps of `Sᵈ` have odd degree | `theorem_2_1_b` | [`OddDegree.lean`](ColorfulBU/OddDegree.lean) |
| Corollary 2.2 | `corollary_2_2` | [`Basic.lean`](ColorfulBU/Basic.lean) |
| Theorem 3.1 | `theorem_3_1` | [`Triangulation.lean`](ColorfulBU/Triangulation.lean) |
| Theorem 3.2 | `theorem_3_2` | [`Covering.lean`](ColorfulBU/Covering.lean) |
| Theorem 3.3 | `theorem_3_3`, `theorem_3_3_pos` | [`Covering.lean`](ColorfulBU/Covering.lean) |
| Theorem 4.1 (Bajmóczy–Bárány, cited) | `theorem_4_1` | [`Simplex.lean`](ColorfulBU/Simplex.lean) |
| Theorem 4.2 (KKM, cited) | `theorem_4_2` | [`OpenKKM.lean`](ColorfulBU/OpenKKM.lean) |
| Theorem 4.3 | `theorem_4_3` | [`Simplex.lean`](ColorfulBU/Simplex.lean) |
| Theorem 4.4 | `theorem_4_4` | [`FaceMaps.lean`](ColorfulBU/FaceMaps.lean) |
| Corollary 4.5 | `corollary_4_5` | [`OpenKKM.lean`](ColorfulBU/OpenKKM.lean) |
| Theorem 4.7 | `theorem_4_7`, `theorem_4_7_family` | [`Envy.lean`](ColorfulBU/Envy.lean) |
| Theorem 5.1 (ham sandwich, cited) | `theorem_5_1` | [`Masses.lean`](ColorfulBU/Masses.lean) |
| Theorem 5.2 | `theorem_5_2`, `theorem_5_2_of_bounded` | [`ColorfulMasses.lean`](ColorfulBU/ColorfulMasses.lean) |
| Theorem 5.3 | `theorem_5_3`, `theorem_5_3_of_bounded`, `theorem_5_3_of_unequal_totals` | [`Masses.lean`](ColorfulBU/Masses.lean) |
| Corollary 5.4 | `corollary_5_4`, `corollary_5_4_above` | [`SeparatedMasses.lean`](ColorfulBU/SeparatedMasses.lean) |
| Corollary 5.4, all fractions in `(0, 1)` | `corollary_5_4_mixed` | [`MixedFractions.lean`](ColorfulBU/MixedFractions.lean) |
| Theorem 6.1 | `theorem_6_1` | [`CyclicLabels.lean`](ColorfulBU/CyclicLabels.lean) |
| Theorem 6.2 | `theorem_6_2` | [`CyclicCovers.lean`](ColorfulBU/CyclicCovers.lean) |
| Remark 6.3, labels | `remark_6_3_labels` | [`CyclicLabels.lean`](ColorfulBU/CyclicLabels.lean) |
| Remark 6.3, covers | `remark_6_3_covers`, `remark_6_3_covers_of_le` | [`CyclicCovers.lean`](ColorfulBU/CyclicCovers.lean) |
| Corollary 6.4 | `corollary_6_4` | [`CyclicOrbits.lean`](ColorfulBU/CyclicOrbits.lean) |
| Remark 6.5 | `remark_6_5`, `remark_6_5_orbit` | [`CyclicOrbits.lean`](ColorfulBU/CyclicOrbits.lean) |
| Theorem 6.6 | `theorem_6_6` | [`CyclicColorful.lean`](ColorfulBU/CyclicColorful.lean) |
| Remark 6.7 | `remark_6_7` | [`CyclicColorful.lean`](ColorfulBU/CyclicColorful.lean) |

**Not formalized:** Lemma 2.3 and Theorem 3.4 (Meunier–Su) are cited results that these
proofs do not use; in place of Lemma 2.3, Section 6 uses that an equivariant map to
the join sphere meets every open facet (`TopComb.JoinSphere.exists_support_eq_facet`, from Dold's
theorem). Remark 4.6 is an informal observation about a proof. The illustrative examples and
Figure 1 are not formalized, and the question at the end of Section 5 is open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Unit sphere | `TopComb.Examples.Sphere` | [`BorsukUlam.lean`](../../lib/TopComb/BorsukUlam.lean) |
| Rows in intersecting cube facets | `RowsICF` | [`Core.lean`](ColorfulBU/Core.lean) |
| Centrally symmetric triangulation | `TopComb.CSTriangulation` | [`Simplicial/CSTriangulation.lean`](../../lib/TopComb/Simplicial/CSTriangulation.lean) |
| Signed labels and complementary edges | `SignedLabel`, `HasComplementaryEdge` | [`Triangulation.lean`](ColorfulBU/Triangulation.lean) |
| Simplex and Radon partition | `SimplexPoint`, `simplexFace`, `HasRadonPartition` | [`Simplex.lean`](ColorfulBU/Simplex.lean) |
| Face-preserving map | `FacePreserving` | [`FaceMaps.lean`](ColorfulBU/FaceMaps.lean) |
| Open KKM cover | `IsOpenKKMCover` | [`OpenKKM.lean`](ColorfulBU/OpenKKM.lean) |
| Measures vanishing on hyperplanes | `TopComb.MassPartition.NullHyperplanes` | [`HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| Oriented half-spaces | `TopComb.MassPartition.upperHalf`, `TopComb.MassPartition.lowerHalf` | [`HalfSpace.lean`](../../lib/TopComb/MassPartition/HalfSpace.lean) |
| Compatibility of measure families | `CompatibleMassFamilies`, `Maximizes`, `Minimizes` | [`ColorfulMasses.lean`](ColorfulBU/ColorfulMasses.lean) |
| Separation by a point | `SeparatedConvexSupports` | [`SeparatedMasses.lean`](ColorfulBU/SeparatedMasses.lean) |
| Join sphere `(∂Δ_{p−1})^{*d}` | `TopComb.JoinSphere.joinSphereCx` | [`JoinSphere.lean`](../../lib/TopComb/Covering/JoinSphere.lean) |
| Face labelled with a whole orbit | `HasOrbitFace` | [`CyclicLabels.lean`](ColorfulBU/CyclicLabels.lean) |

**Signed labels.** `SignedLabel d` is `Fin (d + 1) × Bool`. The absolute label represented by
`i` is `i.val + 1`; `true` means a positive sign. Covering signs use the same Boolean
convention. `CSTriangulation` includes an equivariant homeomorphism from the geometric
realization of an abstract simplicial complex to the sphere.

**Simplex.** `SimplexPoint d` is the subtype of nonnegative vectors whose coordinates sum to
one. Faces are specified by the coordinates that vanish; `simplexFace J` is the library's face
`TopComb.FairDivision.simplexFace J` read on `SimplexPoint d` (`simplexFace_eq_preimage`). A
Radon partition is a pair of points in complementary faces with equal images. Stochastic
matrices in Theorem 4.7 are encoded as functions from row labels to simplex points.

**Half-spaces.** A parameter `u : Sphere d` has normal `sphereNormal u` and offset
`sphereOffset u`. The positive half-space is `{x | b ≤ ⟪x, z⟫}` and the negative half-space
is `{x | ⟪x, z⟫ ≤ b}`. The two poles have zero normal and nonzero offset and represent the
pairs `(∅, ℝᵈ)` and `(ℝᵈ, ∅)`. `NullHyperplanes` expresses the measure regularity used in
the arguments, allowing finite measures that vanish on every affine hyperplane. This positive
half-space convention reverses the paper's sphere parametrization; replacing `u` by `-u`
exchanges the conventions, and each conclusion quantifies the orientation. The library's other
encoding of oriented hyperplanes by points of `ℝ^{d+1}` has the same normal and offset
(`TopComb.MassPartition.sphereNormal_eq_hypNormal`), and `NullHyperplanes` is its `IsMass` for
finite measures (`TopComb.MassPartition.isMass_iff_nullHyperplanes`).

**`ℤ/p`-spaces.** `ℤ/p` acts multiplicatively as `TopComb.JoinSphere.Cyc p`, so `ofAdd c • A`
is the translate of `A` by `c`. A space homeomorphic to `Sⁿ` is given by a homeomorphism
`e : X ≃ₜ Sphere n`; the action on `X` is any continuous action. A `ℤ/p`-equivariant
triangulation of `Sⁿ` is an abstract simplicial complex `K` with a simplicial action
(`K.IsSimplicialAction (Cyc p)`) and a homeomorphism `|K| ≃ₜ Sphere n`; the homeomorphism need
not be equivariant, and `ℤ/p` acts on `|K|` through the action on vertices. This is the
counterpart for `ℤ/p` of the encoding `CSTriangulation` used for `p = 2`. A labelling of a
complex is a map `V → Fin d × ZMod p` that adds `c` to the second coordinate under translation by
`c`; the facet labels `{(i, u) | u ≠ s i}` of the join sphere correspond to a choice
`s : Fin d → ZMod p`.

## Differences from the paper

**Theorem 4.7.** The printed definition of `S(d)` uses `d × d` matrices, while the theorem
indexes rows and columns by `[d + 1]`. `theorem_4_7` uses the intended `(d + 1) × (d + 1)`
stochastic matrices. This reading is confirmed by the author.

**Theorems 5.2 and 5.3.** The paper states both theorems for finite Borel measures on `ℝᵈ` for
which hyperplanes are null, with an affine hyperplane `H` in the conclusion; Theorem 5.3 asserts
a hyperplane with `μ_i(H⁺) − μ_i(H⁻) = μ_j(H⁺) − μ_j(H⁻)` for all `i, j ∈ [d+1]`. With affine
hyperplanes the statements hold for measures with bounded supports (`theorem_5_2_of_bounded`,
`theorem_5_3_of_bounded`), and for Theorem 5.3 also when two total masses differ
(`theorem_5_3_of_unequal_totals`). They do not hold for the Gaussian measures `N(0,1)` and
`N(1,1)` on `ℝ`: no affine hyperplane gives them equal differences, and for Theorem 5.2 the same
holds for the families `M_1 = M_2` of these two measures. `theorem_5_2` and `theorem_5_3`
therefore use the parametrization of half-spaces by `u ∈ Sᵈ` from the paper's proof, which
includes the two degenerate half-space pairs `(∅, ℝᵈ)` and `(ℝᵈ, ∅)` at the poles. This correction
is confirmed by the author.

**Theorem 5.2.** The conclusion of `theorem_5_2` states the hyperplane parameter and the
permutation explicitly ("there are `H` and `π`"), which the printed statement leaves implicit.
This reading is confirmed by the author.

**Corollary 5.4.** The printed range is `αᵢ ∈ (0, 1)`. `corollary_5_4` treats fractions all
strictly above `1/2`, all strictly below `1/2`, or all equal to `1/2`. The strict cases use the
normalization corresponding to `|2αᵢ - 1| μᵢ(ℝᵈ) = 1`, in place of the printed
`αᵢ μᵢ(ℝᵈ) = 1`, so that the common signed difference gives the prescribed fractions. This
correction is confirmed by the author. The printed separation hypothesis refers to the supports.
`SeparatedConvexSupports`, used in `corollary_5_4`, requires each hyperplane through the given
point to miss the convex hull of at least one support. This ensures that a hyperplane with
positive mass on both sides for every measure cannot pass through that point; the support-only
condition does not ensure this for disconnected supports. This reading is confirmed by the
author. `corollary_5_4` also assumes positive total mass for every measure, as the normalization
implicitly does: for `μ₁ = 0` and `μ₂ = μ₃` in `ℝ³` with `α₂ ≠ α₃` the separation hypothesis
holds, but no hyperplane gives the prescribed fractions. This convention is confirmed by the
author.

`corollary_5_4_mixed` treats all fractions `αᵢ ∈ (0, 1)`, also on different sides of `1/2`, under the
same hypotheses on the measures and on the point. The proof replaces the common normalization by the
map with the coordinates `Dᵢ − (2αᵢ − 1) μᵢ(ℝᵈ) h`, where `Dᵢ` is the difference of the measures of the
two half-spaces and `h` is the truncated signed distance from the point.

**Theorems 5.1, 5.2, 5.3 and Corollary 5.4.** The affine-hyperplane statements assume `d > 0`,
as the paper implicitly does. This convention is confirmed by the author.

**Theorems 6.1 and 6.2, Remark 6.3, Corollary 6.4 and Remark 6.5.** The paper fixes a free
`ℤ/p`-action on `Sⁿ`, and Theorem 6.1 and the first claim of Remark 6.3 take a `ℤ/p`-equivariant
triangulation of it. `theorem_6_1` and `remark_6_3_labels` hold for every simplicial action on a
complex `K` with `|K| ≅ Sⁿ`, free or not. `theorem_6_2`, `remark_6_3_covers`, `corollary_6_4`,
`remark_6_5` and `remark_6_5_orbit` hold for every continuous action on a space homeomorphic to
`Sⁿ`, free or not. The second claim of Remark 6.3 is printed for `n = (p − 1)d`;
`remark_6_3_covers_of_le` also gives it for `n ≥ (p − 1)d`, which is how Remark 6.5 uses it. In
Corollary 6.4 the shift `α` is nonnegative and the orbit point mapped to `y − (α, …, α)` is
`ofAdd (-1) • x`.

**Theorem 6.6.** The paper fixes a free `ℤ/p`-action on `Sⁿ`, `n = (p − 1)d − 1`, and its proof
uses fine `ℤ/p`-equivariant triangulations. `theorem_6_6` takes `Sⁿ` as the realization of a
complex `K` with a simplicial `ℤ/p`-action that is free on `|K|`. This convention is confirmed by
the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Prescribed positive half-space differences | `exists_positive_halfDiff` | [`SeparatedMasses.lean`](ColorfulBU/SeparatedMasses.lean) |
| Bisection of finite measures with positive total mass | `bisect_finite_measures` | [`SeparatedMasses.lean`](ColorfulBU/SeparatedMasses.lean) |
| Remark 6.7 on a triangulated sphere with a free simplicial involution | `remark_6_7_complex` | [`CyclicColorful.lean`](ColorfulBU/CyclicColorful.lean) |
| Positive matchings for signed probability weights | `TopComb.exists_perm_pos_of_signed_row_col_sums` | [`SignedMatching.lean`](../../lib/TopComb/Combinatorics/SignedMatching.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb.BorsukUlam` for odd-map zeros and antipodal coincidence,
  `TopComb.BorsukUlamSurjective` for odd self-map surjectivity, and `TopComb.Index.BorsukDegree`
  for Borsuk's odd-degree theorem (from the vendored
  `PaperLib.Analysis.BrouwerDegree.Borsuk`), for Theorem 2.1(b);
* `TopComb.Index.Crosspolytope` for deleted-join coordinates and compact covering arguments;
* `TopComb.Combinatorics.SignedMatching` for the colorful covering theorem's matching argument;
* `TopComb.FairDivision.KKM` for the closed colorful KKM theorem used in Theorem 4.7;
* `TopComb.MassPartition.HalfSpace` for continuity and identities of half-space masses;
* `TopComb.Covering.JoinSphere` and `TopComb.Covering.JoinSpine` for the join sphere and
  equivariant maps onto its open facets, `TopComb.Simplicial.FineSubdivision` for fine
  equivariant subdivisions, and `TopComb.Combinatorics.Pseudomanifold.KKM` for barycenter
  estimates and the separation of closed sets with empty intersection;
* `TopComb.Simplicial.SphereFaces` for the face-size bound of a triangulated sphere
  (`AbstractSimplicialComplex.card_le_of_injective_sphere`, by invariance of domain), and
  `TopComb.Covering.JoinSphereHomeomorph` with `TopComb.Index.CrosspolytopeHomeomorph` for the
  antipodal homeomorphism of the cross-polytope boundary with the round sphere
  (`JoinSphere.realizationHomeomorphSphere`) used in Remark 6.7;
* TauCeti's abstract simplicial complexes, realizations and compactness theorem;
* the vendored Borsuk–Ulam proof in `PaperLib`, licensed as recorded in
  [`Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also audits and replays
`BorsukUlamSurjective`, `Combinatorics.SignedMatching`, `MassPartition.HalfSpace`,
`Covering.JoinSphere`, `Covering.JoinSpine`, `Covering.JoinSphereHomeomorph`,
`Simplicial.FineSubdivision`, `Simplicial.SphereFaces` and `Index.BorsukDegree` in `TopComb`,
and replays `PaperLib.Analysis.BrouwerDegree.Borsuk`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
ColorfulBU/Basic.lean             Borsuk–Ulam and surjectivity
ColorfulBU/OddDegree.lean         Theorem 2.1(b), odd maps have odd degree
ColorfulBU/Triangulation.lean     signed labels on centrally symmetric triangulations
ColorfulBU/Covering.lean          colorful and uncolored antipodal covers
ColorfulBU/Core.lean              colorful Borsuk–Ulam theorem
ColorfulBU/Simplex.lean           Radon partitions and the Radon–KKM alternative
ColorfulBU/FaceMaps.lean          maxima of face-preserving simplex maps
ColorfulBU/OpenKKM.lean           open KKM and colorful KKM covers
ColorfulBU/Envy.lean              stochastic-matrix comparison theorem
ColorfulBU/Masses.lean            bisection and equal half-space differences
ColorfulBU/ColorfulMasses.lean    colorful half-space masses
ColorfulBU/SeparatedMasses.lean   prescribed fractions under convex-support separation
ColorfulBU/MixedFractions.lean    prescribed fractions on different sides of 1/2
ColorfulBU/CyclicLabels.lean      ℤ/p-equivariant labellings of triangulated spheres
ColorfulBU/CyclicCovers.lean      ℤ/p-translates of closed covers
ColorfulBU/CyclicOrbits.lean      orbit values of continuous maps
ColorfulBU/CyclicColorful.lean    colorful ℤ/p covering theorem
Audit.lean                        statements and axiom checks
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
