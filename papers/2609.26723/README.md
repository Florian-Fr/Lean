# Counterexamples to the Ramos conjecture for two hyperplanes

> F. Frick, *Counterexamples to the Ramos conjecture for two hyperplanes*,
> [arXiv:2609.26723](https://arxiv.org/abs/2609.26723).

The package formalizes Theorem 1.1 with the remarks after it (smooth densities, the variant with
uniform measures on ellipsoids, with their centers and covariances), Corollary 1.2 with
`Δ(6,2) = 10`, the negation of Ramos' conjecture for two hyperplanes, Propositions 2.1 and 3.1,
Lemmas 3.2 and 4.1, Theorem 3.3 with its consequences (4) and (5), equations (2) and (3), and
Corollary 5.1 with `p₊(4) = 6`. The upper
bound of Corollary 1.2 rests on the bound of Mani-Levitska, Vrećica and Živaljević, the lower
bounds of Corollary 5.1 on the sharp values of Blagojević, Frick, Haase and Ziegler, and its odd
upper bound on the bound of Balan, Casazza and Edidin; all three are proved in the library. The
genericity assertion cited in the proof of Corollary 5.1 is formalized: the families of `2r − 1`
rank-one measurements that do phase retrieval form an open dense set. The remaining statements,
which rely on cited theorems or are remarks, are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`RamosCounterexamples`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_delta`, `six_gaussian_counterexample`, `six_measure_threshold_lower` | [`Results.lean`](RamosCounterexamples/Results.lean) |
| Theorem 1.1, `Δ(4n−2,2) ≥ 6n−2` for the number `Δ` | `theorem_1_1_delta2` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| Theorem 1.1, smooth positive densities | `theorem_1_1_smooth_densities`, `TopComb.MassPartition.multivariateGaussian_has_smooth_positive_density` | [`Variants.lean`](RamosCounterexamples/Variants.lean), [`Density.lean`](../../lib/TopComb/MassPartition/Density.lean) |
| `Δ(2,2) = 3` (Hadwiger, cited in Section 1) | `delta2_two` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| `Δ(m,2) ≥ ⌈3m/2⌉` (Avis, Ramos, cited in Section 1) | `TopComb.MassPartition.three_mul_le_of_equipartProp`, `TopComb.MassPartition.three_mul_le_delta2` | [`AvisRamos.lean`](../../lib/TopComb/MassPartition/MomentCurve/AvisRamos.lean), [`TwoHyperplanes.lean`](../../lib/TopComb/MassPartition/TwoHyperplanes.lean) |
| Section 1, cases of equality (cited) | `TopComb.MassPartition.delta2_two_pow_sub_one`, `TopComb.MassPartition.delta2_two_pow`, `TopComb.MassPartition.delta2_two_pow_add_one` | [`TwoHyperplanes.lean`](../../lib/TopComb/MassPartition/TwoHyperplanes.lean) |
| Ramos' conjecture for two hyperplanes (Section 1) and its failure | `RamosConjectureTwo`, `not_ramosConjectureTwo`, `delta2_ne_ramos` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| `Δ(m,2) ≤ m + 2^{⌊log₂ m⌋}` (Mani-Levitska–Vrećica–Živaljević, cited) | `TopComb.MassPartition.equipartProp_mlvz`, `delta2_le_mlvz` | [`TestMap.lean`](../../lib/TopComb/MassPartition/TestMap.lean), [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| Corollary 1.2 | `corollary_1_2`, `corollary_1_2_upper`, `corollary_1_2_lower` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean), [`Results.lean`](RamosCounterexamples/Results.lean) |
| `Δ(6,2) = 10` | `delta2_six`, `six_measure_threshold_lower` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean), [`Results.lean`](RamosCounterexamples/Results.lean) |
| Proposition 2.1 | `proposition_2_1` | [`Results.lean`](RamosCounterexamples/Results.lean) |
| Equation (2) | `TopComb.PhaseRetrieval.add_sum_reconstruction`, `TopComb.PhaseRetrieval.DoesPR.exists_posDef` | [`Basic.lean`](../../lib/TopComb/PhaseRetrieval/Basic.lean) |
| Proposition 3.1 | `proposition_3_1`, `commonEquipartition_iff_normal_pair` | [`Results.lean`](RamosCounterexamples/Results.lean), [`CommonNormals.lean`](RamosCounterexamples/CommonNormals.lean) |
| Equation (3) | `TopComb.MassPartition.isEquipartition_multivariateGaussian_iff` | [`GaussCriterion.lean`](../../lib/TopComb/MassPartition/GaussCriterion.lean) |
| Lemma 3.2 | `lemma_3_2`, `not_equipartProp_of_prpsd` | [`Results.lean`](RamosCounterexamples/Results.lean), [`Transfer.lean`](RamosCounterexamples/Transfer.lean) |
| Theorem 3.3 with (4) and (5) | `theorem_3_3`, `equation_4`, `equation_5` | [`Results.lean`](RamosCounterexamples/Results.lean) |
| Lemma 4.1 | `lemma_4_1` | [`Results.lean`](RamosCounterexamples/Results.lean) |
| Uniform measures on ellipsoids (end of Section 4): bisecting hyperplanes, the criterion `uᵀΣᵢv = 0`, the counterexamples | `TopComb.MassPartition.uniformEllipsoid_halfspace_eq_half_iff`, `TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff`, `lemma_3_2_ellipsoids`, `theorem_1_1_ellipsoids` | [`Ellipsoid.lean`](../../lib/TopComb/MassPartition/Ellipsoid.lean), [`Variants.lean`](RamosCounterexamples/Variants.lean) |
| Uniform measures on ellipsoids (end of Section 4): center `cᵢ` and covariance matrix `Σᵢ/(d+2)` | `ellipsoid_center_covariance`, `TopComb.MassPartition.integral_id_uniformEllipsoid`, `TopComb.MassPartition.covarianceBilin_uniformEllipsoid` | [`Variants.lean`](RamosCounterexamples/Variants.lean), [`Ellipsoid.lean`](../../lib/TopComb/MassPartition/Ellipsoid.lean) |
| Corollary 5.1 | `corollary_5_1`, `corollary_5_1_odd`, `corollary_5_1_even` | [`SharpCounts.lean`](RamosCounterexamples/SharpCounts.lean) |
| Corollary 5.1, lower bounds | `corollary_5_1_odd_lower`, `corollary_5_1_even_lower` | [`SharpCounts.lean`](RamosCounterexamples/SharpCounts.lean) |
| Corollary 5.1, upper bounds, positive definite | `corollary_5_1_even_upper`, `corollary_5_1_even_posDef`, `corollary_5_1_odd_upper`, `corollary_5_1_odd_posDef` | [`Corollaries.lean`](RamosCounterexamples/Corollaries.lean) |
| `p₊(4) = 6` (Section 5) | `pPlus_four`, `pPlus_four_le_six` | [`SharpCounts.lean`](RamosCounterexamples/SharpCounts.lean), [`Corollaries.lean`](RamosCounterexamples/Corollaries.lean) |
| Proof of Corollary 5.1, cited bounds (Blagojević–Frick–Haase–Ziegler) | `TopComb.MassPartition.equipartProp_two_pow`, `TopComb.MassPartition.equipartProp_two_pow_add_one` | [`TwoHyperplanes.lean`](../../lib/TopComb/MassPartition/TwoHyperplanes.lean) |
| `p₊(r) ≤ 2r − 1` (Balan–Casazza–Edidin, cited) | `TopComb.PhaseRetrieval.pPlus_le_two_mul_sub_one`, `TopComb.PhaseRetrieval.nonsingular_momentVector` | [`General.lean`](../../lib/TopComb/PhaseRetrieval/General.lean) |
| Proof of Corollary 5.1, genericity | `corollary_5_1_generic`, `TopComb.PhaseRetrieval.isOpen_dense_doesPR_rankOne` | [`Genericity.lean`](RamosCounterexamples/Genericity.lean), [`GenericTopology.lean`](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) |

**Not formalized:** the remark after Lemma 3.2 on six orthogonal projections on `ℝ⁴`, which relies
on cited constructions; and the cited results of Sections 1 and 5 that the paper does not use
(Ramos' conjecture for `k` hyperplanes, Soberón's `Δ(1,4) = 5`, Simon's perpendicular version, the
counts of Wang and Xu).

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| equipartition by two affine hyperplanes | `TopComb.MassPartition.IsEquipartition`, `TopComb.MassPartition.CommonEquipartition` | [`Defs.lean`](../../lib/TopComb/MassPartition/Defs.lean) |
| `Δ(m,2)` and `Δ_G(m,2)` | `TopComb.MassPartition.EquipartProp`, `TopComb.MassPartition.GaussEquipartProp`; `Delta2`, `TopComb.MassPartition.delta2` | [`Defs.lean`](../../lib/TopComb/MassPartition/Defs.lean), [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean), [`TwoHyperplanes.lean`](../../lib/TopComb/MassPartition/TwoHyperplanes.lean) |
| Ramos' conjecture for two hyperplanes | `RamosConjectureTwo` | [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| the ellipsoid `E_i = c_i + Σ_i^{1/2} B^d` and its uniform measure | `TopComb.MassPartition.ellipsoid`, `TopComb.MassPartition.uniformEllipsoid` | [`Ellipsoid.lean`](../../lib/TopComb/MassPartition/Ellipsoid.lean) |
| phase retrieval, condition (1) | `TopComb.PhaseRetrieval.DoesPR`, `TopComb.PhaseRetrieval.Nonsingular` | [`Basic.lean`](../../lib/TopComb/PhaseRetrieval/Basic.lean) |
| `p₊(r)`, `ρ(m)` | `TopComb.PhaseRetrieval.PRPSD`, `TopComb.PhaseRetrieval.pPlus`, `TopComb.PhaseRetrieval.rho` | [`Numbers.lean`](../../lib/TopComb/PhaseRetrieval/Numbers.lean) |
| general-position measuring vectors (full spark) | `TopComb.PhaseRetrieval.FullSpark` | [`Generic.lean`](../../lib/TopComb/PhaseRetrieval/Generic.lean) |
| common normal space `V`, forms `A_i` | `TopComb.MassPartition.normalSpace`, `TopComb.MassPartition.compressedMatrix` | [`Compression.lean`](../../lib/TopComb/MassPartition/Compression.lean) |

**Equipartitions.** `IsEquipartition μ u a v b` states that each of the four open regions
`{s(⟪u, x⟫ − a) > 0, t(⟪v, x⟫ − b) > 0}`, `s, t ∈ {±1}`, has measure `1/4`; `CommonEquipartition`
asks for one pair of hyperplanes for every measure of a family. `EquipartProp m d` states that every
`m` absolutely continuous probability measures on `ℝ^d` have a common equipartition, and
`GaussEquipartProp m d` the same for nondegenerate Gaussians, Mathlib's `multivariateGaussian c Σ`
with `Σ` positive definite. `Delta2 m` is the least `d` with `EquipartProp m d`, an abbreviation of
the library's `TopComb.MassPartition.delta2`; for `m ≥ 1` it exists (`equipartProp_delta2`, from the
bound of Mani-Levitska, Vrećica and Živaljević), and `EquipartProp m d` holds exactly when
`d ≥ Delta2 m` (`equipartProp_iff_delta2_le`). `RamosConjectureTwo` states `Delta2 m = ⌈3m/2⌉` for
every `m`, including `m = 0`. This reading is confirmed by the author.

**Ellipsoids.** `ellipsoid c Σ` is the image of the closed unit ball under `x ↦ c + Σ^{1/2} x`,
with Mathlib's square root `CFC.sqrt Σ` (the one in Mathlib's definition of
`multivariateGaussian c Σ`), and `uniformEllipsoid c Σ` is Lebesgue measure conditioned on it.
This convention is confirmed by the author. "Smooth" means `ContDiff ℝ ∞`. This convention is
confirmed by the author.

**Phase retrieval numbers.** `PRPSD m r` states that some `m` positive semidefinite matrices on
`ℝ^r` do phase retrieval. `pPlus r` is the least such `m` and `rho m` the largest `r ≥ 1` with
`PRPSD m r`; both are attained (`TopComb.PhaseRetrieval.pPlus_isLeast`,
`TopComb.PhaseRetrieval.rho_isGreatest`).

**Genericity.** A family is parametrized by its measuring vectors
`w : Fin m → Fin r → ℝ`, with rank-one forms `wᵢwᵢᵀ` and measurements `⟪wᵢ, x⟫²`.
`FullSpark w` means that every `r` selected rows have nonzero determinant. The topology is the
Euclidean topology on all vector families. Open density is the meaning of genericity in
Theorem 2.2 of R. Balan, P. G. Casazza and D. Edidin,
[*On signal reconstruction without phase*](https://doi.org/10.1016/j.acha.2005.07.001),
Appl. Comput. Harmon. Anal. 20 (2006), 345–356, cited in the proof of Corollary 5.1.
Its Corollaries 2.6 and 2.7(1) identify the phase-retrieving families at `m = 2r − 1` with the
full-spark families. The statements include `r = 0`, where the vector space has one point. This
reading is confirmed by the author.

## Differences from the paper

**Theorem 1.1.** The paper defines `Δ(m,2)` as the least dimension in which every `m` absolutely
continuous probability measures have a common equipartition. The formalization does not use this
minimum: a bound `Δ(m,2) ≥ D` is stated as the failure of `EquipartProp m d` in every dimension
`d < D` (`theorem_1_1_delta`, `corollary_1_2_lower`, `not_equipartProp_of_prpsd`, `equation_4`),
and a hypothesis `Δ(m,2) ≤ D` as `EquipartProp m d` for some `d ≤ D` (`equation_5`). The Gaussian
threshold `Δ_G(m,2) = m + ρ(m)` of Theorem 3.3 is stated as
`IsLeast {d | GaussEquipartProp m d} (m + rho m)`. An equipartition means that each of the four
open regions has measure exactly `1/4`. This convention is confirmed by the author.

**`Δ(m,2)` as a number.** In addition, with the upper bound of Mani-Levitska, Vrećica and Živaljević
proved, the least dimension exists for `m ≥ 1`, and `Delta2 m` is the paper's `Δ(m,2)`. Corollary
1.2 is stated as the equality `Delta2 (2^s − 2) = 3·2^{s−1} − 2` (`corollary_1_2`), `Δ(6,2) = 10` as
`delta2_six`, and Ramos' conjecture through `Delta2`. The values cited in Section 1 are stated
through it as well: `Δ(2,2) = 3` (`delta2_two`), the lower bound `3m ≤ 2 Δ(m,2)`
(`TopComb.MassPartition.three_mul_le_delta2`) and the cases of equality
(`TopComb.MassPartition.delta2_two_pow_sub_one`, `TopComb.MassPartition.delta2_two_pow`,
`TopComb.MassPartition.delta2_two_pow_add_one`). The statements in terms of `EquipartProp` above
are as described there. For `m = 0`, where the paper's minimum is not discussed, `Delta2 0 = 0`.
This encoding is confirmed by the author.

**Proposition 3.1.** The paper assumes `dim V ≥ 1`, with `V = span{c_i − c_1}^⊥`, and uses the
operators `A_i = π_V Σ_i|_V` on `V`. `proposition_3_1` has no hypothesis on `dim V`: for `V = 0`
both sides are false, since no hyperplane contains all centers and forms on the zero space do
phase retrieval. It takes any center `c_{i₀}` as base point, and represents `A_i` by the matrix
`compressedMatrix V Σ_i = Bᵀ Σ_i B`, where the columns of `B` form a basis of `V` that need not be
orthonormal; this matrix has the same bilinear form on `V`, and phase retrieval does not depend on
the basis. This version is confirmed by the author.

**Lemma 3.2.** The statement assumes `m ≥ 1`, as the paper implicitly does: for `m = 0` the empty
family does phase retrieval on `ℝ⁰`, while an empty family of measures has a common equipartition.
This convention is confirmed by the author.

**Center and covariance of an ellipsoid.** The center of the uniform measure on `E_i` is read as its
mean `∫ x`, and its covariance matrix as Mathlib's covariance form `covarianceBilin`, whose value at
`(x, y)` is the covariance of `⟪x, ·⟫` and `⟪y, ·⟫`; Mathlib states the covariance `Σ` of
`multivariateGaussian c Σ` in the same way. `ellipsoid_center_covariance` states that the form is
`(x, y) ↦ xᵀ Σ y/(d+2)`. This reading is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Gaussian equipartitions are monotone in the dimension | `TopComb.MassPartition.GaussEquipartProp.mono_dimension` | [`Projection.lean`](../../lib/TopComb/MassPartition/Projection.lean) |
| Nondegenerate Gaussians have positive densities | `TopComb.MassPartition.multivariateGaussian_has_positive_density` | [`Density.lean`](../../lib/TopComb/MassPartition/Density.lean) |
| `EquipartProp` is monotone in the dimension; `Delta2 m` is a threshold | `TopComb.MassPartition.EquipartProp.mono_dimension`, `equipartProp_iff_delta2_le` | [`Projection.lean`](../../lib/TopComb/MassPartition/Projection.lean), [`ExactValues.lean`](RamosCounterexamples/ExactValues.lean) |
| `Δ(2^t + r, k) ≤ 2^{t+k−1} + r` for `k` hyperplanes, `r < 2^t` (Mani-Levitska–Vrećica–Živaljević) | `TopComb.MassPartition.exists_orthant_equipartition_mlvz` | [`TestMap.lean`](../../lib/TopComb/MassPartition/TestMap.lean) |
| The uniform measure on the ball and the standard Gaussian have the same equipartitions | `TopComb.MassPartition.isEquipartition_uniformBall_iff` | [`Ellipsoid.lean`](../../lib/TopComb/MassPartition/Ellipsoid.lean) |
| The odd case of Corollary 5.1 for `k = 0`: `p₊(2) = 3` | `corollary_5_1_odd`, `corollary_5_1_odd_lower`, `corollary_5_1_odd_upper` | [`SharpCounts.lean`](RamosCounterexamples/SharpCounts.lean), [`Corollaries.lean`](RamosCounterexamples/Corollaries.lean) |
| `p₊(2n) ≤ 4n − 2` for all `n ≥ 2` | `pPlus_even_le`, `pPlus_four_le_six` | [`Corollaries.lean`](RamosCounterexamples/Corollaries.lean) |
| Generic phase retrieval for `m ≥ 2r − 1` | `TopComb.PhaseRetrieval.exists_open_dense_doesPR_rankOne`, `TopComb.PhaseRetrieval.dense_doesPR_rankOne` | [`GenericTopology.lean`](../../lib/TopComb/PhaseRetrieval/GenericTopology.lean) |
| Phase retrieval at `2r − 1` iff full spark | `TopComb.PhaseRetrieval.doesPR_rankOne_iff_fullSpark` | [`GenericConverse.lean`](../../lib/TopComb/PhaseRetrieval/GenericConverse.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/PhaseRetrieval/`: phase retrieval, the nonsingularity and spanning criteria, the
  numbers `pPlus` and `rho`, general-position rank-one families and their genericity;
* `TopComb/Por/GenericLinear.lean`: open density of the nonzero locus of a determinant whose
  entries depend affinely on parameters;
* `TopComb/MassPartition/`: equipartitions, the Gaussian criterion, the common normal space and
  compressed forms, monotonicity in the dimension, densities, the test map for measures and the
  bound of Mani-Levitska, Vrećica and Živaljević, uniform measures on ellipsoids;
* `TopComb/MassPartition/TwoHyperplanes.lean`, `TopComb/Index/Dihedral/`,
  `TopComb/MassPartition/MomentCurve/` and `TopComb/Obstruction/DegreeCalculus.lean`: the bounds
  `Δ(2^s,2) ≤ 3·2^{s−1}` and `Δ(2^s+1,2) ≤ 3·2^{s−1}+2` of Blagojević, Frick, Haase and Ziegler
  from the zeros of shielded `D₄`-maps (a degree argument on a cell of the join), the reference
  maps from measures along the moment curve, the lower bound of Avis and Ramos, and the number
  `delta2`;
* `TopComb/Index/Products/` and `TopComb/Combinatorics/MLVZ.lean`: the Fadell–Husseini criterion
  for products of spheres with the reduced regular representation of `(ℤ/2)^k`, and the parity
  lemma behind the bound of Mani-Levitska, Vrećica and Živaljević;
* `TopComb/Gaussian/`: Sheppard's Gaussian quadrant formula `measureReal_stdGaussian_quadrant` and
  the marginal `stdGaussian_map_inner`;
* Mathlib's multivariate Gaussian measures and polar coordinates (`Measure.toSphere`), and
  TauCeti's Gaussian densities and distribution functions.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each) and the library audit
[`Audit/PhaseRetrieval.lean`](../../lib/Audit/PhaseRetrieval.lean), and replays the modules of this
package, and the library modules of `TopComb/Index/Dihedral/`, `TopComb/MassPartition/MomentCurve/`,
`TopComb/Obstruction/DegreeCalculus.lean`, `TopComb/MassPartition/TwoHyperplanes.lean` and
`TopComb/PhaseRetrieval/Generic.lean`, `GenericConverse.lean` and `GenericTopology.lean`, through
Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of parallel kernel processes. The
library has its own check, `../../lib/scripts/verify.sh`.

## Layout

```
RamosCounterexamples.lean                     root module
RamosCounterexamples/Results.lean             Theorems 1.1 and 3.3, Corollary 1.2 (lower bound),
                                              Propositions 2.1 and 3.1, Lemmas 3.2 and 4.1, (4), (5)
RamosCounterexamples/CommonNormals.lean       Proposition 3.1
RamosCounterexamples/Block.lean, Transfer.lean
                                              Lemma 3.2: the block construction
RamosCounterexamples/UpperThreshold.lean, Threshold.lean
                                              Theorem 3.3, (4) and (5)
RamosCounterexamples/PolynomialCore.lean, Polynomial.lean
                                              Lemma 4.1: modified polynomial multiplication
RamosCounterexamples/Corollaries.lean         Corollary 5.1, upper bounds
RamosCounterexamples/SharpCounts.lean         Corollary 5.1, lower bounds and equalities; p₊(4) = 6
RamosCounterexamples/ExactValues.lean         Δ(m,2) as a number, Corollary 1.2, Δ(2,2) = 3,
                                              Ramos' conjecture
RamosCounterexamples/Variants.lean            smooth densities, the ellipsoid variant with the
                                              center and covariance of the ellipsoid measures
RamosCounterexamples/Genericity.lean          generic rank-one phase retrieval
Audit.lean                                    statements and axiom checks
scripts/verify.sh                             verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
