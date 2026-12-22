# Topology of the Grünbaum–Hadwiger–Ramos hyperplane mass partition problem

> P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Topology of the Grünbaum–Hadwiger–Ramos
> hyperplane mass partition problem*, Trans. Amer. Math. Soc. 370 (2018),
> [arXiv:1502.02975](https://arxiv.org/abs/1502.02975).

This package formalizes results of Sections 2–7, including all numbered results of Section 6
and the claim on the cohomological dimension of the free configuration space. The results not
formalized are listed under "Not formalized". Lemma 5.6 is stated with the computed value of
the degree (see "Differences from the paper").

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`GHRTopology`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Proposition 2.1(1): a zero of `φ_M` on `Y_{d,k}` or of `ψ_M` on `Z_{d,k}` is an equipartition | `proposition_2_1_1` | [`Scheme.lean`](GHRTopology/Scheme.lean) |
| Proposition 2.1(2): no `W_k`-map into `S(U_k^{⊕j})` gives `Δ(j, k) ≤ d` | `proposition_2_1_2` | [`Scheme.lean`](GHRTopology/Scheme.lean) |
| §2, the test map is a `W_k`-map | `testMap_isWkMap` | [`Scheme.lean`](GHRTopology/Scheme.lean) |
| remark after Proposition 2.1 (`Y_{d,k}` and `Z_{d,k}`) | `exists_zero_testMap_iff_free`, `forall_exists_zero_of_free` | [`Scheme.lean`](GHRTopology/Scheme.lean) |
| Theorem 3.1 (Ramos) | `theorem_3_1` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| Theorem 3.2 (Mani-Levitska, Vrećica, Živaljević) | `theorem_3_2` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| §1.1, equipartitions by `k` hyperplanes only for `k ≤ d` | `equipartition_le` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| remark of §1.2, `k ≤ Δ(j, k)` | `le_delta` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| reduction (3.1), `Δ(j, k) ≤ Δ(2j, k − 1)` | `reduction_3_1` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| Proposition 3.3 | `proposition_3_3` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| Theorem 3.4 | `theorem_3_4` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| Theorem 4.1 (Hadwiger) | `theorem_4_1` | [`TwoTwo.lean`](GHRTopology/TwoTwo.lean) |
| Theorem 4.4, `Δ(2, 2) = 3` | `theorem_4_4` | [`TwoTwo.lean`](GHRTopology/TwoTwo.lean) |
| Corollary 4.5, `Δ(1, 3) = 3` | `corollary_4_5` | [`TwoTwo.lean`](GHRTopology/TwoTwo.lean) |
| Theorem 5.1, `Δ(2^t + 1, 2) = 3·2^{t−1} + 2` | `theorem_5_1` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| remark after Theorem 5.1, `Δ(2^t, 2) ≤ 3·2^{t−1} + 1` | `remark_5_1`, `remark_5_1_exact` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| Lemma 5.2 | `lemma_5_2` | [`EquatorDegree.lean`](GHRTopology/EquatorDegree.lean) |
| Theorem 5.3 (Kushkuley and Balanov), for `Y_{d−1,k}` and `W_k` | `theorem_5_3` | [`KushkuleyBalanov.lean`](GHRTopology/KushkuleyBalanov.lean) |
| Theorem 5.3, for `(S^m)^k`, `m ≥ 2`, and linear actions | `TopComb.EquivHopf.card_dvd_degree_sub` | [`Index/EquivHopf/Spheres.lean`](../../lib/TopComb/Index/EquivHopf/Spheres.lean) |
| Corollary 5.4 | `corollary_5_4` | [`KushkuleyBalanov.lean`](GHRTopology/KushkuleyBalanov.lean) |
| proof of Corollary 5.4, `|W_k| = 2^k k!` | `TopComb.MassPartition.card_wk` | [`MassPartition/WkDegree.lean`](../../lib/TopComb/MassPartition/WkDegree.lean) |
| proof of Corollary 5.4, the points of `Y_{d−1,k}` with nontrivial stabilizers have `x_r = ±x_s` | `TopComb.MassPartition.not_mem_freeConfig_of_wkAct_eq` | [`MassPartition/WkDegree.lean`](../../lib/TopComb/MassPartition/WkDegree.lean) |
| proof of Corollary 5.4, the `V_α`-coordinates of test maps on `x_r = ±x_s` | `walsh_testMap_of_not_mem_freeConfig`, `restrictedTest_ne_neg` | [`KushkuleyBalanov.lean`](GHRTopology/KushkuleyBalanov.lean) |
| Lemma 5.5 | `lemma_5_5` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| Lemma 5.6 | `lemma_5_6` | [`StandardDegree.lean`](GHRTopology/StandardDegree.lean) |
| Lemma 5.6 for `j = 2^t + 1`, `t ≥ 2` (`deg φ̃ ≡ 4 mod 8`) | `lemma_5_6_two_pow_add_one` | [`StandardDegree.lean`](GHRTopology/StandardDegree.lean) |
| Lemma 6.4 (Bredon, Exercise III.9) | `lemma_6_4` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| Lemma 6.4, for pairs `(X, A)` | `TopComb.Smith.quotient_subsingleton_cohomology_int_gt` | [`Smith/TopVanishing.lean`](../../lib/TopComb/Smith/TopVanishing.lean) |
| Theorem 6.3 | `theorem_6_3_general` | [`SectionSix.lean`](GHRTopology/SectionSix.lean) |
| Theorem 6.3, for `dim X ≤ dim W` | `theorem_6_3` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| proof of Theorem 6.3, the obstruction in `H^{dim W}(X/G; ℤ)` | `TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton` | [`TopObstruction/Cohomological.lean`](../../lib/TopComb/TopObstruction/Cohomological.lean) |
| Theorem 6.3, extension over successive skeleta | `TopComb.TopObstruction.higher_step`, `TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton_ge` | [`TopObstruction/HigherStep.lean`](../../lib/TopComb/TopObstruction/HigherStep.lean), [`TopObstruction/Higher.lean`](../../lib/TopComb/TopObstruction/Higher.lean) |
| Theorem 6.1 | `theorem_6_1` | [`SectionSix.lean`](GHRTopology/SectionSix.lean) |
| Claim, cohomological dimension of `Z_{d,k}` | `claim_cohdim` | [`SectionSix.lean`](GHRTopology/SectionSix.lean) |
| Theorem 6.1, for `dk ≤ (2^k − 1) j` | `theorem_6_1_of_le` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| proof of Theorem 6.1, a `W_k`-equivariant triangulation of `Y_{d,k} = (S^d)^k` in which `Y_{d,k}^{>1}` is a subcomplex | `TopComb.MassPartition.triHomeo`, `TopComb.MassPartition.triHomeo_pAct`, `TopComb.MassPartition.mem_freeConfig_triHomeo_iff` | [`MassPartition/CubeTriangulation.lean`](../../lib/TopComb/MassPartition/CubeTriangulation.lean) |
| proof of Theorem 6.1, a `W_k`-map from `Z_{d,k}` to a free `W_k`-complex of dimension `dk − 1` | `TopComb.MassPartition.freeMap_wkAct`, `TopComb.MassPartition.exists_spine`, `TopComb.MassPartition.eq_one_of_smul_eq` | [`MassPartition/FreeComplex.lean`](../../lib/TopComb/MassPartition/FreeComplex.lean), [`MassPartition/Spine.lean`](../../lib/TopComb/MassPartition/Spine.lean) |
| proof of Theorem 6.1, the case `dk ≤ (2^k − 1) j` for `d ≥ 1`, `k ≥ 2` | `TopComb.MassPartition.exists_wkMap_of_le` | [`MassPartition/FreeMaps.lean`](../../lib/TopComb/MassPartition/FreeMaps.lean) |
| Theorem 6.1, for `dk ≤ (2^k − 1) j + 1` | `theorem_6_1_of_le_succ` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| Theorem 6.1, for `k = 3` | `theorem_6_1_three` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| Corollary 6.2 | `corollary_6_2` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| proof of Theorem 6.1, `H_{dk−1}(Z_{d,k}; F) = 0` for `d ≥ 2`, `k ≥ 3` (Poincaré duality, `H¹_c(Z_{d,k}) = 0`) | `TopComb.MassPartition.subsingleton_homology_freeOpens`, `TopComb.CodimOne.subsingleton_singularHomology_of_isOpen` | [`MassPartition/FreeHomology.lean`](../../lib/TopComb/MassPartition/FreeHomology.lean), [`Cohomology/OpenCodimOne.lean`](../../lib/TopComb/Cohomology/OpenCodimOne.lean) |
| proof of Theorem 6.1, the spine is a retract of `Z_{d,k}` and has no top homology | `TopComb.MassPartition.spineRetr_spineIncl`, `TopComb.MassPartition.subsingleton_spine_homology` | [`MassPartition/SpineHomology.lean`](../../lib/TopComb/MassPartition/SpineHomology.lean) |
| proof of Theorem 6.1 (ii), `W_k` acts on `U_k^{⊕j}` with determinant `1` for `k ≥ 3` | `TopComb.MassPartition.det_wkTest` | [`MassPartition/WkDeterminant.lean`](../../lib/TopComb/MassPartition/WkDeterminant.lean) |
| proof of Theorem 6.1, the case `dk ≤ (2^k − 1) j + 1` for `d ≥ 2`, `k ≥ 3` | `TopComb.MassPartition.exists_wkMap_of_le_succ` | [`MassPartition/SpineHomology.lean`](../../lib/TopComb/MassPartition/SpineHomology.lean) |
| Lemma 5.7 (Kummer) | `lemma_5_7` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| proof of Theorem 5.1, `2·C(2^t + 1, 2^{t−1})` is not divisible by `8` | `not_eight_dvd_two_mul_choose` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| Proposition 7.1 (Ramos), zeros of `Φ` are equipartitions | `proposition_7_1` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| Proposition 7.1, the bound `Δ(j, k) ≤ d` | `proposition_7_1_massDelta` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| Proposition 7.3 (Ramos), antipodality of `Φ` | `proposition_7_3` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| Example 7.7, Lemma 7.6 fails for `(1, 3)` | `example_7_7` | [`RamosExample.lean`](GHRTopology/RamosExample.lean) |
| Example 7.7, the map and its zeros | `exampleMap_isNDPL`, `exampleMap_isSymmetricBoundaryZeros`, `exampleMap_isAntipodalLast`, `exampleMap_zeros`, `exampleMap_topLid_zeros` | [`RamosExample.lean`](GHRTopology/RamosExample.lean) |

**Not formalized:** Theorem 4.4 and Theorem 5.1 are proved from the library's `D₄` theorem, a
different argument (see "Differences"), so the printed intermediate steps are not formalized: the
equivariant Hopf theorem (Lemma 4.2, cited from tom Dieck), the circle of common bisectors (Lemma
4.3) and the printed `ℤ/4`-degree proof of Theorem 4.4. The theorem of Kushkuley and Balanov
(Theorem 5.3, cited) is formalized for products of spheres and linear actions, which is the case
that Corollary 5.4 uses (see "Differences"); for general compact manifolds and actions it is not
formalized. Matschke's reduction (3.2) (cited) is not
formalized; the only result that uses it, the remark after Theorem 5.1, follows from the exact value
`Δ(2^t, 2) = 3·2^{t−1}` of the library. Lemma 7.6 does not hold in general (Example 7.7).
It is stated as a definition. Section 8 discusses other papers and has no numbered results.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| mass, orthants, equipartition by `k` hyperplanes | `TopComb.MassPartition.IsMass`, `TopComb.MassPartition.affineOrthant`, `TopComb.MassPartition.IsEquipartitionK` | [`MassPartition/Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `Δ(j, k)`, `⌈(2^k − 1) j / k⌉` | `TopComb.MassPartition.massDelta`, `TopComb.MassPartition.MassEquipartPropK`, `TopComb.MassPartition.ramosBound` | [`MassPartition/Masses.lean`](../../lib/TopComb/MassPartition/Masses.lean) |
| `W_k = (ℤ/2)^k ⋊ 𝔖_k`, its action on `Y_{d,k}` and on `(ℝ^{(ℤ/2)^k})^j` | `TopComb.MassPartition.Wk`, `TopComb.MassPartition.wkAct`, `TopComb.MassPartition.tgtAct`, `TopComb.MassPartition.WkTarget` | [`MassPartition/Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| `Y_{d,k}`, `Z_{d,k}` | `Fin k → TopComb.Examples.Sphere d`, `TopComb.MassPartition.freeConfig` | [`MassPartition/Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| `W_k`-map into `U_k^{⊕j}`, test map `φ_M` | `TopComb.MassPartition.IsWkMapOn`, `TopComb.MassPartition.testMap` | [`MassPartition/Scheme.lean`](../../lib/TopComb/MassPartition/Scheme.lean) |
| no `W_k`-map `Y_{d,k} → S(U_k^{⊕j})` | `AllWkMapsVanish` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| `U_k^{⊕j}`, `U_k^{⊕(j−1)} ⊕ ⨁_{α ∈ B} V_α` | `sumZero`, `lastBlockB` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| `Y_{d−1,k} ⊆ Y_{d,k}`, the map `Φ` of Proposition 3.3 | `equator`, `toEquator`, `lastRow` | [`Bounds.lean`](GHRTopology/Bounds.lean) |
| Integral simplicial cohomology of `K` | `cohomInt` | [`EquivariantMaps.lean`](GHRTopology/EquivariantMaps.lean) |
| number of carries | `carries` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| unoriented hyperplanes, the equipartitions counted in Lemma 5.5 | `hyperplane`, `unorientedPairsThroughOrigin` | [`TwoPowPlusOne.lean`](GHRTopology/TwoPowPlusOne.lean) |
| test space `U_k^{⊕j}`, test sphere `S(U_k^{⊕j})` | `TopComb.SphereDegree.testSpace`, `TopComb.SphereDegree.testSphere` | [`Index/SphereDegree.lean`](../../lib/TopComb/Index/SphereDegree.lean) |
| products of equators `Y_{d−1,k} ⊂ Y_{d,k}` | `TopComb.SphereDegree.equatorPow` | [`Index/SphereDegree.lean`](../../lib/TopComb/Index/SphereDegree.lean) |
| `Y_{d−1,k}` as a manifold | `TopComb.SphereDegree.instChartedSpaceSpherePow` | [`Index/SphereDegree.lean`](../../lib/TopComb/Index/SphereDegree.lean) |
| standard configuration of `j` masses along the moment curve in `ℝ^d` | `TopComb.MassPartition.stdMass` | [`MassPartition/MomentCurve/Standard.lean`](../../lib/TopComb/MassPartition/MomentCurve/Standard.lean) |
| normalized restriction `φ̃ : Y_{d−1,2} → S(U_2^{⊕j})` of its test map, `2d = 3j + 1` | `TopComb.MassPartition.restrictedTestMap` | [`MassPartition/MomentCurve/StandardDegree.lean`](../../lib/TopComb/MassPartition/MomentCurve/StandardDegree.lean) |
| test map `φ_M` on linear hyperplanes, its normalization `φ̃ : Y_{d−1,k} → S(U_k^{⊕j})` (Corollary 5.4) | `linTest`, `restrictedTest`, `toTest` | [`KushkuleyBalanov.lean`](GHRTopology/KushkuleyBalanov.lean) |
| `W_k` acting on `(ℝ^d)^k` and on `U_k^{⊕j}` | `TopComb.MassPartition.wkAmb`, `TopComb.MassPartition.wkTest`, `TopComb.MassPartition.wkSphAct` | [`MassPartition/WkDegree.lean`](../../lib/TopComb/MassPartition/WkDegree.lean) |
| the actions of Theorem 5.3 on `(S^m)^k` and `S(V)` | `TopComb.EquivHopf.SphAct` | [`Index/EquivHopf/Perturb.lean`](../../lib/TopComb/Index/EquivHopf/Perturb.lean) |
| `(B^p)^q_≤` | `ballLe`, `Pt` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| `C_{m,n}`, the lid `C_{q,q+1}` and its halves | `cSet`, `lid`, `topLid`, `botLid` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| `β_{mn}` | `beta` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| pseudomanifold `T` of Definition 7.4 | `Triangulation`, `face`, `openFace` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| Definition 7.4, NDPL maps | `IsPL`, `IsNondegenerate`, `IsNDPL` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| Definition 7.5, symmetric for boundary zeros | `IsSymmetricBoundaryZeros`, `RPrimeZero` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| `B^{n_1} × ⋯ × B^{n_k}`, the inclusion `B^m ⊆ B^{d−1} → S^{d−1}`, the normals `x_i` | `BallPt`, `ballProd`, `hemi`, `ramosNormal` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| bisecting hyperplanes, unique bisectors in every direction, `H(x_i)` | `TopComb.MassPartition.IsBisector`, `TopComb.MassPartition.HasUniqueBisectors`, `TopComb.MassPartition.bisector` | [`MassPartition/Bisector.lean`](../../lib/TopComb/MassPartition/Bisector.lean) |
| closed orthants `⋂ H^{α_i}(x_i)`, the maps `ψ`, `U`, `U^{⊕j} ∘ ψ` and the test map `Φ` of Ramos | `closedOrthant`, `ramosPsi`, `walshU`, `ramosPsiU`, `ramosTestMap` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| Definition 7.2, antipodal maps and antipodality matrices | `IsAntipodalIn`, `IsAntipodal`, `IsAntipodalityMatrix` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| the antipodality matrices of Proposition 7.3 | `ramosMatrix`, `ramosMatrixU` | [`RamosTestMap.lean`](GHRTopology/RamosTestMap.lean) |
| antipodality of the last component on `(B^p)^q_≤` (Definition 7.2 as used in Lemma 7.6) | `IsAntipodalLast` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| Lemma 7.6 (Ramos), as a proposition | `Lemma_7_6` | [`RamosLemma.lean`](GHRTopology/RamosLemma.lean) |
| the map and triangulation of Example 7.7 | `exampleMap`, `exampleTriangulation` | [`RamosExample.lean`](GHRTopology/RamosExample.lean) |

**Masses and `Δ(j, k)`.** A mass is a finite measure on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) for
which every affine hyperplane `{y | ⟪u, y⟫ = a}`, `u ≠ 0`, is null. Affine hyperplanes
`⟪uᵢ, y⟫ = aᵢ` (`i < k`, all `uᵢ ≠ 0`) equipartition a mass if the `2^k` open orthants
`affineOrthant u a β`, where `(-1)^{βᵢ} (⟪uᵢ, y⟫ − aᵢ) > 0` for all `i`, have the same measure.
`MassEquipartPropK j k d` says that any `j` masses on `ℝ^d` have a common equipartition by `k`
hyperplanes, and `massDelta j k` is the least such `d`. `ramosBound j k` is `⌈j(2^k − 1)/k⌉`, a
ceiling of a rational number.

**Configuration space and test map.** Oriented affine hyperplanes of `ℝ^d`, including the two at
infinity, are the points `(u, a)` of the unit sphere `S^d` of `ℝ^{d+1}`
(`TopComb.Examples.Sphere d`), and `Y_{d,k}` is `Fin k → TopComb.Examples.Sphere d`. `W_k` is the
semidirect product `Multiplicative (Fin k → ZMod 2) ⋊ Equiv.Perm (Fin k)`; on `Y_{d,k}` the sign
`εᵢ` replaces `xᵢ` by `−xᵢ` and `σ` permutes the hyperplanes (`wkAct_flip`, `wkAct_perm`). The
target `(ℝ^{(ℤ/2)^k})^j` is `WkTarget j k = Fin j → (Fin k → ZMod 2) → ℝ`, on which `W_k` acts by
translating and permuting the orthant labels (`tgtAct_flip`, `tgtAct_perm`). `IsWkMapOn S F` says
that `F` is continuous on `S ⊆ Y_{d,k}`, that its values there lie in `U_k^{⊕j}` (every block has
coordinate sum `0`), and that `F` is `W_k`-equivariant on `S`, for all elements of the semidirect
product; `TopComb.MassPartition.IsWkMapOn.of_generators` reduces this to the sign changes and
permutations. The test map `testMap μ` sends `x` to the numbers `μ_l(O_β) − μ_l(ℝ^d)/2^k`, where
`O_β` is the open orthant of the hyperplanes `x` (for a hyperplane at infinity, one side is `ℝ^d`
and the other is empty). In Proposition 3.3, `sumZero j k` is `U_k^{⊕j}`, `lastBlockB j k` is the
subspace whose last block has vanishing Walsh coordinates `∑_β (−1)^{βᵢ} y_β` for the singletons
`{i}` (the summands `V_α`, `α ∈ A`, removed), `equator d k` is the set of `x ∈ Y_{d+1,k}` with
vanishing last coordinates (the oriented linear hyperplanes, a copy of `Y_{d,k}` by `toEquator`),
and `lastRow` is the map `Φ`. The degrees of Section 5 use a second encoding of `U_k^{⊕j}`,
`TopComb.SphereDegree.testSpace j k`, a subspace of the Euclidean space `ℝ^{[j] × (ℤ/2)^k}`; the two
encodings are not bridged.

**Standard configuration.** `stdMass d j l` (`l = 0, …, j − 1`) is the image under the moment curve
`γ(t) = (t, t², …, t^d)` of the Lebesgue measure on the parameter interval `[2l + 2, 2l + 3]` (a
mass, `TopComb.MassPartition.isMass_stdMass`). `hyperplane u a` is the set `{y | ⟪u, y⟫ = a}`.
`unorientedPairsThroughOrigin d j` is the set of pairs `(H₁, H₂)` of such sets, with `0 ∈ H₂`, for
which some normals `u₀, u₁ ≠ 0` and offsets `a₀, a₁` with `Hᵢ = hyperplane uᵢ aᵢ` equipartition the
masses `stdMass d j`; a pair of sets forgets the orientations. `lemma_5_5` gives its `Nat.card`.

**Number of carries.** "The number of carries when `m` and `n − m` are added in base `p`" (Lemma
5.7) is `carries p m (n − m)`, the number of `i ≥ 1` with `p^i ≤ (m mod p^i) + ((n − m) mod p^i)`
(a carry into the digit of `p^i`); `lemma_5_7` states that `p^e ∣ C(n, m)` exactly when `e` is at
most this number, which is the printed maximality.

**Degrees.** The degree of a map between closed oriented manifolds of the same dimension is
TauCeti's homological degree `TauCeti.HomologicalOrientation.degree`: for orientations `o` of the
source and `o'` of the target, the integer by which the map multiplies fundamental classes. The
paper's degrees are defined up to sign; the Lean statements hold for every pair of orientations.
`Y_{d−1,k} = (S^{d−1})^k` is a manifold modelled on `(ℝ^{d−1})^k` with the product charts, and
`S(U_k^{⊕j})` is the unit sphere of `U_k^{⊕j} ⊆ ℝ^{[j] × (ℤ/2)^k}` with the standard inner
product, modelled on `ℝ^{(2^k−1)j−1}`. Both are simply connected for `d ≥ 3` and
`(2^k − 1)j ≥ 3`, hence orientable (`TopComb.SphereDegree.nonempty_orientation_spherePow`,
`TopComb.SphereDegree.nonempty_orientation_testSphere`).

**The test map of Ramos.** A point of `B^{n_1} × ⋯ × B^{n_k}` (`ballProd n`) is a tuple `x` of
vectors `x i` of Euclidean `n_i`-space of norm at most `1`. With `n_i ≤ d − 1`, `hemi d (x i)` is
the vector `(x_i, 0, …, 0, √(1 − ‖x_i‖²))` of the unit sphere of `ℝ^d` (`ramosNormal d x i`):
`B^{n_i}` sits in the first coordinates of `B^{d−1}`, which is the upper hemisphere of `S^{d−1}`. A
hyperplane `⟪y, u⟫ = a` bisects `μ` if its closed half-spaces `H^0 = {⟪y, u⟫ ≥ a}` and
`H^1 = {⟪y, u⟫ ≤ a}` have the same measure; for a mass and `u ≠ 0` one exists, and `bisector μ u` is
a chosen one, the unique one under the hypothesis `HasUniqueBisectors μ`; Section 7 assumes this for
the first mass, and so does `proposition_7_3`. `H(x_i)` is the hyperplane with normal
`ramosNormal d x i` and offset `bisector (μ 0) (ramosNormal d x i)`, `μ 0` being the first mass.
`ramosPsi μ n x l α` is the measure `μ_l(H^{α_1}(x_1) ∩ ⋯ ∩ H^{α_k}(x_k))` (`closedOrthant`),
`walshU v i` is `∑_α (−1)^{⟨i, α⟩} v_α`, `ramosPsiU` is `U^{⊕j} ∘ ψ` with components indexed by
`(l, i) ∈ [j] × (ℤ/2)^k`, and `ramosTestMap` is `Φ`, its components with `i ≠ 0`, a map to
`U_k^{⊕j} = ℝ^{[j] × ((ℤ/2)^k ∖ {0})}`. In Definition 7.2, maps are functions on all of
`ℝ^{n_1} × ⋯ × ℝ^{n_k}` with values in `ℝ^ι`; `IsAntipodalIn f p q a` says that `f` is continuous on
`B^{n_1} × ⋯ × B^{n_k}` and that `f_p(x_1, …, −x_q, …, x_k) = (−1)^a f_p(x)` whenever `‖x_q‖ = 1`.
`IsAntipodalityMatrix f A` says that `f` is antipodal in every component `p` with respect to every
ball `q` with antipodality `A p q`, and `IsAntipodal f` that some antipodality exists for each `p`
and `q` (`isAntipodal_iff_exists_isAntipodalityMatrix`).

**NDPL maps.** A point of `(ℝ^p)^q` is a `q`-tuple of vectors of Euclidean `p`-space (`Pt p q`),
indexed from `0`, so that `x (q-1)` is the paper's `x_q`. A map `r : (B^p)^q_≤ → ℝ^{pq}` is a
function on all of `(ℝ^p)^q` with values in `Fin (p * q) → ℝ`; only its values on `(B^p)^q_≤`
enter. Its last component (index `p * q - 1`) is `r''`, the others form `r'`, and `RPrimeZero r x`
says that `r'(x) = 0`. A `Triangulation E n X` is a finite family of affinely independent
`(n+1)`-tuples of points of some `ℝ^d` (the vertices of `n`-simplices), any two of which intersect
in the convex hull of their common vertices and in which every `(n-1)`-face of a simplex lies in at
most two simplices, together with a map `toFun : ℝ^d → E` that is continuous and injective on the
union of the simplices and maps it onto `X`. The faces of a simplex are given by sets `S` of its
vertices: `face v S` consists of the points with nonnegative barycentric coordinates vanishing
outside `S` (`face_eq_convexHull`: the convex hull of the vertices in `S`), and its relative
interior `openFace v S` of those with positive coordinates on `S`. `IsPL T r` says that
`r ∘ toFun` agrees with an affine map on each simplex. `IsNondegenerate T r` says, for every
simplex `i`, every face `S` with `m + 1` vertices and every set `C` of `m` components, that the
components in `C` of `r ∘ toFun` have at most one common zero on the face and that every such
zero lies in its relative interior. For Example 7.7, `toFun` is the linear identification of `ℝ³`
with `(ℝ¹)³`, so the simplices are tetrahedra in `(B¹)³_≤`.

## Differences from the paper

**Section 1.1, Theorems 3.1 and 3.2.** `Δ(j, k)` and all bounds are stated for masses as defined in
§1.1 of the paper (measures for which hyperplanes are null), not only for absolutely continuous
measures. This convention is confirmed by the author. The library's masses are finite measures
rather than probability measures; since equipartitions are not affected by scaling a measure, and
every arrangement equipartitions the zero measure, `MassEquipartPropK` does not depend on this
normalization. Accordingly the test map subtracts `μ_l(ℝ^d)/2^k` where the paper subtracts
`1/2^k`, and `equipartition_le` (the remark of §1.1 that an equipartition by `k` hyperplanes in
`ℝ^d` needs `k ≤ d`) is stated for one arrangement and assumes `μ(ℝ^d) ≠ 0`.

**Section 1.2.** The remark `k ≤ Δ(j, k)` is stated for `j ≥ 1` (`le_delta`), as the paper
implicitly does. This convention is confirmed by the author.

**Proposition 2.1, Proposition 3.3, Theorem 3.4.** "There is no `W_k`-equivariant map
`Y → S(V)`" is stated as "every continuous `W_k`-equivariant map `Y → V` has a zero"; the two are
equivalent by radial projection (`TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere`,
for any invariant subspace `V` and the Euclidean norm of the coordinates). This reading is confirmed
by the author. Proposition 3.3 is stated with shifted indices: from `Y_{d+1,k}` and `j + 1` masses
to `Y_{d,k}` and `U_k^{⊕j} ⊕ ⨁_{α ∈ B} V_α`, where the copy of `Y_{d,k}` in `Y_{d+1,k}` is the
product of the equators (`equator`), as above.

**Reduction (3.1).** `reduction_3_1` states `Δ(j, k) ≤ Δ(2j, k − 1)` for `k ≥ 2`, as the paper
implicitly does. This convention is confirmed by the author.

**Theorems 4.4 and 5.1.** Both are proved from the library's exact values
`TopComb.MassPartition.massDelta_two_pow` and `TopComb.MassPartition.massDelta_two_pow_add_one`,
which rest on the library's `D₄` theorem, and Theorem 4.1 (cited from Hadwiger) is derived from
`Δ(2, 2) ≤ 3`. The printed intermediate steps are listed under "Not formalized". This version is
confirmed by the author.

**Remark after Theorem 5.1.** The paper obtains `Δ(2^t, 2) ≤ 3·2^{t−1} + 1` from Theorem 5.1 and
Matschke's reduction (3.2), which is not formalized; `remark_5_1` is derived from the library's
exact value `Δ(2^t, 2) = 3·2^{t−1}`, which `remark_5_1_exact` states for `t ≥ 1` and which is
stronger. This version is confirmed by the author.

**Lemma 5.2.** The Lean statement writes the paper's `d` as `n + 1`. The paper assumes
`Δ(j, k) > d`, which gives a `W_k`-map `ψ : Y_{d,k} → S(U_k^{⊕j})` (Proposition 2.1(2)), and
concludes that its restriction `ψ̃` to `Y_{d−1,k}` has degree `0`. `lemma_5_2` keeps the hypotheses
`k(d − 1) = (2^k − 1)j − 1` and `d ∤ k(d − 1)` and states the conclusion for the restriction of
every continuous map `ψ : Y_{d,k} → S(U_k^{⊕j})`, equivariant or not, and for every pair of
orientations; the hypothesis `Δ(j, k) > d`, which serves to produce `ψ`, is not needed, since the
inclusion of the equators `Y_{d−1,k} ⊂ Y_{d,k}` is homotopic to a constant map. This version is
confirmed by the author.

**Theorem 5.3.** The theorem of Kushkuley and Balanov is cited for a compact oriented manifold
`M` with an action of a finite group `G` and two equivariant maps `M → S^n` that are
equivariantly homotopic on a closed invariant set `N` containing the points with nontrivial
stabilizers. The formalization proves it for `M = (S^m)^k`, `m ≥ 2`, with `G` acting through linear
isometries of `(ℝ^{m+1})^k` that commute with the factorwise normalization, and `S^n` the unit
sphere of a real inner product space `V`, `dim V = km + 1`, on which `G` acts through linear
isometries (`TopComb.EquivHopf.card_dvd_degree_sub`); `theorem_5_3` is the case `M = Y_{d−1,k}`,
`G = W_k`, `S^n = S(U_k^{⊕j})` of Corollary 5.4. The equivariant homotopy on `N` is taken in the
form in which the proof of Corollary 5.4 produces it: `φ(x) ≠ −ψ(x)` for every `x ∈ N`, so that the
normalized straight-line homotopy is defined. For `W_k`, `N` is the set of points with `x_r = ±x_s`
for some `r ≠ s` (the complement of `Z_{d−1,k}`), which contains the points with nontrivial
stabilizers (`TopComb.MassPartition.not_mem_freeConfig_of_wkAct_eq`). The congruence holds for all
orientations.

**Corollary 5.4.** The Lean statement writes the paper's `d` as `n + 1`. The masses "cannot be
equiparted by `k` linear hyperplanes" is read as: there are no `u₁, …, u_k ≠ 0` such that the
hyperplanes `⟪uᵢ, y⟫ = 0` equipartition every `μ_l`. The degree of `φ̃` is taken for given
orientations of `Y_{d−1,k}` and of `S(U_k^{⊕j})`. The hypothesis `d ∤ k(d − 1)` is kept, as
printed; for `d ≥ 3` the proof does not use it, since the degree of `ψ̃` vanishes without it
(`lemma_5_2'`), and for `d ≤ 2` it leaves only `(j, k, d) = (2, 1, 2)`, where `Δ(2, 1) = 2`. The
map `ψ` of the printed proof, which Lemma 5.2 produces from `Δ(j, k) > d`, is taken to be the
normalized test map of masses without an equipartition by `k` hyperplanes in `ℝ^d`; for test maps
the printed computation of the `V_α`-coordinates on `N` applies
(`walsh_testMap_of_not_mem_freeConfig`): the coordinate of block `l` is `±μ_l(ℝ^d)`, with the same
sign for both maps, so `φ̃(z) ≠ −ψ̃(z)` (`restrictedTest_ne_neg`). Theorem 5.3 is applied for
`d ≥ 3`, where `Y_{d−1,k}` is simply connected.

**Lemma 5.5.** The paper's masses are "concentrated on" the intervals `γ([2, 3]), …,
γ([2j, 2j + 1])`, and its proof uses midpoints; `stdMass d j` takes the uniform distribution in the
curve parameter on these intervals. The paper counts pairs of unoriented, non-parallel hyperplanes;
the formal set does not require non-parallel hyperplanes, since parallel hyperplanes leave an
orthant empty and cannot equipart a mass of positive measure. This reading is confirmed by the
author.

**Lemma 5.6.** The Lean statement writes the paper's `d` as `n + 1`. The masses are those of Lemma
5.5 (`stdMass d j`). The test map is the orthant test map of the library on pairs of points of `S^d`
(oriented affine hyperplanes), and `Y_{d−1,2} ⊂ Y_{d,2}` are the pairs with last coordinate `0`
(`TopComb.SphereDegree.equatorPow`). The lemma is stated for `j ≥ 3` (`d ≥ 5`); the case `j = 1`,
`d = 2`, where `S^{d−1}` is not simply connected, is not covered. This restriction is confirmed by
the author. The statements hold for every pair of orientations of `Y_{d−1,2}` and of `S(U_2^{⊕j})`;
the sign `κ` depends on them. For `d` even the paper prints `deg φ̃ = 2·C(j, (j − 1)/2)`, the number
of zeros of the test map on `W ≅ B^d × S^{d−1}`, with the local degrees at these zeros taken to be
equal; additional details are needed for a full Lean formalization of that step. The formal proof
computes each local degree: at the zeros with linear hyperplane `q₀ > 0` it is `(−1)^{inv S}` up to
a common sign, where `S ⊆ {1, …, j}` of size `(j + 1)/2` labels the zero (in the chart of the
reference map of the library), so these zeros contribute
`κ [j, (j + 1)/2]_{q=−1} = κ C((j − 1)/2, (j − 1)/4)` (`j ≡ 1 mod 4` for `d` even), and the zeros
with `q₀ < 0` contribute the same amount for `d` even and its negative for `d` odd. `lemma_5_6`
therefore states `deg φ̃ = 2κ·C((j − 1)/2, (j − 1)/4)` with `κ = ±1` for `d` even, and `deg φ̃ = 0`
for `d` odd, as printed. For `j = 2^t + 1`, `t ≥ 2`, the printed value `2·C(2^t + 1, 2^{t−1})` and
the computed value `±2·C(2^{t−1}, 2^{t−2})` have the common residue `4 mod 8`
(`lemma_5_6_two_pow_add_one`), which is what the proof of Theorem 5.1 uses. This correction is
confirmed by the author.

**Proposition 7.1.** `proposition_7_1` holds for every first mass, with `H(x_i)` given by the
chosen bisector `bisector (μ 0) (ramosNormal d x i)`, and both propositions hold for all
`n_1, …, n_k ≤ d − 1`, without the condition `∑ n_i = (2^k − 1)j − k`. The printed map `ψ` reads
`μ_1(⋂_i H^{α_i}(x_1)), …, μ_j(⋂_i H^{α_i}(x_k))`, and the printed Proposition 7.1 reads `x ∈ ℝ^d`;
the formalization uses the intended `μ_l(⋂_i H^{α_i}(x_i))` for the `l`-th mass and
`x ∈ B^{n_1} × ⋯ × B^{n_k}`. This reading is confirmed by the author. The last sentence, "if
`Φ(x) = 0`, then `Δ(j, k) ≤ d`", is read as: if the test map of any `j` masses on `ℝ^d` whose
first mass has unique bisectors has a zero in `B^{n_1} × ⋯ × B^{n_k}`, then `Δ(j, k) ≤ d`
(`proposition_7_1_massDelta`, through
`TopComb.MassPartition.massEquipartPropK_of_hasUniqueBisectors`). This reading is confirmed by the
author.

**Definition 7.4.** The paper defines NDPL maps on a pseudomanifold `T` triangulating
`(B^p)^q_≤`. `Triangulation` encodes `T` as a finite family of `pq`-simplices in some `ℝ^d` that
intersect in common faces, with every `(pq-1)`-face in at most two of them, and a map from their
union onto `(B^p)^q_≤` that is continuous and injective on it. The simplices are not required to
lie in `(B^p)^q_≤` itself, since for `p ≥ 2` the set `(B^p)^q_≤` is not a finite union of
simplices. Strong connectedness, often part of the definition of a pseudomanifold, is not
required: the set `(B¹)³_≤` has no strongly connected triangulation, since its four parts with
fixed signs of `y` and `z` meet only in the segment `x = y = 0`.

**Lemma 7.6.** `Lemma_7_6 p q` is the printed implication for every triangulation `T` of
`(B^p)^q_≤`, every map `r` that is NDPL with respect to `T`, symmetric for the zeros in the
boundary and antipodal in its last component with respect to the `q`-th ball with antipodality
`a ∈ ℤ/2`, with the parities taken in `ZMod 2`. Antipodality (`IsAntipodalLast`) is required at
the points of `(B^p)^q_≤` with `‖x_q‖ = 1`, where `(x_1, …, -x_q)` lies in `(B^p)^q_≤` again. The
top lid `C_{q,q+1} ∩ {x_q ≥ 0}` is read as the set of points of the lid whose vector `x_q` has
nonnegative last coordinate; for `p = 1` it is `x_q = 1`. The two zero sets are assumed finite, so
that their numbers of elements are defined; this hypothesis weakens `Lemma_7_6`, and the map of
Example 7.7 satisfies it.

**Section 6, Lemma 6.4 and Theorem 6.3.** A compact `G`-CW complex with a cellular action is
read as a finite simplicial complex `K` with a regular simplicial action of `G` (Bredon's condition
(B); every simplicial action is regular on the second barycentric subdivision), `X/G` as the orbit
complex `K/G`, and `H^i(−; ℤ)` and `cohdim` as simplicial cohomology with integer coefficients
(`cohomInt`). In Theorem 6.3 the free `G`-CW complex `X` is a finite simplicial complex with a
regular action that is free on the vertices (the proof applies Lemma 6.4 to `X`, which needs `X`
compact), the orthogonal representation is a homomorphism `ρ : G →* (W ≃ₗᵢ[ℝ] W)`, and the map
`X → S(W)` is a continuous equivariant map on the realization `|K| ⊂ ℝ^ι`. The statement
`theorem_6_3` treats `dim X ≤ dim W`. It reads hypothesis (i) as
`(∃ i ≥ 2, H^i(X; ℤ) ≠ 0) ∧ ∀ i ≥ dim W, H^i(X; ℤ) = 0` and hypothesis (ii) for
`i = dim W − 1` as positive determinants when `dim X = dim W`. These readings are confirmed
by the author.

**Theorem 6.3, arbitrary dimension.** `theorem_6_3_general` uses the same simplicial model and
hypothesis (i). The paper asks for the trivial action on `π_i S(W)` for each
`dim W − 1 ≤ i < dim X`. When this range is nonempty, the Lean statement requires positive
determinants. The action on the first group in the range is by the sign of the determinant.
Every orientation-preserving orthogonal transformation is homotopic to the identity on the
sphere, so the condition also gives trivial action in all higher degrees.

**Section 6, claim in Theorem 6.1.** `claim_cohdim` expresses `cohdim Z_{d,k} = (d − 1)k + 1`
by saying that `(d − 1)k + 1` is the greatest degree with nonzero integral singular cohomology.
Here `Z_{d,k}` is the open subspace `freeOpens d k` of `(S^d)^k`.

**Section 6, Theorem 6.1 for `dk ≤ (2^k − 1) j`.** The statement is the printed one with the
additional hypothesis `dk ≤ (2^k − 1) j`; the map `Z_{d,k} → S(U_k^{⊕j})` is continuous on the
free configuration space `freeConfig d k ⊆ (S^d)^k` and `W_k`-equivariant for the action
`wkTest` on `U_k^{⊕j}`. The printed proof applies Theorem 6.3 to a `dk`-dimensional
`W_k`-deformation retract of `Z_{d,k}`; for `dk ≤ (2^k − 1) j` the formalization uses a
`(dk − 1)`-dimensional complex instead: an equivariant triangulation `T` of `(S^d)^k` (the order
complex of `k` copies of the face poset of the boundary of the cross-polytope, in which
`Y_{d,k}^{>1}` is a subcomplex `L`), the map of `Z_{d,k} = |T| ∖ |L|` to the order complex of the
faces of `T` outside `L`, and an equivariant collapse of its top faces through free facets. On that
complex the only obstruction lies in `H^{dim U}` of a complex of dimension `dk − 1 < dim U`, which
vanishes, so neither the cohomological dimension of `Z_{d,k}` nor positive determinants are needed.
The hypothesis `(2^k − 1) j + 2 ≥ max {dk, dk + 4 − k}` is not used, and the library result
`TopComb.MassPartition.exists_wkMap_of_le` holds for all `d ≥ 1`, `k ≥ 2`, `j ≥ 1` with
`dk ≤ (2^k − 1) j`. This version is confirmed by the author.

**Section 6, Theorem 6.1 for `dk ≤ (2^k − 1) j + 1` and Corollary 6.2.** `theorem_6_1_of_le_succ`
is the printed statement with the additional hypothesis `dk ≤ (2^k − 1) j + 1`; for `k = 3` the
printed hypothesis implies it, and `theorem_6_1_three` is Theorem 6.1 for `k = 3` as printed.
`corollary_6_2` is the printed statement, with the map continuous on `Z_{4,4}` and equivariant for
`wkTest 1 4`. The printed proof uses `cohdim Z_{d,k} = (d − 1)k + 1` (the claim); the
proof of this case uses only the top degree of the `(dk − 1)`-dimensional spine `X` above.
For `dk = (2^k − 1) j + 1 = dim U + 1` the obstruction lies in `H^{dim U}(X/W_k; ℤ)`, which vanishes
(Lemma 6.4 in its mod `p` form) because `H_{dk−1}(X; 𝔽_p) = 0`. The realization of `X` is a
retract of `Z_{d,k}` (the subdivision map `|X| → |T| ∖ |L|` followed by the map to
`Δ(T ∖ L)` and the spine retraction is the identity), and
`H_{dk−1}(Z_{d,k}) ≅ H¹_c(Z_{d,k}) = 0` by the library's Poincaré duality for the open subset
`Z_{d,k}` of the simply connected oriented manifold `(S^d)^k` (`d ≥ 2`): every compact subset of
`Z_{d,k}` avoids an `ε`-thickening of `Y_{d,k}^{>1}`, which is path-connected for `k ≥ 3`. The
hypothesis (ii) of Theorem 6.3 holds in the positive-determinant reading: `W_k` acts on
`U_k^{⊕j}` with determinant `1` for `k ≥ 3` (`TopComb.MassPartition.det_wkTest`). These versions
are confirmed by the author.

**Example 7.7.** The paper specifies the map `r` by two rotations and a translation of
`(B¹)³_≤` and a figure. `example_7_7` proves `¬ Lemma_7_6 1 3` with the explicit affine map
`r(x, y, z) = (z - 1/2, x/3 + y - 8/15, x - 1/5)` (`exampleMap`) and the triangulation of
`(B¹)³_≤` by the eight tetrahedra `{0 ≤ s₁x ≤ s₂y ≤ s₃z ≤ 1}`, `s ∈ {±1}³`
(`exampleTriangulation`). The zeros of `r'` form the segment from `(2/5, 2/5, 1/2)` to
`(1/10, 1/2, 1/2)`, whose endpoints are fixed by `β₁₂` and `β₂₃`; `r''` does not depend on `z`, so
`a = 0`; `r` has the single zero `(1/5, 7/15, 1/2)` (`exampleMap_zeros`) and `r'` has no zero on
the top lid (`exampleMap_topLid_zeros`). This encoding, with Lemma 7.6 as the proposition
`Lemma_7_6`, is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Lemma 5.2 without the divisibility hypothesis | `lemma_5_2'` | [`EquatorDegree.lean`](GHRTopology/EquatorDegree.lean) |
| Equivariant map for `3 ≤ k ≤ d + 1` and `(d − 1)k + 1 < (2^k − 1)j` | `TopComb.MassPartition.exists_wkMap_of_cohdim_lt` | [`MassPartition/FreeMapsHigher.lean`](../../lib/TopComb/MassPartition/FreeMapsHigher.lean) |
| Three affine planes in `ℝ³` such that each of the eight open sign regions contains at most `⌊n/8⌋` of the `n` labeled points. Points on the planes are excluded from each count. See [Yao–Dobkin–Edelsbrunner–Paterson](https://doi.org/10.1137/0218025). | `discrete_octants` | [`DiscreteOctants.lean`](GHRTopology/DiscreteOctants.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the library's masses and `Δ(j, k)` (`MassPartition/Masses.lean`): the lower bound of Avis and
  Ramos for masses (`ramosBound_le_massDelta`), the bound of Mani-Levitska, Vrećica and Živaljević
  (`massEquipartPropK_mlvz`) and the exact values `massDelta_two_pow`, `massDelta_two_pow_add_one`;
* the reduction (3.1) and `k ≤ d` (`MassPartition/Reductions.lean`, `massDelta_succ_le_two_mul`,
  `IsEquipartitionK.le`), the group `W_k`, the test map and the criterion of Proposition 2.1
  (`MassPartition/Scheme.lean`, `massEquipartPropK_of_forall_exists_zero`), and the equivariant
  extension for a finite group (`Basic/AverageGroup.lean`, `exists_equivariant_extension_group`);
* the classification of the equiparting polynomials along the moment curve
  (`MassPartition/MomentCurve/Classify.lean`, `roots_eq_cutSet`, `measureReal_refRegion_cutSet`)
  and the standard configuration (`MassPartition/MomentCurve/Standard.lean`, `stdMass`) for
  Lemma 5.5;
* Mathlib's `Nat.Prime.emultiplicity_choose` (Kummer's theorem) for Lemma 5.7;
* `TopComb/Index/SphereDegree.lean`: orientations of `(Sⁿ)ᵏ` and of the test sphere, the
  null-homotopy of the inclusion of the equators and the degree `0` of maps homotopic to a
  constant (`TopComb.SphereDegree.degree_comp_equatorPow_eq_zero`), on TauCeti's homological
  degree (`TauCeti.HomologicalOrientation.degree`, `degree_eq_of_homotopy`,
  `surjective_of_degree_ne_zero`, `nonempty_of_simplyConnectedSpace`);
* `TopComb/Index/EquivHopf/` (`Orbits.lean`, `Cylinder.lean`, `Regular.lean`, `Perturb.lean`,
  `Spheres.lean`) and `TopComb/MassPartition/WkDegree.lean`: the theorem of Kushkuley and Balanov
  for products of spheres (`TopComb.EquivHopf.card_dvd_degree_sub`) and its `W_k` case
  (`TopComb.MassPartition.card_wk_dvd_degree_sub`), from the local degree of
  `(1 − t) φ + t ψ` on `M × (0, 1)` (`TopComb.EquivHopf.localDegree_cylMap_eq`, with Tau Ceti's
  cylinder pair in `TopComb/Homotopy/Backport/Cylinder.lean`), an equivariant regular
  approximation (`TopComb.EquivHopf.SphAct.exists_regular_approx`, with TauCeti's Morse–Sard
  theorem) and the count of local indices along free orbits
  (`TopComb.EquivHopf.card_dvd_localDegree`), for Theorem 5.3 and Corollary 5.4;
* `TopComb/Index/BoundaryDegree.lean`, `TopComb/Index/BallSphereDegree.lean`: the degree of
  `φ/|φ|` on the boundary `(S^{d−1})²` of `W ≅ B^d × S^{d−1}` is `±` the local degree of `φ` on the
  interior (`TopComb.BallSphereDegree.degree_ballSphere_eq`);
* `TopComb/Index/OrientationCalculus.lean`, `TopComb/Index/BallSphereCharts.lean`: local degrees
  under homeomorphisms and linear changes of coordinates, and the hemisphere charts of
  `ℝ^d × S^{d−1}` with their orientations;
* `TopComb/MassPartition/MomentCurve/Standard.lean`, `StandardDegree.lean`: the standard
  configuration, its test map and the degree of `φ̃`
  (`TopComb.MassPartition.degree_restrictedTestMap`), from the Brouwer degree of the reference map
  on the slice (`SliceReference.lean`, `TopComb.MassPartition.brouwerDegree_sliceRef_eq`) and the
  signed count `[m, k]_{q=−1}` (`SignedCount.lean`), on TauCeti's local degrees
  (`localDegree_eq_sum_localIndex`, `localIndex_comap_eq_sign_det`) and Mathlib's Brouwer degree;
* `TopComb/MassPartition/Bisector.lean`: bisecting hyperplanes of a mass, the continuity of the
  bisector under uniqueness (`TopComb.MassPartition.HasUniqueBisectors.continuousOn_bisector`)
  and the reduction to masses with unique bisectors
  (`TopComb.MassPartition.massEquipartPropK_of_hasUniqueBisectors`), with the continuity of
  half-space masses of `MassPartition/HalfSpace.lean`, for Propositions 7.1 and 7.3;
* `TopComb/Smith/TopVanishing.lean`: vanishing of mod `p` homology above a degree passes to orbit
  complexes (`TopComb.Smith.quotient_subsingleton_homology_ge`, from Floyd's inequality, (3.4) and
  (2.6) of the library's Smith theory), and the integral form
  (`TopComb.Smith.quotient_subsingleton_cohomology_int_gt`), for Lemma 6.4;
* `TopComb/TopObstruction/Cohomological.lean`: the invariant alternating cochains of a free regular
  complex are the cochains of the orbit complex
  (`TopComb.TopObstruction.exists_cobdry_eq_of_subsingleton`), and with the top-dimensional
  obstruction theory of `TopObstruction/` (generic vertex values, bubbles, extension over the top
  faces) the case `dim X ≤ dim W` of Theorem 6.3
  (`TopComb.TopObstruction.exists_equivariant_ne_zero_of_subsingleton`);
* `TopComb/MassPartition/CubeTriangulation.lean`, `FreeComplex.lean`, `Spine.lean`,
  `FreeMaps.lean` (with `TopComb/Nerve/ProductChains.lean`, `ComplementDual.lean`,
  `Collapse.lean`): the triangulation of `(S^d)^k` with `Y_{d,k}^{>1}` a subcomplex, the map of
  `Z_{d,k}` to the order complex of the faces outside it, its codimension-one `W_k`-spine and the
  case `dk ≤ (2^k − 1) j` of Theorem 6.1;
* `TopComb/MassPartition/FreeHomology.lean`, `SpineHomology.lean`, `WkDeterminant.lean` (with
  `TopComb/Cohomology/OpenCodimOne.lean`, the library's Poincaré duality
  `TopComb.bijective_dualityMap`, and `TopComb/Nerve/ComplementEval.lean`):
  `H_{dk−1}(Z_{d,k}) = 0`, the spine as a retract of `Z_{d,k}`, the positive determinants, and the
  case `dk ≤ (2^k − 1) j + 1` of Theorem 6.1;
* `TopComb/TopObstruction/Higher.lean` and `HigherStep.lean` give the equivariant extension
  over successive skeleta for Theorem 6.3. The obstruction classes use the Hurewicz isomorphism
  on simplex boundaries and skeleta. `TopComb/Smith/AllCoefficients.lean` passes from integral
  cohomology vanishing to vanishing with arbitrary abelian coefficients.
* For the upper bound in `claim_cohdim`, `TopComb/MassPartition/DiagonalNeighborhood.lean`
  gives arbitrarily small `(k − 3)`-connected neighbourhoods of the signed diagonals.
  `TopComb/Cohomology/OpenComplement.lean` uses duality and excision to give homology vanishing
  in `FreeVanishing.lean`. The universal coefficient theorem gives the cohomology bound in
  `FreeCohomology.lean`. For the lower bound `FreeNonvanishing.lean` exhibits a retract, the
  closed manifold of `k − 1` unit tangent vectors based at one point of `S^d`. Its dimension is
  `d + (k − 1)(d − 1) = (d − 1)k + 1`. `FreeMapsHigher.lean` applies the upper bound to the
  spine for Theorem 6.1.
* Mathlib's convex hulls, affine independence and Euclidean spaces for Section 7
  ([`RamosLemma.lean`](GHRTopology/RamosLemma.lean)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library modules listed in the script, including the cohomology calculations, obstruction
theory and equivariant maps of Section 6.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
GHRTopology.lean         root module; imports the files below
GHRTopology/
  Scheme.lean            Section 2: Proposition 2.1
  Bounds.lean            Section 3: Theorems 3.1, 3.2, (3.1), Proposition 3.3, Theorem 3.4
  TwoTwo.lean            Section 4: Theorems 4.1, 4.4, Corollary 4.5
  EquatorDegree.lean     Section 5: Lemma 5.2
  StandardDegree.lean    Section 5: Lemma 5.6
  TwoPowPlusOne.lean     Section 5: Theorem 5.1, Lemmas 5.5, 5.7
  EquivariantMaps.lean   Section 6: Lemma 6.4, Theorem 6.3 for dim X ≤ dim W, Theorem 6.1 for
                         dk ≤ (2^k − 1) j + 1, Corollary 6.2
  SectionSix.lean        Theorems 6.1 and 6.3, claim on cohomological dimension
  RamosLemma.lean        Section 7: (B^p)^q_≤, Definitions 7.4, 7.5, Lemma 7.6 as a definition
  RamosTestMap.lean      Section 7: Propositions 7.1, 7.3, Definition 7.2
  RamosExample.lean      Section 7: Example 7.7
Audit.lean               statements and axiom checks
scripts/verify.sh        verification of this package
GHRTopology/DiscreteOctants.lean                Three-plane partitions of point sets
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
