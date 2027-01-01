# The number of Tverberg partitions beyond prime powers

Matija Blagojević, Pavle V. M. Blagojević, *The number of Tverberg partitions beyond prime powers*,
preprint (2026).

Source: arXiv:2610.32086 — https://arxiv.org/abs/2610.32086

Formalized in this collection; the authors of the paper were not involved.

Sierksma's conjecture says that every affine map from the simplex of dimension N = (d + 1)(r − 1) to
ℝ^d has at least ((r − 1)!)^d unordered Tverberg partitions into r parts. For every r ≥ 3 and every
decomposition r = kq + s with a prime power q = p^α, the paper gives the lower bound (q/r!)(q/(α +
1))^⌈(r − 1 − 2s)(d + 1)/2⌉, so the minimal number grows exponentially in d for every r, and an
averaged bound with a better rate. The tool is a G-box criterion for elementary abelian subgroups G
of the symmetric group, with Tverberg partitions under difference constraints and an affine matching
theorem as further consequences. Theorems 1.4, 1.7, 1.9 and 3.6, Corollaries 1.5, 1.6, 1.8 and 1.10,
the upper bound Tv_r(d) ≤ ((r − 1)!)^d, Proposition 4.2, Lemmas 4.3 to 4.5, and the lemmas of
Sections 2 and 3 in the form used for them.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4 | `TopComb.TverbergCounts.le_tverbergCount` | proved | For r = kq + s with q = p^α, α ≥ 1, k ≥ 1, s ≥ 0, d ≥ 1 and N = (d + 1)(r − 1), every affine map Δ_N → ℝ^d has at least (q/r!)(q/(α + 1))^⌈(r − 1 − 2s)(d + 1)/2⌉ unordered Tverberg partitions. This includes r = 2; the paper has r ≥ 3. |
| Corollary 1.5 | `TopComb.TverbergCounts.largestPrimePower_le_tverbergCount` | proved | With b(r) = p^α the largest prime power dividing r, at least (b(r)/r!)(b(r)/(α + 1))^⌈N/2⌉ partitions, for r ≥ 2. |
| Corollary 1.6, first part | `TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount` | proved | At least (q_r/r!)β_r^{d+1} partitions, for a decomposition at which β_r is attained. |
| Corollary 1.6, second part | `TopComb.TverbergCounts.blockRate_le_liminf_limsup_le` | proved | For r ≥ 3, 1 < β_r ≤ liminf Tv_r(d)^{1/d} ≤ limsup Tv_r(d)^{1/d} ≤ (r − 1)!. |
| Section 1, β_r is a maximum | `TopComb.TverbergCounts.isGreatest_blockRate` | proved | The maximum in the definition of β_r is attained. |
| Section 1, the upper bound | `TopComb.TverbergCounts.minTverbergCount_le` | proved | Tv_r(d) ≤ ((r − 1)!)^d. |
| Theorem 1.7 | `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem` | proved | Tverberg partitions with difference constraints along an oriented matching, for every set Γ ⊆ 𝔽_p^α whose differences generate 𝔽_p^α, and every n ≥ N in place of n = N. |
| Theorem 1.7, continuous maps | `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem_of_continuousOn` | proved | For r = q a prime power the same for continuous maps. |
| Theorem 1.7, labellings | `TopComb.TverbergCounts.exists_isGood_fits` | proved | A form in which every pair of the matching may have its own set Γ_e. |
| Corollary 1.8 | `TopComb.TverbergCounts.exists_tverbergPartition_matching` | proved | For r ≥ 3, d ≥ 1, n ≥ N and every matching M on the vertices of Δ_n, every affine map Δ_n → ℝ^d has a Tverberg partition whose faces contain all vertices and separate the two vertices of every edge of M. |
| Theorem 1.9 | `TopComb.TverbergCounts.averaged_le_tverbergCount` | proved | The averaged lower bound (q k! s!/r!) C(N + 1, s(d + 1)) ([u^{N+1−s(d+1)}](1 + u)^{N+1−2⌊(N+1)/2⌋}(1 + 2u + ((α + 1)/q)u²)^{⌊(N+1)/2⌋})^{−1}. |
| Section 1, comparison of the bounds | `TopComb.TverbergCounts.blockBound_le_averagedBound` | proved | The bound of Theorem 1.9 is at least the bound of Theorem 1.4. |
| Section 1, β'_r | `TopComb.TverbergCounts.isGreatest_averagedRate` | proved | The supremum in the definition of β'_r is attained. |
| Section 1, the positive root | `TopComb.TverbergCounts.existsUnique_pos_root` | proved | The quadratic equation for the maximizing u has a unique positive root. |
| Corollary 1.10 | `TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf` | proved | For r ≥ 3, liminf Tv_r(d)^{1/d} ≥ max{β_r, β'_r}. |
| Theorem 3.6 | `TopComb.TverbergCounts.exists_disjoint_faces_of_boxes` | proved | The G-box criterion: a G-invariant subcomplex L of the deleted join that is homologically (N − 1)-connected over 𝔽_p, with L[U] homologically (N − 2)-connected for every G-box U, contains a Tverberg face of every affine map. |
| Theorem 3.6, one orbit, continuous maps | `TopComb.TverbergCounts.exists_disjoint_faces_of_isPretransitive` | proved | If G has one orbit, the criterion holds for continuous maps. |
| Theorem 3.6, the topological part | `TopComb.BoxCriterion.false_of_acyclic_fibres` | proved | The contradiction from acyclic fibres over the fixed sphere, in the Čech cohomology of Borel constructions. |
| Lemmas 3.3 to 3.5, the class Θ | `TopComb.BoxCriterion.exists_class_not_from_base` | proved | A class in degree N − 1 whose restriction over the fixed sphere does not come from the base. |
| Lemma 2.3, one direction | `TopComb.TverbergCounts.isTverbergFace_of_testMap_eq_zero` | proved | A zero of the test map gives a Tverberg face. |
| Lemma 2.4 | `TopComb.TverbergCounts.exists_mem_nonposVertices` | proved | The set of vertices with nonpositive values. |
| Proposition 2.9 | `TopComb.TverbergCounts.isIso_pointCohomologyMap_incidenceSpace` | proved | The incidence space has the cohomology of a point in the degrees in which L has. |
| Lemma 3.2 | `TopComb.TverbergCounts.isBox_nonposVertices` | proved | The sets of nonpositive vertices at fixed points are G-boxes. |
| Proposition 4.2 (1) | `TopComb.TverbergCounts.smul_mem_differenceComplex` | proved | The difference complex is G-invariant. |
| Proposition 4.2 (2) | `TopComb.TverbergCounts.exists_allowed` | proved | Allowed labels exist. |
| Proposition 4.2 (3) | `TopComb.TverbergCounts.isAcyclicBelow_differenceComplex` | proved | Connectivity of the difference complex and of its G-box subcomplexes. |
| Lemma 4.3 (1) | `TopComb.TverbergCounts.ncard_isTverbergPartition` | proved | Counting ordered and unordered Tverberg partitions. |
| Lemma 4.3 (3) | `TopComb.TverbergCounts.card_filter_le_of_isGood` | proved | The number of good labellings of a partition. |
| Lemma 4.4 | `TopComb.TverbergCounts.card_fits_translates` | proved | Counting translates of labellings. |
| Lemma 4.5 | `TopComb.TverbergCounts.sub_mul_le_two_mul_blockPairs` | proved | The bound on pairs in blocks. |
| Section 4, the average over matchings | `TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin` | proved | The generating function of the average over matchings. |
| Section 1, general position | `TopComb.TverbergCounts.dense_isInGeneralPosition` | proved | Affine maps in general position are dense. |
| Section 1, the limit argument | `TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition` | proved | A bound for maps in general position holds for all affine maps. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TverbergCounts.le_tverbergCount` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.largestPrimePower_le_tverbergCount` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.mul_blockRate_pow_le_tverbergCount` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.blockRate_le_liminf_limsup_le` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.isGreatest_blockRate` | [Lean file](../../lib/TopComb/TverbergCounts/AveragedRates.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.minTverbergCount_le` | [Lean file](../../lib/TopComb/TverbergCounts/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem_of_continuousOn` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_isGood_fits` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_tverbergPartition_matching` | [Lean file](../../lib/TopComb/TverbergCounts/AffineMatching.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.averaged_le_tverbergCount` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.blockBound_le_averagedBound` | [Lean file](../../lib/TopComb/TverbergCounts/AveragedBound.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.isGreatest_averagedRate` | [Lean file](../../lib/TopComb/TverbergCounts/AveragedRates.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.existsUnique_pos_root` | [Lean file](../../lib/TopComb/TverbergCounts/AveragedRates.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.max_blockRate_averagedRate_le_liminf` | [Lean file](../../lib/TopComb/TverbergCounts/LowerBounds.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.exists_disjoint_faces_of_boxes` | [Lean file](../../lib/TopComb/TverbergCounts/BoxCriterion.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_disjoint_faces_of_isPretransitive` | [Lean file](../../lib/TopComb/TverbergCounts/BoxCriterion.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.BoxCriterion.false_of_acyclic_fibres` | [Lean file](../../lib/TopComb/BoxCriterion/Criterion.lean) | [Audit](../../lib/Audit/BoxCriterion.lean) |
| `TopComb.BoxCriterion.exists_class_not_from_base` | [Lean file](../../lib/TopComb/BoxCriterion/SphereClasses.lean) | [Audit](../../lib/Audit/BoxCriterion.lean) |
| `TopComb.TverbergCounts.isTverbergFace_of_testMap_eq_zero` | [Lean file](../../lib/TopComb/TverbergCounts/TestMap.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_mem_nonposVertices` | [Lean file](../../lib/TopComb/TverbergCounts/IncidenceSpace.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.isIso_pointCohomologyMap_incidenceSpace` | [Lean file](../../lib/TopComb/TverbergCounts/IncidenceSpace.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.isBox_nonposVertices` | [Lean file](../../lib/TopComb/TverbergCounts/IncidenceSpace.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.smul_mem_differenceComplex` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.exists_allowed` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.isAcyclicBelow_differenceComplex` | [Lean file](../../lib/TopComb/TverbergCounts/DifferencePartitions.lean) | [Audit](../../lib/Audit/TverbergCounts.lean) |
| `TopComb.TverbergCounts.ncard_isTverbergPartition` | [Lean file](../../lib/TopComb/TverbergCounts/OrderedPartitions.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.card_filter_le_of_isGood` | [Lean file](../../lib/TopComb/TverbergCounts/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.card_fits_translates` | [Lean file](../../lib/TopComb/TverbergCounts/TranslatedCounts.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.sub_mul_le_two_mul_blockPairs` | [Lean file](../../lib/TopComb/TverbergCounts/TranslatedCounts.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin` | [Lean file](../../lib/TopComb/TverbergCounts/MatchingAverages.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.dense_isInGeneralPosition` | [Lean file](../../lib/TopComb/TverbergCounts/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |
| `TopComb.TverbergCounts.le_tverbergCount_of_isInGeneralPosition` | [Lean file](../../lib/TopComb/TverbergCounts/GeneralPosition.lean) | [Audit](../../lib/Audit/TverbergCountAverages.lean) |

## Differences from the paper

Theorems 1.4 and 1.9 are stated for every decomposition r = kq + s, so for r ≥ 2 (printed: r ≥ 3);
Corollary 1.5 for r ≥ 2. The exponent of Theorem 1.4 is an integer ceiling and the power an integer
power. Theorem 1.7 and Corollary 1.8 are stated for n ≥ N, as in the proofs; the printed statements
have n = N. Theorem 3.6 is stated for actions on a finite set of labels; G ≤ 𝔖_r is the printed
case.

Cohomology: all arguments use the Čech cohomology with coefficients in 𝔽_p of the Borel
constructions E ×_G X for one compact free G-space E, a join of copies of G. Lemmas 3.3 to 3.5
(Euler class, class Θ) are replaced by a class with zero inverse image over the sphere from the
Volovikov index and a class Θ built by Mayer–Vietoris connecting maps; only the property of Θ that
the proof of Theorem 3.6 uses is proved. Proposition 2.9 is stated in the form used for Theorem 3.6.

Theorem 1.4, and with it Corollaries 1.5 and 1.6, is deduced from Theorem 1.9 by a comparison of the
two bounds; the paper proves Theorem 1.4 first by a separate count. The average over the matchings
is computed with the symmetry of the set of matchings, the rate of the binomial coefficients from
the largest term of the binomial expansion in place of Stirling, and the maximum of β′_r with the
weighted inequality of the arithmetic and geometric means.

The upper bound Tv_r(d) ≤ ((r − 1)!)^d uses points on a stretched moment curve and an affine map in
general position near them, in place of the (d + 1)-clouds configuration. Density of general
position follows from strong general position in the sense of Perles and Sigron. Corollary 1.8 is
derived with Γ the set of all nonzero vectors; Theorem 1.7 allows a different set for every pair of
the matching.


## Not formalized

- Sections 2.2 and 2.3: zero-avoiding complexes, the covering scheme and Theorem 2.5; Theorem 3.6
  does not need them.
- The converse direction of Lemma 2.3, and that pr₂* in Proposition 2.9 is an isomorphism for every
  complex without Tverberg faces.
- The remark after Proposition 4.2 that the generation hypothesis is necessary.
- That the (d + 1)-clouds configuration has exactly ((r − 1)!)^d Tverberg partitions (cited).
- Tables, numerical values, the asymptotics of β_r and the comparison with Theorem 1.3.

## Sources consulted

- arXiv:2610.32086v1 (full text)
