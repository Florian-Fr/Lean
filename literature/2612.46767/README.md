# Homotopy stability and Vietoris–Rips reconstruction for spaces with centers

R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
preprint (2026).

Source: arXiv:2612.46767 — https://arxiv.org/abs/2612.46767

Formalized in this collection; the authors of the paper were not involved.

A metric space has λ-centers below D₀ if every finite set of diameter less than D₀ has a point
within λ times its diameter of all its points, chosen so that centers of nested sets stay close.
Complete spaces with centers satisfy the theorem of Hausmann: the Vietoris–Rips complex at every
scale below D₀ is homotopy equivalent to the space. One reconstruction theorem, for a correspondence
that controls distances at two scales, gives homotopy stability under Gromov–Hausdorff
perturbations, finiteness of homotopy types in precompact families, reconstruction from dense
subsets, and, with a largest shortcut in place of the large-scale distortion, reconstruction of
compact geodesic subspaces of ℝ^N from Hausdorff-close samples. All numbered theorems, propositions,
lemmas and corollaries: Propositions 2.7, 2.9, 3.5, 3.8 and 5.1, Lemmas 3.4, 3.7, 4.1 and 5.3,
Theorems 5.5, 6.1, 7.1 and 9.1, Corollaries 5.4, 6.4, 6.5, 7.2, 7.3 and 8.7, with Remarks 2.2, 3.2,
3.9, 5.6 and 9.2, Example 2.6 for the snowflake metric, and the constants of the examples of Section
8 for spaces with centers.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Remark 2.2 | `TopComb.SpacesWithCenters.half_le_of_dist_lt` | proved | λ ≥ 1/2 as soon as two distinct points are at distance less than D₀. |
| Remark 2.2, diameter | `TopComb.SpacesWithCenters.CenterMap.diam_insert_center` | proved | Adding the center does not increase the diameter. |
| Example 2.6 | `TopComb.SpacesWithCenters.HasCenters.snowflaking` | proved | (X, d^α) has centers for 0 < α ≤ 1. |
| Proposition 2.7 | `TopComb.SpacesWithCenters.HasCenters.exists_path` | proved | In a complete space with centers, points at distance D < D₀ are joined by a Hölder path with exponent log(1/λ)/log 2 that stays within λD/(1 − λ) of the start. |
| Proposition 2.9 | `TopComb.SpacesWithCenters.HasCenters.exists_extension` | proved | Realizing simplices: continuous maps from realizations whose values on a simplex depend only on its vertices and stay near them. |
| Remark 3.2 | `TopComb.SpacesWithCenters.isGeodesicSubspace_of_isCompact` | proved | A compact set in which any two points are joined by a path of finite length is a geodesic subspace. |
| Lemma 3.4 | `TopComb.SpacesWithCenters.epsPathEDist_eq_of_dist_lt` | proved | The ε-path metric agrees with the distance below ε. |
| Proposition 3.5 | `TopComb.SpacesWithCenters.epsPathEDist_le_lengthEDist` | proved | The ε-path metric is at most the length metric, in every metric space. |
| Lemma 3.7 (1) | `TopComb.SpacesWithCenters.largestShortcut_mono` | proved | The largest shortcut is monotone. |
| Lemma 3.7 (2) | `TopComb.SpacesWithCenters.tendsto_largestShortcut` | proved | The largest shortcut tends to 0 as ε → 0, in every proper metric space. |
| Proposition 3.8 | `TopComb.SpacesWithCenters.lengthEDist_le_epsPathEDist` | proved | d_X^L(x₁, x₂) ≤ d_S^ε(s₁, s₂) + 2α + ν_R^{ε/2+α}(X) for close pairs, in every real normed space. |
| Remark 3.9 | `TopComb.SpacesWithCenters.largestShortcut_le_max` | proved | ν_R^ε(X) ≤ max{R′, (δ_{R′}^ε(X) − 1)R}. |
| Example 3.10 | `TopComb.SpacesWithCenters.largestShortcut_branchPoint_le` | proved | ν ≤ 2ε for the branch point example. |
| Lemma 4.1 | `TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision` | proved | For a flag complex L and simplicial maps f from K and g from sd K to L such that the image of every simplex σ under f together with g(σ) spans a simplex, \|f\| and \|g\| are homotopic. |
| Proposition 5.1 | `TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion` | proved | Inclusions of Vietoris–Rips complexes below D₀ are homotopy equivalences. |
| Lemma 5.3 | `TopComb.SpacesWithCenters.HasCenters.exists_continuous_approximation` | proved | Continuous approximation relative to a closed set. |
| Corollary 5.4 | `TopComb.SpacesWithCenters.HasCenters.homotopic_of_dist_le` | proved | Close maps are homotopic. |
| Corollary 5.4, with the bound | `TopComb.SpacesWithCenters.HasCenters.exists_homotopy_of_dist_le` | proved | The same with a bound on the tracks of the homotopy. |
| Theorem 5.5 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self` | proved | A complete space with λ-centers below D₀ is homotopy equivalent to its Vietoris–Rips complex at every scale 0 < β < D₀. |
| Remark 5.6 | `TopComb.SpacesWithCenters.HasCenters.hasRipsModelBelow` | proved | Complete spaces with centers satisfy the hypothesis of Theorem 6.1. |
| Theorem 6.1 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_correspondence` | proved | A correspondence that controls distances at two scales a, b with λb ≤ a and b < D₀ gives ℛ_β(S) ≃ X. |
| Definition 6.3, remark | `TopComb.SpacesWithCenters.areClose_of_ghDist_lt` | proved | Compact spaces at Gromov–Hausdorff distance less than η are (η, R)-close for every R. |
| Corollary 6.4 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose` | proved | Reconstruction from (η, R)-close spaces. |
| Corollary 6.5 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt` | proved | Homotopy stability. |
| Corollary 6.5, Gromov–Hausdorff form | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt` | proved | Compact spaces with centers at Gromov–Hausdorff distance less than (1 − λ)D₀/4 are homotopy equivalent. |
| Theorem 7.1 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_epsPathSpace` | proved | ℛ^ε_β(S) ≃ X for samples S at Hausdorff distance less than ξε/2. |
| Theorem 7.1, the hypotheses of Theorem 6.1 | `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel` | proved | The correspondence of Theorem 7.1 satisfies the hypotheses of Theorem 6.1. |
| Theorem 7.1, more precisely | `TopComb.SpacesWithCenters.isCorrespondence_nearCorrespondence` | proved | The set of pairs at distance less than ξε/2 is a correspondence. |
| Theorem 7.1, distances | `TopComb.SpacesWithCenters.HasCenters.dist_le_of_mem_nearCorrespondence` | proved | The distance estimates for this correspondence. |
| Corollary 7.2 (i) | `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_half` | proved | The constants for λ = 1/2. |
| Corollary 7.2 (ii) | `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters` | proved | The constants for λ = 3/4. |
| Corollary 7.3 | `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv` | proved | Euclidean stability. |
| Corollary 7.3 (i) | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half` | proved | The case λ = 1/2. |
| Corollary 7.3 (ii) | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters` | proved | The case λ = 3/4. |
| Example 8.1, constants | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_half` | proved | The constants for spaces with 1/2-centers. |
| Example 8.3, constants | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_threeQuarters` | proved | The constants for spaces with 3/4-centers. |
| Example 8.4, constants | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two` | proved | The constants for spaces with 1/√2-centers. |
| Example 8.5 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking` | proved | Reconstruction for snowflaked spaces. |
| Corollary 8.7 | `TopComb.SpacesWithCenters.exists_finite_representatives` | proved | A precompact family of compact spaces with centers, for the same λ and D₀, has finitely many homotopy types. |
| Before Example 8.9 | `TopComb.SpacesWithCenters.HasCenters.mono` | proved | λ-centers are μ-centers for λ ≤ μ < 1. |
| Examples 8.10 and 8.11, constants | `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters_of_le` | proved | The constants for λ ≤ 3/4. |
| Theorem 9.1 | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset` | proved | If every point of X is within η of some point of A ⊆ X, η > 0, 2η ≤ (1 − λ)β and β + 2η < D₀, then ℛ_β(A) ≃ X. |
| Remark 9.2 (λ = 1/2) | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_half` | proved | The constants for subsets, λ = 1/2. |
| Remark 9.2 (λ = 3/4) | `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_threeQuarters` | proved | The constants for subsets, λ = 3/4. |
| Section 7, completeness | `TopComb.SpacesWithCenters.LengthSubspace.completeSpace` | proved | (X, d_X^L) is complete if X is compact in a normed space. |
| Section 8, finite complexes | `TopComb.SpacesWithCenters.HasCenters.exists_finite_ripsComplex` | proved | A compact space with centers is homotopy equivalent to a finite simplicial complex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SpacesWithCenters.half_le_of_dist_lt` | [Lean file](../../lib/TopComb/SpacesWithCenters/Basic.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.CenterMap.diam_insert_center` | [Lean file](../../lib/TopComb/SpacesWithCenters/Basic.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.snowflaking` | [Lean file](../../lib/TopComb/SpacesWithCenters/Snowflakes.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.exists_path` | [Lean file](../../lib/TopComb/SpacesWithCenters/Paths.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.exists_extension` | [Lean file](../../lib/TopComb/SpacesWithCenters/RealizingSimplices.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.isGeodesicSubspace_of_isCompact` | [Lean file](../../lib/TopComb/SpacesWithCenters/LengthMetric.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.epsPathEDist_eq_of_dist_lt` | [Lean file](../../lib/TopComb/SpacesWithCenters/EpsPathMetric.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.epsPathEDist_le_lengthEDist` | [Lean file](../../lib/TopComb/SpacesWithCenters/PathComparison.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.largestShortcut_mono` | [Lean file](../../lib/TopComb/SpacesWithCenters/Shortcut.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.tendsto_largestShortcut` | [Lean file](../../lib/TopComb/SpacesWithCenters/Shortcut.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.lengthEDist_le_epsPathEDist` | [Lean file](../../lib/TopComb/SpacesWithCenters/PathComparison.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.largestShortcut_le_max` | [Lean file](../../lib/TopComb/SpacesWithCenters/Shortcut.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.largestShortcut_branchPoint_le` | [Lean file](../../lib/TopComb/SpacesWithCenters/BranchPoint.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.realizationMap_homotopic_of_barycentricSubdivision` | [Lean file](../../lib/TopComb/SpacesWithCenters/SubdivisionHomotopy.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isHomotopyEquiv_ripsInclusion` | [Lean file](../../lib/TopComb/SpacesWithCenters/RipsInclusion.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.exists_continuous_approximation` | [Lean file](../../lib/TopComb/SpacesWithCenters/Approximation.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.homotopic_of_dist_le` | [Lean file](../../lib/TopComb/SpacesWithCenters/Approximation.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.exists_homotopy_of_dist_le` | [Lean file](../../lib/TopComb/SpacesWithCenters/Approximation.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self` | [Lean file](../../lib/TopComb/SpacesWithCenters/Hausmann.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.hasRipsModelBelow` | [Lean file](../../lib/TopComb/SpacesWithCenters/Hausmann.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_correspondence` | [Lean file](../../lib/TopComb/SpacesWithCenters/Reconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.areClose_of_ghDist_lt` | [Lean file](../../lib/TopComb/SpacesWithCenters/Reconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose` | [Lean file](../../lib/TopComb/SpacesWithCenters/Reconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt` | [Lean file](../../lib/TopComb/SpacesWithCenters/Reconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_ghDist_lt` | [Lean file](../../lib/TopComb/SpacesWithCenters/Finiteness.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_epsPathSpace` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.isCorrespondence_nearCorrespondence` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.dist_le_of_mem_nearCorrespondence` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_half` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_half` | [Lean file](../../lib/TopComb/SpacesWithCenters/Examples.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_threeQuarters` | [Lean file](../../lib/TopComb/SpacesWithCenters/Examples.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_one_div_sqrt_two` | [Lean file](../../lib/TopComb/SpacesWithCenters/Examples.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_areClose_snowflaking` | [Lean file](../../lib/TopComb/SpacesWithCenters/Snowflakes.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.exists_finite_representatives` | [Lean file](../../lib/TopComb/SpacesWithCenters/Finiteness.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.mono` | [Lean file](../../lib/TopComb/SpacesWithCenters/Basic.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.isEuclideanModel_threeQuarters_of_le` | [Lean file](../../lib/TopComb/SpacesWithCenters/EuclideanReconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset` | [Lean file](../../lib/TopComb/SpacesWithCenters/Reconstruction.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_half` | [Lean file](../../lib/TopComb/SpacesWithCenters/Examples.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_of_subset_threeQuarters` | [Lean file](../../lib/TopComb/SpacesWithCenters/Examples.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.LengthSubspace.completeSpace` | [Lean file](../../lib/TopComb/SpacesWithCenters/LengthMetric.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |
| `TopComb.SpacesWithCenters.HasCenters.exists_finite_ripsComplex` | [Lean file](../../lib/TopComb/SpacesWithCenters/Finiteness.lean) | [Audit](../../lib/Audit/SpacesWithCenters.lean) |

## Differences from the paper

Theorem 9.1 and Remark 9.2: the hypothesis that every point of X is at distance ≤ η from A is read
as: within η of some point of A. The proof in the paper begins with this choice (a map Φ with d(x,
Φ(x)) ≤ η). For 2η < (1 − λ)β this agrees with the reading by the infimum of the distances, since η
can then be replaced by a slightly larger η′ with 2η′ ≤ (1 − λ)β and β + 2η′ < D₀. The two readings
differ only when 2η = (1 − λ)β and the distances are not attained; the formal statement covers this
boundary case under the first reading only.

ℛ_β(X) is the closed Vietoris–Rips complex (diameter ≤ β), as in the paper, with the weak topology
on its realization. The hypothesis of Theorem 6.1 that ℛ_{t₀}(X) ≃ X for some 0 < t₀ < D₀ is kept in
Theorems 6.1 and 9.1 and Corollaries 6.4 and 6.5; complete spaces with centers satisfy it, and no
cited theorem is a hypothesis.

Theorem 7.1 is proved in a stronger form: E is any real normed space in place of ℝ^N, S need not be
compact, the hypothesis ℛ_{t₀}(X) ≃ X is not needed since (X, d_X^L) is complete for compact X, and
a compact geodesic subspace is stated as a compact subspace with finite length metric, the same by
Remark 3.2. The length metric, the ε-path metric, ν and δ take values in [0, ∞].

Propositions 3.5 and 3.8 and Lemma 3.7 (2) do not assume that X is geodesic. Example 2.6 and Example
8.5 hold for 0 < α ≤ 1. In Corollary 8.7 a precompact family is one whose points in the
Gromov–Hausdorff space form a totally bounded set, and the conclusion is a finite set of
representatives.

Proofs that differ: in Proposition 2.9 the value at a point is a limit of centers over the carriers
in iterated subdivisions, without a mesh estimate; in Lemma 4.1 the homotopy is given by a formula
on the subdivision; Corollary 8.7 follows from Corollary 6.5 and a finite cover by balls in the
Gromov–Hausdorff space.

The statements on constants in Sections 7 to 9 are about spaces with λ-centers below D₀; they do not
say that graphs or spaces of bounded curvature have centers.


## Not formalized

- Examples 2.3, 8.1 and 8.9: finite metric graphs have 1/2-centers (a cited result).
- Examples 2.4, 8.3 and 8.10: spaces with curvature bounded above have 3/4-centers (a cited result).
- Examples 2.5, 8.4 and 8.11: complete CAT(0) spaces have 1/√2-centers (needs the theorem of Jung
  for CAT(0) spaces).
- Example 2.6, other claims; Remark 2.8 on spaces without centers; Definition 2.10 and the
  comparison with local geometric contractibility; the last sentence of Remark 3.2; the second part
  of Example 3.10; Remark 3.11.
- Remark 5.8 on neighbourhood extensions, and the comparisons with the literature in Remarks 4.2,
  5.7, 6.2, 8.2, 8.6 and 8.8.

## Sources consulted

- arXiv:2612.46767v1 (full text)
