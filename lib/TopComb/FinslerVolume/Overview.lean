module

public import TopComb.FinslerVolume.BallVolumes
public import TopComb.FinslerVolume.CubeVolumes
public import TopComb.FinslerVolume.EllipsoidVolumes
public import TopComb.FinslerVolume.FinslerComparison
public import TopComb.FinslerVolume.FinslerFunctional
public import TopComb.FinslerVolume.FinslerMeasure
public import TopComb.FinslerVolume.FinslerStructure
public import TopComb.FinslerVolume.HexagonNorm
public import TopComb.FinslerVolume.JohnNorm
public import TopComb.FinslerVolume.LoewnerNorm
public import TopComb.FinslerVolume.NormVolume
public import TopComb.FinslerVolume.NormedSpaceMeasures
public import TopComb.FinslerVolume.Regions
public import TopComb.FinslerVolume.RiemannianMinimum

/-!
# Volumes of Finsler manifolds: overview

This module imports the theory of volumes of normed spaces and of Finsler manifolds. The source is
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 5.5.3 and 5.5.4.

A norm on `ℝⁿ` is a seminorm `p` with `IsDefinite p`. Finsler structures are only assumed to be
continuous, and their norms are symmetric. Manifolds have no boundary.

## Volumes of norms

* `IsNormVolume ν`: the function `ν` is `1` at the Euclidean norm, is multiplied by `|det L|` under
  a linear automorphism `L`, and is monotone. The number `ν(p)` is the volume of the unit cube in
  `(ℝⁿ, p)`.
* Examples: `busemannVolume`, `holmesThompsonVolume`, `comassVolume` (Gromov's `mass*`),
  `inscribedVolume` and `circumscribedVolume` (volumes of the extremal ellipsoids).
* `IsNormVolume.circumscribedVolume_le`, `IsNormVolume.le_inscribedVolume`: the last two are the
  smallest and the largest volume of norms.
* `IsNormVolume.le_sqrt_pow_mul`: two volumes of norms differ at most by the factor `n^{n/2}`. The
  factor is sharp (`inscribedVolume_cubeNorm_eq_mul`).
* `normVolumes_pairwise_ne`: the five examples are pairwise different if `n ≥ 2`.
* `isLeast_inscribedVolume`, `comassVolume_mul_volume_eq`: descriptions by extremal Euclidean norms
  and extremal affine cubes and ellipsoids.

## Ellipsoids

* `norm_eq_of_isInscribed`: uniqueness of the ellipsoid of largest volume in the unit ball.
* `johnNorm p`, `loewnerNorm p`: the Euclidean norms of the inscribed ellipsoid of largest volume
  and of the circumscribed ellipsoid of smallest volume. They depend continuously on `p`
  (`continuousOn_johnNorm`, `continuousOn_loewnerNorm`).
* `dualSeminorm p`: the dual norm.

## Finsler manifolds

* `FinslerStructure E M`: a continuous family of norms on the tangent spaces, with the length of
  curves and the distance `FinslerStructure.edist`.
* `FinslerStructure.edist_le_of_norm_mfderiv_le`, `FinslerStructure.norm_mfderiv_le`: a
  continuously differentiable map does not increase distances if and only if its differentials do
  not increase norms.
* `FinslerStructure.volume Φ ν`: the measure with density `ν(Φ_x)` in coordinates
  (`FinslerStructure.volume_image`).
* `FinslerStructure.volume_ofRiemannian`: on Riemannian manifolds it is the Riemannian volume.
* `FinslerStructure.isLeast_volume_isRiemannian`, `FinslerStructure.isGreatest_volume_isRiemannian`:
  the measures for `inscribedVolume` and `circumscribedVolume` are the smallest Riemannian volume
  above and the largest Riemannian volume below the Finsler structure.
* `FinslerStructure.volume_holmesThompson_image`: the Holmes–Thompson volume is the volume of the
  unit co-ball bundle, up to a constant.

## Finsler volume functionals

* `IsFinslerVolume V`: a function that associates a Borel measure with every Finsler manifold, is
  Lebesgue measure on `ℝⁿ`, and is monotone for diffeomorphisms that do not increase distances.
  `IsLocalFinslerVolume V`: compatibility with open subsets.
* `IsFinslerVolume.eq_volume`: such a functional is given by the volume of norms `normVolumeOf V`;
  `IsFinslerVolume.apply_region` is the formula in open subsets of `ℝⁿ`.
* `IsNormedMeasureFamily.exists_isFinslerVolume`: measures on normed spaces extend to Finsler
  manifolds.
* `existsUnique_isFinslerVolume`: functionals described by the volume of certain sets.
* `IsFinslerVolume.le_sqrt_pow_mul`: two functionals differ at most by the factor `n^{n/2}`.
-/
