module

public import TopComb.SystolicGeometry.LargeVolumeGrowth
public import TopComb.SystolicGeometry.RiemannianSurfaces
public import TopComb.SystolicGeometry.VolumeGrowth

/-!
# Systolic geometry: overview

This module imports lower bounds for areas of surfaces and for the volume growth of tori. The source
is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 5.6.2 and 8.5.3.

## Lipschitz volume bounds

`HasLipschitzVolumeBound n ν` says that maps `f : X → ℝⁿ` with nonexpanding coordinates satisfy
`∫ #(s ∩ f⁻¹ y) dy ≤ ν s`. It holds for the volume of Riemannian manifolds
(`hasLipschitzVolumeBound_riemannianVolume`), and it passes to local isometries
(`HasLipschitzVolumeBound.of_isLocalIsometry`). The theorems are stated for length spaces whose
volume has this property. `RiemannianSurfaces` contains the statements for Riemannian manifolds.

## Surfaces

* `ofReal_mul_le_of_homeomorph_sphere`: a lower bound for the area of a sphere in terms of the
  distances of four points.
* `systole`: the infimum of the lengths of noncontractible loops.
* `systole_sq_le_of_homeomorph_realProjectivePlane`, `systole_sq_le_of_homeomorph_torus`:
  `sys(M)² ≤ 4 area(M)` for projective planes and tori.

## Volume growth of periodic metrics

* `two_div_pow_le_asymptoticVolume`: the asymptotic volume of a periodic metric of dimension `n` is
  at least `(2 / n)ⁿ`.
* `two_pow_mul_le_asymptoticVolume_mul`: a stronger bound in terms of parallelepipeds that contain
  the unit ball of the stable norm.
* `ofReal_div_pow_le_of_le_stableNorm`: a lower bound for the volume of tori in terms of the stable
  norms of lattice vectors.
* `exists_lt_riemannian_asymptoticVolume`: there is no upper bound for the asymptotic volume.

## Example

The systole of the real line is infinite, because the line is simply connected.
-/

public section

open scoped ENNReal

namespace TopComb.SystolicGeometry

/-- The systole of a simply connected space is infinite. -/
theorem systole_eq_top_of_simplyConnectedSpace (X : Type*) [PseudoEMetricSpace X]
    [SimplyConnectedSpace X] : systole X = ∞ :=
  top_le_iff.1 (le_systole_iff.2 fun _ _ h ↦ (h (SimplyConnectedSpace.paths_homotopic _ _)).elim)

example : systole ℝ = ∞ := systole_eq_top_of_simplyConnectedSpace ℝ

end TopComb.SystolicGeometry
