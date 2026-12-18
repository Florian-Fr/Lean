module

public import MetricReconstruction.CriticalConnectivity
public import QuantifyingDiscontinuity.Tverberg
public import TopComb.MetricThickening.Isometry

@[expose] public section

/-! # Critical connectivity for the sum-zero representation sphere -/

noncomputable section

open MetricReconstruction TopComb TopComb.Discontinuity TopologicalSpace

namespace QuantifyingDiscontinuity

/-- Orthonormal coordinates preserve the angular metric on the sum-zero sphere. -/
def SumZero.angularSphereIsometry {r d n : ℕ} (hr : 1 ≤ r) (hdim : d * (r - 1) = n + 1) :
    AngSphere (SumZero r d) ≃ᵢ AngSphere (SphereAmbient n) :=
  AngSphere.mapEquiv (((stdOrthonormalBasis ℝ (SumZero r d)).reindex
    (finCongr ((finrank_SumZero hr).trans hdim))).repr)

/-- The thickening of the sum-zero sphere at the regular-simplex angle is
`d * (r - 1)`-connected. -/
theorem isConnBelow_tverbergThickening {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    IsConnBelow (d * (r - 1) + 1)
      (MetricThickening (AngSphere (SumZero r d)) (tverbergAngle r d)) := by
  let n := d * (r - 1) - 1
  have hdim : d * (r - 1) = n + 1 := by
    have hpos := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < r - 1)
    dsimp [n]
    omega
  have hscale : tverbergAngle r d = Real.arccos (-1 / ((n : ℝ) + 1)) := by
    rw [tverbergAngle, hdim, Nat.cast_add, Nat.cast_one]
  rw [hscale, hdim]
  let e := (vietorisRipsLeIsometryEquiv (X := AngSphere (SphereAmbient n))
    (r := Real.arccos (-1 / ((n : ℝ) + 1)))).trans
    (MetricThickening.mapIsometryEquiv (SumZero.angularSphereIsometry (by omega) hdim).symm)
  exact (IsConnBelow.homeomorph_iff e.toHomeomorph (n + 2)).1
    (isConnBelow_criticalGeodesicThickening n)

end QuantifyingDiscontinuity
