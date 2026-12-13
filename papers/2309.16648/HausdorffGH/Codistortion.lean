module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# The Kalton–Ostrovskii formula

Section 9 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) recalls from Kalton and
Ostrovskii that `d_GH(X, Y) = ½ inf_{g, h} max {dis g, dis h, codis(g, h)}`, the infimum over all
functions `g : X → Y` and `h : Y → X`, where `dis g = sup |d(x, x') - d(g x, g x')|` and
`codis(g, h) = sup_{x, y} |d(x, h y) - d(g x, y)|`. With `d_GH` the correspondence distance
`Metric.correspondenceEGHDist` and the extended distortions `Metric.mapEDistortion` and
`Metric.pairECodistortion` of the vendored PaperLib module, this is
`Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`, which holds for all pseudometric
spaces, including empty ones.
-/

@[expose] public section

open Metric
open scoped ENNReal

namespace HausdorffGH

/-- **The Kalton–Ostrovskii formula** (arXiv:2309.16648, Section 9):
`d_GH(X, Y) = ½ inf_{g, h} max {dis g, dis h, codis(g, h)}`, the infimum running over all (not
necessarily continuous) functions `g : X → Y` and `h : Y → X`. -/
theorem kalton_ostrovskii (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    correspondenceEGHDist X Y =
      (⨅ (g : X → Y) (h : Y → X),
        max (max (mapEDistortion g) (mapEDistortion h)) (pairECodistortion g h)) / 2 := by
  rw [← kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist, kaltonOstrovskiiEGHDist_def]

/-- The Kalton–Ostrovskii formula in the form `2 d_GH(X, Y) = inf_{g, h} max {dis g, dis h,
codis(g, h)}`. -/
theorem two_mul_correspondenceEGHDist_eq_iInf (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] :
    2 * correspondenceEGHDist X Y =
      ⨅ (g : X → Y) (h : Y → X),
        max (max (mapEDistortion g) (mapEDistortion h)) (pairECodistortion g h) := by
  rw [kalton_ostrovskii, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

end HausdorffGH
