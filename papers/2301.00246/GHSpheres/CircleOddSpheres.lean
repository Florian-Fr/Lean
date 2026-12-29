module

public import GHSpheres.Remark55
public import TopComb.GromovHausdorff.CircleOddSpheres

@[expose] public section

/-!
# The Gromov–Hausdorff distance between the circle and the spheres of odd dimension

Remark 5.5 of arXiv:2301.00246 gives `2 d_GH(S¹, S^{2k+1}) ≥ 2πk/(2k+1)`
(`GHSpheres.remark_5_5_circle`). The library contains the matching upper bound, with the proof of
H. Adams, *Tight upper bound on d_GH(S¹, S^{2k+1}): GPT's short proof*, arXiv:2608.21587
(`TopComb.CircleOddSpheres.two_mul_ghDist_le`). Together they give the exact value.
-/

namespace GHSpheres

open Real TopComb.Rips

/-- **The Gromov–Hausdorff distance between the circle and `S^{2k+1}`**, `k ≥ 1`, for the geodesic
metrics: `2 d_GH(S¹, S^{2k+1}) = 2πk/(2k+1)`. The upper bound is due to M. Harrison and
R. A. Jeffs; the lower bound is Remark 5.5 of arXiv:2301.00246, and the statement is in the
introduction of arXiv:2608.21587. -/
theorem two_mul_ghDist_circle_odd_sphere {k : ℕ} (hk : 1 ≤ k) :
    2 * GromovHausdorff.ghDist (GeoSphere 1) (GeoSphere (2 * k + 1)) =
      2 * π * k / (2 * k + 1) :=
  (TopComb.CircleOddSpheres.two_mul_ghDist_le hk).antisymm (remark_5_5_circle k hk).2

end GHSpheres
