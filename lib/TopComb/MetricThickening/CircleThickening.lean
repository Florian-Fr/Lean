module

public import TopComb.MetricThickening.Circle.CriticalScale

@[expose] public section

/-!
# The first two homotopy types of circle metric thickenings

For the geodesic circle and closed support-diameter condition, the metric thickening is homotopy
equivalent to `S¹` below `2π/3` and to `S³` at `2π/3`. These are the homotopy equivalences of
Section 5 of arXiv:1907.06276. The second is cited in Section 8 of arXiv:2106.14677; the first is
the `k = 0` member of the circle family `S¹_δ ≃ S^{2k+1}` that Section 2.1 of arXiv:2106.14677
states for `k ≥ 1`.

The equivalences are ordinary homotopy equivalences of topological spaces.
-/

noncomputable section

namespace TopComb.MetricThickening

/-- The circle thickening at `0 ≤ r < 2π/3` is homotopy equivalent to `S¹`, as stated after
Theorem 23 of arXiv:1907.06276; the `k = 0` member of the circle family of Section 2.1 of
arXiv:2106.14677. -/
theorem nonempty_circleHomotopyEquiv {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * Real.pi / 3) :
    Nonempty (ContinuousMap.HomotopyEquiv (MetricThickening (Rips.GeoSphere 1) r)
      (Examples.Sphere 1)) :=
  CircleThickening.vrm_lt_two_pi_div_three hr0 hr

/-- The circle thickening at `2π/3` is homotopy equivalent to `S³`, the consequence of
Proposition 30 in Section 5 of arXiv:1907.06276 cited in Section 8 of arXiv:2106.14677. -/
theorem nonempty_circleCriticalHomotopyEquiv :
    Nonempty (ContinuousMap.HomotopyEquiv
      (MetricThickening (Rips.GeoSphere 1) (2 * Real.pi / 3)) (Examples.Sphere 3)) :=
  CircleThickening.vrm_two_pi_div_three

end TopComb.MetricThickening
