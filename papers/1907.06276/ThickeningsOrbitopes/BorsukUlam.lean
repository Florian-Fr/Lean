module

public import TopComb.MetricThickening.Circle.OddMaps
public import ThickeningsOrbitopes.Defs
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Borsuk–Ulam theorems with zeros in convex hulls of small sets (Section 3)

Theorems 1, 2 and 3 of arXiv:1907.06276: an odd continuous map `S¹ → ℝ^{2k+1}`,
`S^{2n−1} → ℝ^{2kn+2n−1}` or `Sⁿ → ℝⁿ⁺²` has the origin in the convex hull of the image of a set
of diameter at most `2πk/(2k+1)`, `2πk/(2k+1)` or `r_n` (`theorem_1`, `theorem_2`, `theorem_3`);
the reformulation of Theorem 1 for arbitrary continuous maps (`theorem_1_sym`); the remark on maps
from `S^{2n}` (`theorem_2_even`); and the sharpness of Theorems 1 and 3 (`theorem_1_sharp`,
`theorem_1_sharp_even`, `theorem_3_sharp`, `theorem_3_sharp_succ`).

Spheres are geodesic spheres `TopComb.Rips.GeoSphere n` (the unit sphere of `ℝⁿ⁺¹` with the angle
metric, so great circles have length `2π`), diameters are `Metric.diam`, and the sets `X` are
finite. The proofs use the coindex of Vietoris–Rips complexes in place of their homotopy types:
for every scale `r` above the bound the antipodal action on `VR(Sⁿ; r)` has the required coindex
(`TopComb.Rips.cnk_circle_odd_le` of arXiv:2301.00246 for Theorem 1,
`TopComb.Rips.cnk_sphere_odd_le` from orthogonal circle samples for Theorem 2,
`TopComb.Rips.cnk_succ_succ_eq_simplexAngle` for Theorem 3), Borsuk–Ulam gives a zero of the
affine extension of `f`, and compactness passes to the bound itself
(`TopComb.Rips.exists_finset_diam_le_of_cnk_le`).

The proofs are in the library module `TopComb.MetricThickening.Circle.OddMaps` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.two_pi_mul_div_lt_pi]
alias two_pi_mul_div_lt_pi := TopComb.CircleThickening.two_pi_mul_div_lt_pi

@[inherit_doc TopComb.CircleThickening.two_pi_mul_div_nonneg]
alias two_pi_mul_div_nonneg := TopComb.CircleThickening.two_pi_mul_div_nonneg

@[inherit_doc TopComb.CircleThickening.dist_le_diam_geoSphere]
alias dist_le_diam_geoSphere := TopComb.CircleThickening.dist_le_diam_geoSphere

@[inherit_doc TopComb.CircleThickening.exists_small_zero_hull_circle]
alias theorem_1 := TopComb.CircleThickening.exists_small_zero_hull_circle

@[inherit_doc TopComb.CircleThickening.exists_small_antipodal_balance_circle]
alias theorem_1_sym := TopComb.CircleThickening.exists_small_antipodal_balance_circle

@[inherit_doc TopComb.CircleThickening.exists_small_zero_hull_odd_sphere]
alias theorem_2 := TopComb.CircleThickening.exists_small_zero_hull_odd_sphere

@[inherit_doc TopComb.CircleThickening.exists_odd_isometry_geoSphere]
alias exists_odd_isometry_geoSphere := TopComb.CircleThickening.exists_odd_isometry_geoSphere

@[inherit_doc TopComb.CircleThickening.exists_small_zero_hull_even_sphere]
alias theorem_2_even := TopComb.CircleThickening.exists_small_zero_hull_even_sphere

@[inherit_doc TopComb.CircleThickening.exists_zero_hull_at_simplex_angle]
alias theorem_3 := TopComb.CircleThickening.exists_zero_hull_at_simplex_angle

@[inherit_doc TopComb.CircleThickening.zero_notMem_convexHull_inclusion]
alias zero_notMem_convexHull_inclusion := TopComb.CircleThickening.zero_notMem_convexHull_inclusion

@[inherit_doc TopComb.CircleThickening.inclusion_avoids_zero_below_simplex_angle]
alias theorem_3_sharp := TopComb.CircleThickening.inclusion_avoids_zero_below_simplex_angle

@[inherit_doc TopComb.CircleThickening.zero_notMem_convexHull_image_of_injective]
alias zero_notMem_convexHull_image_of_injective :=
  TopComb.CircleThickening.zero_notMem_convexHull_image_of_injective

@[inherit_doc TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_simplex_angle]
alias theorem_3_sharp_succ :=
  TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_simplex_angle

@[inherit_doc TopComb.CircleThickening.symMomentGeo, reducible]
alias symMomentGeo := TopComb.CircleThickening.symMomentGeo

@[inherit_doc TopComb.CircleThickening.symMomentGeo_circlePoint]
alias symMomentGeo_circlePoint := TopComb.CircleThickening.symMomentGeo_circlePoint

@[inherit_doc TopComb.CircleThickening.symMomentGeo_neg]
alias symMomentGeo_neg := TopComb.CircleThickening.symMomentGeo_neg

@[inherit_doc TopComb.CircleThickening.zero_notMem_convexHull_symMomentGeo]
alias zero_notMem_convexHull_symMomentGeo :=
  TopComb.CircleThickening.zero_notMem_convexHull_symMomentGeo

@[inherit_doc TopComb.CircleThickening.symMomentGeo_avoids_zero_below_critical_scale]
alias theorem_1_sharp_even := TopComb.CircleThickening.symMomentGeo_avoids_zero_below_critical_scale

@[inherit_doc TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_circle_scale]
alias theorem_1_sharp := TopComb.CircleThickening.exists_odd_map_avoiding_zero_below_circle_scale

end ThickeningsOrbitopes
