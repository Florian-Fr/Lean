module

public import TopComb.MetricThickening.CriticalSphere.Circle
public import MetricReconstruction.Spheres

@[expose] public section

/-!
# Proposition 5.3 of arXiv:1706.04876 for the circle

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/Circle.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The inner product of two points of the unit sphere is the cosine of their angular
distance. -/
alias inner_eq_cos_dist := TopComb.CriticalSphere.inner_eq_cos_dist
alias cos_le_inner_of_dist_le := TopComb.CriticalSphere.cos_le_inner_of_dist_le
alias dist_le_of_cos_le_inner := TopComb.CriticalSphere.dist_le_of_cos_le_inner
alias cos_le_inner_sphereMean := TopComb.CriticalSphere.cos_le_inner_sphereMean
/-- A law on the sphere whose support lies within angle `h < π/2` of a point has a nonzero
mean. -/
alias sphereMean_ne_zero_of_cap := TopComb.CriticalSphere.sphereMean_ne_zero_of_cap
/-- If the support of a law on the sphere lies within angle `h < π/2` of `u`, then so does the
radial projection of its mean. -/
alias dist_center_normalize_sphereMean_le :=
  TopComb.CriticalSphere.dist_center_normalize_sphereMean_le
/-- If the support of a law on the sphere lies within angle `h < π/2` of a point, then the radial
projection of its mean is within angle `2h` of every support point. -/
alias dist_normalize_sphereMean_le_of_cap :=
  TopComb.CriticalSphere.dist_normalize_sphereMean_le_of_cap
/-- Two unit vectors whose inner product is not `±1` are linearly independent. -/
alias linearIndependent_pair_of_abs_inner_lt :=
  TopComb.CriticalSphere.linearIndependent_pair_of_abs_inner_lt
/-- In a plane, the Gram determinant of three unit vectors vanishes:
`p² + q² − 2cpq = 1 − c²` for `c = ⟨x, y⟩`, `p = ⟨x, z⟩`, `q = ⟨y, z⟩`. -/
alias gram_eq_of_finrank_eq_two := TopComb.CriticalSphere.gram_eq_of_finrank_eq_two
/-- The arithmetic behind the arc argument: if `p, q ≥ c ≥ −1/2` satisfy the planar Gram
relation, then `p + q ≥ 1 + c`, unless `p = q = −1/2`. -/
alias add_le_add_of_gram := TopComb.CriticalSphere.add_le_add_of_gram
alias cos_two_pi_div_three := TopComb.CriticalSphere.cos_two_pi_div_three
alias dist_eq_two_pi_div_three_iff := TopComb.CriticalSphere.dist_eq_two_pi_div_three_iff
alias neg_half_le_inner_of_dist_le := TopComb.CriticalSphere.neg_half_le_inner_of_dist_le
/-- The vertices of a regular triangle on the sphere sum to zero. -/
alias add_add_eq_zero_of_dist_eq := TopComb.CriticalSphere.add_add_eq_zero_of_dist_eq
/-- On the circle, a point within angle `2π/3` of the three vertices of a regular triangle is one
of them. -/
alias eq_of_dist_le_of_regular := TopComb.CriticalSphere.eq_of_dist_le_of_regular
/-- A regular triangle inscribed in the unit circle (a regular `2`-simplex inscribed in `S¹`):
three points at mutual angle `2π/3`. -/
@[reducible] alias IsRegularTriangle := TopComb.CriticalSphere.IsRegularTriangle
alias isRegularTriangle_iff := TopComb.CriticalSphere.isRegularTriangle_iff
/-- On the circle, a set of diameter at most `2π/3` that contains a regular triangle is that
triangle. -/
alias eq_of_isRegularTriangle_subset := TopComb.CriticalSphere.eq_of_isRegularTriangle_subset
/-- A set within angle `h < π/2` of a point contains no regular triangle. -/
alias not_isRegularTriangle_of_cap := TopComb.CriticalSphere.not_isRegularTriangle_of_cap
/-- On the circle, a finite set of diameter at most `ρ ≤ 2π/3` containing no regular triangle
lies within angle `ρ/2` of some point: the midpoint of the arc between two points at maximal
distance. -/
alias exists_cap := TopComb.CriticalSphere.exists_cap
/-- On the circle, a law whose support has diameter at most `ρ ≤ 2π/3` and contains no regular
triangle has a nonzero mean. -/
alias sphereMean_ne_zero_of_circle := TopComb.CriticalSphere.sphereMean_ne_zero_of_circle
/-- On the circle, if the support of a law has diameter at most `ρ ≤ 2π/3` and contains no
regular triangle, then the radial projection of its mean is within angle `ρ` of every support
point, and the support together with this point contains no regular triangle. -/
alias dist_normalize_sphereMean_le_of_circle :=
  TopComb.CriticalSphere.dist_normalize_sphereMean_le_of_circle
alias continuous_sphereMean_complexThickening :=
  TopComb.CriticalSphere.continuous_sphereMean_complexThickening
/-- The map `πf : K^m → S`, `μ ↦ f(μ)/‖f(μ)‖`, when the mean of every law of `K^m` is
nonzero. -/
@[reducible] alias sphereProjectionOfNeZero := TopComb.CriticalSphere.sphereProjectionOfNeZero
/-- `πf` is a homotopy equivalence with homotopy inverse the Dirac embedding, when the mean of
every law `μ` of `K^m` is nonzero and the support of `μ` together with `πf(μ)` is a simplex. -/
@[reducible] alias sphereHomotopyEquivOfNeZero := TopComb.CriticalSphere.sphereHomotopyEquivOfNeZero
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle and `0 < r < 2π/3`, convention `≤`:
the map `πf : VR^m_≤(S¹; r) → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
alias proposition_5_3_circle_le := TopComb.CriticalSphere.proposition_5_3_circle_le
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle and `0 < r ≤ 2π/3`, convention `<`:
the map `πf : VR^m_<(S¹; r) → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. For `r = 2π/3` this is the second clause of the proposition. -/
alias proposition_5_3_circle_lt := TopComb.CriticalSphere.proposition_5_3_circle_lt
/-- The set `W` of Section 5 of arXiv:1706.04876 for the circle: the laws of
`VR^m_≤(S¹; 2π/3)` whose support is a regular triangle, that is, the interior points of the
regular triangles inscribed in `S¹`. -/
@[reducible] alias circleW := TopComb.CriticalSphere.circleW
/-- The faces of `VR_≤(S¹; 2π/3)` that contain no regular triangle. -/
@[reducible] alias vietorisRipsLeNoTriangle := TopComb.CriticalSphere.vietorisRipsLeNoTriangle
/-- `VR^m_≤(S¹; 2π/3) ∖ W` is the thickening of the faces containing no regular triangle. -/
@[reducible] alias noTriangleHomeomorph := TopComb.CriticalSphere.noTriangleHomeomorph
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle, third clause: the map
`πf : VR^m_≤(S¹; 2π/3) ∖ W → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
alias proposition_5_3_circle_critical := TopComb.CriticalSphere.proposition_5_3_circle_critical
alias two_mul_arcsin_sqrt_three := TopComb.CriticalSphere.two_mul_arcsin_sqrt_three
alias sqrt_three_le_two := TopComb.CriticalSphere.sqrt_three_le_two
/-- For `0 < c < √3`, the geodesic scale `2 arcsin(c/2)` lies in `(0, 2π/3)`. -/
alias arcsin_scale_mem_circle := TopComb.CriticalSphere.arcsin_scale_mem_circle
/-- For `0 < c ≤ √3`, the geodesic scale `2 arcsin(c/2)` lies in `(0, 2π/3]`. -/
alias arcsin_scale_mem_circle' := TopComb.CriticalSphere.arcsin_scale_mem_circle'
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric and
`0 < c < √3`, convention `≤`: the map `πf : VR^m_≤(S¹; c) → S¹` is a homotopy equivalence, with
homotopy inverse the Dirac embedding. -/
alias proposition_5_3_circle_chordal_le := TopComb.CriticalSphere.proposition_5_3_circle_chordal_le
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric and
`0 < c ≤ √3`, convention `<`: the map `πf : VR^m_<(S¹; c) → S¹` is a homotopy equivalence, with
homotopy inverse the Dirac embedding. For `c = √3` this is the second clause of the
proposition. -/
alias proposition_5_3_circle_chordal_lt := TopComb.CriticalSphere.proposition_5_3_circle_chordal_lt
/-- A face of `VR_≤(S¹; √3)` for the chordal metric is a face of `VR_≤(S¹; 2π/3)` for the
geodesic metric. -/
alias image_ofSphere_mem_vietorisRipsLe_sqrt_three :=
  TopComb.CriticalSphere.image_ofSphere_mem_vietorisRipsLe_sqrt_three
/-- A face of `VR_≤(S¹; 2π/3)` for the geodesic metric is a face of `VR_≤(S¹; √3)` for the
chordal metric. -/
alias image_toSphere_mem_vietorisRipsLe_two_pi_div_three :=
  TopComb.CriticalSphere.image_toSphere_mem_vietorisRipsLe_two_pi_div_three
/-- The set `W` for the circle with the chordal metric: the laws of `VR^m_≤(S¹; √3)` whose
support is a regular triangle. -/
@[reducible] alias circleWChordal := TopComb.CriticalSphere.circleWChordal
/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric, third
clause: the map `πf : VR^m_≤(S¹; √3) ∖ W → S¹` is a homotopy equivalence, with homotopy inverse
the Dirac embedding. -/
alias proposition_5_3_circle_chordal_critical :=
  TopComb.CriticalSphere.proposition_5_3_circle_chordal_critical

end MetricReconstruction
