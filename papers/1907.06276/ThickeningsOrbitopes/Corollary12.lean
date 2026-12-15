module

public import TopComb.MetricThickening.Circle.FaceDiameter
public import ThickeningsOrbitopes.Faces
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Faces of `B_2` and `B_4` are simplices of small diameter (Corollary 12 for `k ≤ 2`)

Corollary 12 of arXiv:1907.06276 (cited there from Sinn and Vinzant) states that every face of
`B_{2k}` is a simplex whose vertex set `Z ⊆ S¹` has diameter at most `2π(k − 1)/(2k − 1)` on the
circle. For `k ≤ 2` it follows from Theorem 11: every proper face of `B_{2k}` is
`conv(sm_{2k}(Z))` for a finite set `Z` of angles whose moment points are affinely independent
(`AffineIndepOn ℝ (symTrigMoment k) Z`) and whose points `circlePoint '' Z` of the geodesic circle
have diameter at most `2π(k − 1)/(2k − 1)` (`corollary_12_one`, `corollary_12_two`,
`corollary_12_le_two`).

A point of `B_{2k}` lies on the boundary exactly when it lies in a proper face
(`mem_frontier_orbitope_iff`), and the moment points `sm_{2k}(t)` are extreme points of `B_{2k}`
for `k ∈ {1, 2}` (`symTrigMoment_mem_extremePoints`).

The proofs are in the library module `TopComb.MetricThickening.Circle.FaceDiameter` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.angle_eq_of_symTrigMoment_eq]
alias angle_eq_of_symTrigMoment_eq := TopComb.CircleThickening.angle_eq_of_symTrigMoment_eq

@[inherit_doc TopComb.CircleThickening.cos_two_pi_div_three]
alias cos_two_pi_div_three := TopComb.CircleThickening.cos_two_pi_div_three

@[inherit_doc TopComb.CircleThickening.dist_circlePoint_le_of_cos]
alias dist_circlePoint_le_of_cos := TopComb.CircleThickening.dist_circlePoint_le_of_cos

@[inherit_doc TopComb.CircleThickening.diam_circlePoint_le_of_cos]
alias diam_circlePoint_le_of_cos := TopComb.CircleThickening.diam_circlePoint_le_of_cos

@[inherit_doc TopComb.CircleThickening.neg_half_le_cos_of_cos_three_mul_eq_one]
alias neg_half_le_cos_of_cos_three_mul_eq_one :=
  TopComb.CircleThickening.neg_half_le_cos_of_cos_three_mul_eq_one

@[inherit_doc TopComb.CircleThickening.affineIndepOn_symTrigMoment_pair]
alias affineIndepOn_symTrigMoment_pair := TopComb.CircleThickening.affineIndepOn_symTrigMoment_pair

@[inherit_doc TopComb.CircleThickening.affineIndepOn_symTrigMoment_triangle]
alias affineIndepOn_symTrigMoment_triangle :=
  TopComb.CircleThickening.affineIndepOn_symTrigMoment_triangle

@[inherit_doc TopComb.CircleThickening.symTrigMoment_mem_extremePoints]
alias symTrigMoment_mem_extremePoints := TopComb.CircleThickening.symTrigMoment_mem_extremePoints

@[inherit_doc TopComb.CircleThickening.exists_vertices_properFace_two]
alias corollary_12_two := TopComb.CircleThickening.exists_vertices_properFace_two

@[inherit_doc TopComb.CircleThickening.exists_vertices_properFace_one]
alias corollary_12_one := TopComb.CircleThickening.exists_vertices_properFace_one

@[inherit_doc TopComb.CircleThickening.exists_vertices_properFace_le_two]
alias corollary_12_le_two := TopComb.CircleThickening.exists_vertices_properFace_le_two

@[inherit_doc TopComb.CircleThickening.mem_convexHull_rakedPoly_max]
alias mem_convexHull_rakedPoly_max := TopComb.CircleThickening.mem_convexHull_rakedPoly_max

@[inherit_doc TopComb.CircleThickening.mem_frontier_orbitope_iff]
alias mem_frontier_orbitope_iff := TopComb.CircleThickening.mem_frontier_orbitope_iff

end ThickeningsOrbitopes
