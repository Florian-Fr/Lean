module

public import TopComb.MetricThickening.Circle.CircleDiameter
public import ThickeningsOrbitopes.CircleCase
public import ThickeningsOrbitopes.Conjectures
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Conjecture 22 for `k = 1` and `r < 2π/3`

The remark after Theorem 23 of arXiv:1907.06276: Conjecture 22 holds for `k = 1`
(`conjecture22_one`). For `μ ∈ VR^m(S¹; r)` with `r < 2π/3` the support of `μ` lies on an arc
`[m, M]` of length at most `D = diam(supp μ)`, because three points of pairwise distance `< 2π/3`
cannot surround the circle (`abs_sub_le_of_dist_le`); the barycenter `sm_2(μ)` of the support
then points in a direction `φ ∈ [m, M]` (`exists_angle_of_barycenter`), so its radial projection
`p(sm_2(μ))`, the only point of the support of `ι(p(sm_2(μ)))`, has distance at most `D` from
every point of the support of `μ`.

The proofs are in the library module `TopComb.MetricThickening.Circle.CircleDiameter` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.circlePoint_sub_int_mul_two_pi]
alias circlePoint_sub_int_mul_two_pi := TopComb.CircleThickening.circlePoint_sub_int_mul_two_pi

@[inherit_doc TopComb.CircleThickening.exists_circlePoint_mem_Ioc]
alias exists_circlePoint_mem_Ioc := TopComb.CircleThickening.exists_circlePoint_mem_Ioc

@[inherit_doc TopComb.CircleThickening.dist_circlePoint]
alias dist_circlePoint := TopComb.CircleThickening.dist_circlePoint

@[inherit_doc TopComb.CircleThickening.dist_circlePoint_of_abs_le]
alias dist_circlePoint_of_abs_le := TopComb.CircleThickening.dist_circlePoint_of_abs_le

@[inherit_doc TopComb.CircleThickening.dist_circlePoint_of_pi_le]
alias dist_circlePoint_of_pi_le := TopComb.CircleThickening.dist_circlePoint_of_pi_le

@[inherit_doc TopComb.CircleThickening.abs_sub_le_of_dist_le]
alias abs_sub_le_of_dist_le := TopComb.CircleThickening.abs_sub_le_of_dist_le

@[inherit_doc TopComb.CircleThickening.exists_angle_of_barycenter]
alias exists_angle_of_barycenter := TopComb.CircleThickening.exists_angle_of_barycenter

@[inherit_doc TopComb.CircleThickening.radialProj_one]
alias radialProj_one := TopComb.CircleThickening.radialProj_one

@[inherit_doc TopComb.CircleThickening.dist_radialProj_le]
alias dist_radialProj_le := TopComb.CircleThickening.dist_radialProj_le

@[inherit_doc TopComb.CircleThickening.diameterConditionAt_one]
alias conjecture22At_one := TopComb.CircleThickening.diameterConditionAt_one

@[inherit_doc TopComb.CircleThickening.diameterCondition_one]
alias conjecture22_one := TopComb.CircleThickening.diameterCondition_one

end ThickeningsOrbitopes
