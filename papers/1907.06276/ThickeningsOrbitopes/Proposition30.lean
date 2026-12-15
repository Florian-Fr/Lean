module

public import TopComb.MetricThickening.Circle.CriticalScale
public import ThickeningsOrbitopes.CaseTwo
public import ThickeningsOrbitopes.CircleConjecture
public import ThickeningsOrbitopes.Proposition28
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Proposition 30 and `VR^m(S¹; 2π/3) ≃ S³`

Proposition 30 of arXiv:1907.06276: Conjecture 22 holds for `k = 2` at `r = 2π/3`. For
`μ ∈ VR^m(S¹; 2π/3)` and the law `ν` of `ι(p(sm_4(μ)))` (any law `ν` with
`sm_4(ν) = p(sm_4(μ))`), `diam(supp μ ∪ supp ν) = diam(supp μ)` (`proposition_30` in the
relational form `Conjecture22At 2 (2π/3)`, `proposition_30_iota` with `ι`).

As in the paper there are two cases.

* The support of `μ` is the vertex set of an equilateral triangle (`arc_or_triangle_of_dist_le`).
  Then `sm_4(μ)` lies on a triangle face of `B_4`, so `p(sm_4(μ)) = sm_4(μ)` and `ν = μ`.
* The support of `μ` lies on an arc `[c, d]` of length at most `2π/3`. Let `F = conv(sm_4(Z))` be
  a proper face of `B_4` containing `x = p(sm_4(μ))` (Corollary 12); the support of `ν` consists
  of points of `Z`. If `Z` lies on the arc, so does the support of `ν`, and the diameter does not
  grow. Otherwise Proposition 28 puts `x` into the cone over the moment points of the support of
  `μ` that lie in `Z`; since `x` is a boundary point, it is a convex combination of them
  (`mem_convexHull_of_mem_hull_of_mem_frontier`), so `ν` is supported in the support of `μ`
  (`exists_law_of_mem_convexHull_two` and the uniqueness of the law).

With Lemma 20 for `k = 2` and Theorem 23, this gives `VR^m(S¹; 2π/3) ≃ S³`
(`vrm_two_pi_div_three`).

The proofs are in the library module `TopComb.MetricThickening.Circle.CriticalScale` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.two_pi_div_three_lt_dist_circlePoint]
alias two_pi_div_three_lt_dist_circlePoint :=
  TopComb.CircleThickening.two_pi_div_three_lt_dist_circlePoint

@[inherit_doc TopComb.CircleThickening.arc_or_triangle_of_dist_le]
alias arc_or_triangle_of_dist_le := TopComb.CircleThickening.arc_or_triangle_of_dist_le

@[inherit_doc TopComb.CircleThickening.symMomentGeo_two_injective]
alias symMomentGeo_two_injective := TopComb.CircleThickening.symMomentGeo_two_injective

@[inherit_doc TopComb.CircleThickening.exists_law_of_mem_convexHull_two]
alias exists_law_of_mem_convexHull_two := TopComb.CircleThickening.exists_law_of_mem_convexHull_two

@[inherit_doc TopComb.CircleThickening.convex_pointedCone_hull]
alias convex_pointedCone_hull := TopComb.CircleThickening.convex_pointedCone_hull

@[inherit_doc TopComb.CircleThickening.mem_convexHull_of_mem_hull_of_mem_frontier]
alias mem_convexHull_of_mem_hull_of_mem_frontier :=
  TopComb.CircleThickening.mem_convexHull_of_mem_hull_of_mem_frontier

@[inherit_doc TopComb.CircleThickening.diam_union_eq_of_arc]
alias diam_union_eq_of_arc := TopComb.CircleThickening.diam_union_eq_of_arc

@[inherit_doc TopComb.CircleThickening.diameterConditionAt_two_critical]
alias proposition_30 := TopComb.CircleThickening.diameterConditionAt_two_critical

@[inherit_doc TopComb.CircleThickening.diam_support_eq_union_iota_critical]
alias proposition_30_iota := TopComb.CircleThickening.diam_support_eq_union_iota_critical

@[inherit_doc TopComb.CircleThickening.vrm_two_pi_div_three]
alias vrm_two_pi_div_three := TopComb.CircleThickening.vrm_two_pi_div_three

end ThickeningsOrbitopes
