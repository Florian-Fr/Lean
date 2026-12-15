module

public import TopComb.MetricThickening.Circle.FaceCone
public import ThickeningsOrbitopes.Cones
public import ThickeningsOrbitopes.Corollary12
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Cones over a short arc and over a face of `B_4` (Proposition 28)

Proposition 28 of arXiv:1907.06276: for points `t_1, …, t_n` of an arc `[t_1, t_n]_{S¹}` of length
at most `2π/3`, and points `s_1, …, s_m` such that `conv(sm_4({s_j}))` is a face of `B_4` and some
`s_j` lies outside `[t_1, t_n]_{S¹}`, the cones over `sm_4({s_j})` and over `sm_4({t_i})` meet in
the cone over `sm_4({s_j} ∩ {t_i})` (`ThickeningsOrbitopes.proposition_28`).

As in the paper, the proof goes through the face types of Theorem 11 (`theorem_11`: a vertex, an
edge of length at most `2π/3`, a triangle) and separates the two cones by a raked polynomial of
degree at most `3` that is nonnegative at the `t_i`, nonpositive at the `s_j`, and negative at
the `s_j` that are not among the `t_i` (`hull_inter_hull_subset_of_inner`, a form of Lemma 25).
The polynomial is `(c − cos 2(x − w)) sin(v − x)` (`exists_inner_symTrigMoment_eq_dip`); for
`c = cos 2ε` it is `2 sin(w − ε − x) sin(w + ε − x) sin(v − x)`, the polynomial
`∏_l sin(v_l − x)` of the paper's proof with `v_1 = w − ε`, `v_2 = w + ε`, `v_3 = v`, and it is
written down directly instead of being obtained from Theorem 26. The paper treats the case of
disjoint sets `{s_j}`, `{t_i}` first and reduces the cases of one or two common points to it with
Corollary 29; here the common points are handled directly by the polynomial with `c = 1`,
`sin²(w − x) sin(v − x)` up to the factor `2`, which vanishes at them.

The proofs are in the library module `TopComb.MetricThickening.Circle.FaceCone` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.hull_inter_hull_subset_of_inner]
alias hull_inter_hull_subset_of_inner := TopComb.CircleThickening.hull_inter_hull_subset_of_inner

@[inherit_doc TopComb.CircleThickening.exists_inner_symTrigMoment_eq_dip]
alias exists_inner_symTrigMoment_eq_dip :=
  TopComb.CircleThickening.exists_inner_symTrigMoment_eq_dip

@[inherit_doc TopComb.CircleThickening.cos_two_mul_lt_one_of_sin_ne_zero]
alias cos_two_mul_lt_one_of_sin_ne_zero :=
  TopComb.CircleThickening.cos_two_mul_lt_one_of_sin_ne_zero

@[inherit_doc TopComb.CircleThickening.sin_ne_zero_of_ne_zero_of_abs_lt]
alias sin_ne_zero_of_ne_zero_of_abs_lt := TopComb.CircleThickening.sin_ne_zero_of_ne_zero_of_abs_lt

@[inherit_doc TopComb.CircleThickening.exists_lt_one_forall_lt_of_finite]
alias exists_lt_one_forall_lt_of_finite :=
  TopComb.CircleThickening.exists_lt_one_forall_lt_of_finite

@[inherit_doc TopComb.CircleThickening.exists_sin_pos_neg_of_lt]
alias exists_sin_pos_neg_of_lt := TopComb.CircleThickening.exists_sin_pos_neg_of_lt

@[inherit_doc TopComb.CircleThickening.IsConeSepVector, reducible]
alias IsConeSepVector := TopComb.CircleThickening.IsConeSepVector

@[inherit_doc TopComb.CircleThickening.hull_inter_eq_of_isConeSepVector]
alias hull_inter_eq_of_isConeSepVector := TopComb.CircleThickening.hull_inter_eq_of_isConeSepVector

@[inherit_doc TopComb.CircleThickening.exists_isConeSepVector_far]
alias exists_isConeSepVector_far := TopComb.CircleThickening.exists_isConeSepVector_far

@[inherit_doc TopComb.CircleThickening.exists_isConeSepVector_dip]
alias exists_isConeSepVector_dip := TopComb.CircleThickening.exists_isConeSepVector_dip

@[inherit_doc TopComb.CircleThickening.exists_isConeSepVector_two]
alias exists_isConeSepVector_two := TopComb.CircleThickening.exists_isConeSepVector_two

@[inherit_doc TopComb.CircleThickening.exists_isConeSepVector_edge]
alias exists_isConeSepVector_edge := TopComb.CircleThickening.exists_isConeSepVector_edge

@[inherit_doc TopComb.CircleThickening.exists_isConeSepVector_triangle]
alias exists_isConeSepVector_triangle := TopComb.CircleThickening.exists_isConeSepVector_triangle

@[inherit_doc TopComb.CircleThickening.symTrigMoment_mem_of_mem_convexHull]
alias symTrigMoment_mem_of_mem_convexHull :=
  TopComb.CircleThickening.symTrigMoment_mem_of_mem_convexHull

@[inherit_doc TopComb.CircleThickening.convexHull_image_symTrigMoment_ne_orbitope]
alias convexHull_image_symTrigMoment_ne_orbitope :=
  TopComb.CircleThickening.convexHull_image_symTrigMoment_ne_orbitope

@[inherit_doc TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc]
alias proposition_28 := TopComb.CircleThickening.cone_inter_eq_common_vertices_of_arc

end ThickeningsOrbitopes
