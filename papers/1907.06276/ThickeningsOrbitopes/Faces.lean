module

public import TopComb.MetricThickening.Circle.Faces
public import ThickeningsOrbitopes.Orbitope
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The faces of the Barvinok–Novik orbitopes `B_2` and `B_4` (Theorem 11)

Theorem 11 of arXiv:1907.06276, cited there from Barvinok–Novik and Smilansky: the proper faces
of `B_4 = conv(sm_4(S¹))` are the vertices `sm_4(t)`, the edges `conv(sm_4({t, t + d}))` with
`0 < d ≤ 2π/3`, and the triangles `conv(sm_4({t, t + 2π/3, t + 4π/3}))` (`theorem_11`). The
proper faces of the disk `B_2` are its boundary points `sm_2(t)` (`isProperFace_orbitope_one_iff`).

The listed sets are faces because they are exposed by explicit raked polynomials
(`isProperFace_of_rakedPoly_max`): `cos(τ − t)` for a vertex, `cos 3(τ − t)` for a triangle, and
`3(4u² − 1) cos(τ − s) − cos 3(τ − s)` with `s = t + d/2`, `u = cos(d/2)`, for an edge with
`d < 2π/3`; an edge with `d = 2π/3` is a face of a triangle. Conversely, a proper face is the
convex hull of the moment points it contains, and any three of these are maxima of one raked
polynomial with positive maximum, which `cubicTrig_max_pair` describes.

The proofs are in the library module `TopComb.MetricThickening.Circle.Faces` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.isProperFace_of_rakedPoly_max]
alias isProperFace_of_rakedPoly_max := TopComb.CircleThickening.isProperFace_of_rakedPoly_max

@[inherit_doc TopComb.CircleThickening.rotEvenCoeff, reducible]
alias rotEvenCoeff := TopComb.CircleThickening.rotEvenCoeff

@[inherit_doc TopComb.CircleThickening.rakedPoly_rotEvenCoeff]
alias rakedPoly_rotEvenCoeff := TopComb.CircleThickening.rakedPoly_rotEvenCoeff

@[inherit_doc TopComb.CircleThickening.rotCoeffOne, reducible]
alias rotCoeffOne := TopComb.CircleThickening.rotCoeffOne

@[inherit_doc TopComb.CircleThickening.rakedPoly_rotCoeffOne]
alias rakedPoly_rotCoeffOne := TopComb.CircleThickening.rakedPoly_rotCoeffOne

@[inherit_doc TopComb.CircleThickening.cos_sub_eq_one_iff_angle]
alias cos_sub_eq_one_iff_angle := TopComb.CircleThickening.cos_sub_eq_one_iff_angle

@[inherit_doc TopComb.CircleThickening.image_cos_sub_eq_one]
alias image_cos_sub_eq_one := TopComb.CircleThickening.image_cos_sub_eq_one

@[inherit_doc TopComb.CircleThickening.isProperFace_vertex_two]
alias isProperFace_vertex_two := TopComb.CircleThickening.isProperFace_vertex_two

@[inherit_doc TopComb.CircleThickening.image_cos_three_eq_one]
alias image_cos_three_eq_one := TopComb.CircleThickening.image_cos_three_eq_one

@[inherit_doc TopComb.CircleThickening.isProperFace_triangle_two]
alias isProperFace_triangle_two := TopComb.CircleThickening.isProperFace_triangle_two

@[inherit_doc TopComb.CircleThickening.edge_cubic_identity]
alias edge_cubic_identity := TopComb.CircleThickening.edge_cubic_identity

@[inherit_doc TopComb.CircleThickening.isProperFace_edge_two_of_lt]
alias isProperFace_edge_two_of_lt := TopComb.CircleThickening.isProperFace_edge_two_of_lt

@[inherit_doc TopComb.CircleThickening.isExtreme_triangle_edge_two]
alias isExtreme_triangle_edge_two := TopComb.CircleThickening.isExtreme_triangle_edge_two

@[inherit_doc TopComb.CircleThickening.isProperFace_edge_two]
alias isProperFace_edge_two := TopComb.CircleThickening.isProperFace_edge_two

@[inherit_doc TopComb.CircleThickening.coe_add_toReal_sub]
alias coe_add_toReal_sub := TopComb.CircleThickening.coe_add_toReal_sub

@[inherit_doc TopComb.CircleThickening.isProperFace_orbitope_two_iff]
alias theorem_11 := TopComb.CircleThickening.isProperFace_orbitope_two_iff

@[inherit_doc TopComb.CircleThickening.isProperFace_vertex_one]
alias isProperFace_vertex_one := TopComb.CircleThickening.isProperFace_vertex_one

@[inherit_doc TopComb.CircleThickening.isProperFace_orbitope_one_iff]
alias isProperFace_orbitope_one_iff := TopComb.CircleThickening.isProperFace_orbitope_one_iff

end ThickeningsOrbitopes
