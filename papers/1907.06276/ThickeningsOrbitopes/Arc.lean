module

public import TopComb.MetricThickening.Circle.Arc
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Open arcs of the circle

Points of the circle `S¹ = ℝ/2πℤ` are given by real representatives; two reals are the same
point when their images in `Real.Angle` agree. The open counterclockwise arc `(a, b)_{S¹}` of
arXiv:1907.06276 is `openArc a b`: the points `a + s` (mod `2π`) with `0 < s < ℓ`, where
`ℓ = arcLength a b ∈ (0, 2π]` is the counterclockwise length from `a` to `b` (for `a = b` mod `2π`
this is the circle without `a`). Membership does not depend on the representatives of `a`, `b` and
of the point.

## Main results

* `ThickeningsOrbitopes.mem_openArc_add_pi_iff`: `t ∈ (a + π, a)_{S¹}` if and only if
  `sin (t − a) < 0`.
* `ThickeningsOrbitopes.mem_openArc_iff`: `(a, b)_{S¹}` is the image of the real interval
  `(a, a + arcLength a b)`.
* `ThickeningsOrbitopes.mem_openArc_iff_of_lt`: for `a < b ≤ a + 2π` the arc `(a, b)_{S¹}`
  consists of the points with a representative in the real interval `(a, b)`.

The proofs are in the library module `TopComb.MetricThickening.Circle.Arc` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.arcLength, reducible]
alias arcLength := TopComb.CircleThickening.arcLength

@[inherit_doc TopComb.CircleThickening.openArc, reducible]
alias openArc := TopComb.CircleThickening.openArc

@[inherit_doc TopComb.CircleThickening.arcLength_of_lt]
alias arcLength_of_lt := TopComb.CircleThickening.arcLength_of_lt

@[inherit_doc TopComb.CircleThickening.arcLength_of_le]
alias arcLength_of_le := TopComb.CircleThickening.arcLength_of_le

@[inherit_doc TopComb.CircleThickening.arcLength_add_pi_self]
alias arcLength_add_pi_self := TopComb.CircleThickening.arcLength_add_pi_self

@[inherit_doc TopComb.CircleThickening.sin_eq_of_coe_eq]
alias sin_eq_of_coe_eq := TopComb.CircleThickening.sin_eq_of_coe_eq

@[inherit_doc TopComb.CircleThickening.mem_openArc_add_pi_iff]
alias mem_openArc_add_pi_iff := TopComb.CircleThickening.mem_openArc_add_pi_iff

@[inherit_doc TopComb.CircleThickening.mem_openArc_iff]
alias mem_openArc_iff := TopComb.CircleThickening.mem_openArc_iff

@[inherit_doc TopComb.CircleThickening.mem_openArc_iff_of_lt]
alias mem_openArc_iff_of_lt := TopComb.CircleThickening.mem_openArc_iff_of_lt

end ThickeningsOrbitopes
