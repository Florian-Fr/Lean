import TopComb.GromovHausdorff.CircleOddSpheres

/-! # Axiom audit of the library: the Gromov–Hausdorff distance between the circle and odd spheres

Source: H. Adams, *Tight upper bound on d_GH(S¹, S^{2k+1}): GPT's short proof*, arXiv:2608.21587.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/CircleOddSphereDistance.lean`. The file imports only the modules of the results it checks,
not the root `TopComb`. -/

open TopComb

-- Theorem 1
#check CircleOddSpheres.abs_dist_sub_dist_le

/-- info:
  'TopComb.CircleOddSpheres.abs_dist_sub_dist_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleOddSpheres.abs_dist_sub_dist_le

-- the upper bound for the distance
#check CircleOddSpheres.two_mul_ghDist_le

/-- info:
  'TopComb.CircleOddSpheres.two_mul_ghDist_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleOddSpheres.two_mul_ghDist_le

-- Lemma 1, first part
#check Circle.abs_trigPolyDeriv_le

/-- info:
  'TopComb.Circle.abs_trigPolyDeriv_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.abs_trigPolyDeriv_le

-- Lemma 1, second part
#check Circle.cos_le_trigPoly

/-- info:
  'TopComb.Circle.cos_le_trigPoly'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Circle.cos_le_trigPoly

-- Lemma 2
#check CircleOddSpheres.sqrt_mul_sin_le_sin_mul

/-- info:
  'TopComb.CircleOddSpheres.sqrt_mul_sin_le_sin_mul'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleOddSpheres.sqrt_mul_sin_le_sin_mul

-- the curve in coordinates
#check CircleOddSpheres.momentCurve_circlePoint

/-- info:
  'TopComb.CircleOddSpheres.momentCurve_circlePoint'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CircleOddSpheres.momentCurve_circlePoint
