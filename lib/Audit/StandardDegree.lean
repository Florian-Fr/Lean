import TopComb.MassPartition.MomentCurve.StandardDegree

/-! # Axiom audit of the library: the degree of the restricted test map of the standard
configuration

Prints the main results of `Index/OrientationCalculus.lean`, `Index/BallSphereCharts.lean`,
`MassPartition/MomentCurve/Standard.lean` and `MassPartition/MomentCurve/StandardDegree.lean`
(arXiv:1502.02975, Lemma 5.6) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/StandardDegree.lean`. The file imports only the module
of the results it checks, not the root `TopComb`. -/

-- The local degree of `T ∘ f` for a homeomorphism `T`.
#check TopComb.OrientationCalculus.localDegree_comp_homeomorph

/-- info: 'TopComb.OrientationCalculus.localDegree_comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCalculus.localDegree_comp_homeomorph

-- The local degree of a homeomorphism is `±1`.
#check TopComb.OrientationCalculus.localDegree_homeomorph_eq_one_or

/-- info: 'TopComb.OrientationCalculus.localDegree_homeomorph_eq_one_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCalculus.localDegree_homeomorph_eq_one_or

-- Pulling back along a linear equivalence of negative determinant reverses an orientation.
#check TopComb.OrientationCalculus.comap_continuousLinearEquiv_of_det_neg

/-- info: 'TopComb.OrientationCalculus.comap_continuousLinearEquiv_of_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrientationCalculus.comap_continuousLinearEquiv_of_det_neg

-- `(x, q) ↦ (x, −q)` reverses every orientation of `ℝⁿ⁺¹ × Sⁿ`.
#check TopComb.BallSphereDegree.comap_reflBS

/-- info: 'TopComb.BallSphereDegree.comap_reflBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallSphereDegree.comap_reflBS

-- The hemisphere charts at `q₀ = 0` induce opposite orientations.
#check TopComb.BallSphereDegree.comap_hemi_neg

/-- info: 'TopComb.BallSphereDegree.comap_hemi_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallSphereDegree.comap_hemi_neg

-- The test map of the standard configuration is the reference map after a change of coordinates.
#check TopComb.MassPartition.testMap_stdMass

/-- info: 'TopComb.MassPartition.testMap_stdMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.testMap_stdMass

-- No zeros on the boundary of `B^d × S^{d−1}` or at `q₀ = 0`.
#check TopComb.MassPartition.stdVal_ne_zero

/-- info: 'TopComb.MassPartition.stdVal_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.stdVal_ne_zero

-- The local degree on the interior is `ρ B − ρ (−1)ⁿ B`.
#check TopComb.MassPartition.localDegree_stdMapModel

/-- info: 'TopComb.MassPartition.localDegree_stdMapModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.localDegree_stdMapModel

-- The degree of the restricted test map (Lemma 5.6 of arXiv:1502.02975, in general form).
#check TopComb.MassPartition.degree_restrictedTestMap

/-- info: 'TopComb.MassPartition.degree_restrictedTestMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.degree_restrictedTestMap

#check TopComb.MassPartition.degree_restrictedTestMap_two_pow_add_one

/--
info: 'TopComb.MassPartition.degree_restrictedTestMap_two_pow_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.degree_restrictedTestMap_two_pow_add_one
