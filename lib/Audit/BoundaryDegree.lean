import TopComb.Index.BallSphereDegree

/-! # Axiom audit of the library: the degree on the boundary

Prints the theorem that the degree of `φ/|φ|` on the collared boundary of a compact oriented
manifold is, up to a sign depending only on the orientations, the local degree of `φ` at `0`
(the general step of arXiv:1502.02975, Lemma 5.6), with its two ingredients, and its instance for
`W = Bⁿ⁺¹ × Sⁿ` with its orientability and collar, and the sign-free form with the boundary
orientations and the sum of local indices (Lemma 2.1 of arXiv:1902.00935), and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/BoundaryDegree.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- A fundamental class of a closed connected oriented manifold is `±[B]`.
#check TopComb.BoundaryDegree.eq_zsmul_fundamentalClass_of_isFundamentalClass

/-- info: 'TopComb.BoundaryDegree.eq_zsmul_fundamentalClass_of_isFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.eq_zsmul_fundamentalClass_of_isFundamentalClass

-- `H_{m+2}(V, V ∖ {0}) → H_{m+1}(V ∖ {0}) → H_{m+1}(S(V))` carries the local orientation
-- to `±[S(V)]`.
#check TopComb.BoundaryDegree.radialδ_localOrientation

/-- info: 'TopComb.BoundaryDegree.radialδ_localOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.radialδ_localOrientation

-- The degree of `φ/|φ|` on the boundary is `±` the local degree of `φ` at `0`.
#check TopComb.BoundaryDegree.degree_boundary_eq

/-- info: 'TopComb.BoundaryDegree.degree_boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.degree_boundary_eq

-- An integral fundamental class determines an orientation.
#check TopComb.BoundaryDegree.exists_orientation_of_isFundamentalClass

/-- info: 'TopComb.BoundaryDegree.exists_orientation_of_isFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.exists_orientation_of_isFundamentalClass

-- On a compact manifold it is the fundamental class of that orientation.
#check TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq

/-- info: 'TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq

-- The boundary orientation class `∂[X, ∂X]` is a fundamental class of `∂X`.
#check TopComb.BoundaryDegree.isFundamentalClass_boundaryClass

/-- info: 'TopComb.BoundaryDegree.isFundamentalClass_boundaryClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.isFundamentalClass_boundaryClass

-- `φ/|φ|` carries `∂[X, ∂X]` to the local degree of `φ` at `0` times the sphere class.
#check TopComb.BoundaryDegree.map_boundaryClass_eq

/-- info: 'TopComb.BoundaryDegree.map_boundaryClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.map_boundaryClass_eq

-- The same with the sum of the local indices at finitely many zeros.
#check TopComb.BoundaryDegree.map_boundaryClass_eq_sum_localIndex

/-- info: 'TopComb.BoundaryDegree.map_boundaryClass_eq_sum_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.map_boundaryClass_eq_sum_localIndex

-- The sphere class is the fundamental class of an orientation of an orientable `S(V)`.
#check TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq_sphereClass

/-- info: 'TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq_sphereClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.exists_orientation_fundamentalClass_eq_sphereClass

-- A boundary that is a manifold carries the boundary orientation.
#check TopComb.BoundaryDegree.exists_boundaryOrientation

/-- info: 'TopComb.BoundaryDegree.exists_boundaryOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.exists_boundaryOrientation

-- With the boundary orientations, the degree of `φ/|φ|` is the sum of the local indices
-- (Lemma 2.1 of arXiv:1902.00935).
#check TopComb.BoundaryDegree.degree_boundary_eq_sum_localIndex

/-- info: 'TopComb.BoundaryDegree.degree_boundary_eq_sum_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryDegree.degree_boundary_eq_sum_localIndex

-- The interior `ℝⁿ⁺¹ × Sⁿ` of `Bⁿ⁺¹ × Sⁿ` is orientable for `n ≥ 2`.
#check TopComb.BallSphereDegree.nonempty_orientation_ballSphereInt

/-- info: 'TopComb.BallSphereDegree.nonempty_orientation_ballSphereInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallSphereDegree.nonempty_orientation_ballSphereInt

-- The boundary `(Sⁿ)²` of `Bⁿ⁺¹ × Sⁿ` is collared.
#check TopComb.BallSphereDegree.isCollared_ballSphere

/-- info: 'TopComb.BallSphereDegree.isCollared_ballSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallSphereDegree.isCollared_ballSphere

-- The degree of `φ/|φ|` on `(Sⁿ)²` is `±` the local degree of `φ` on `ℝⁿ⁺¹ × Sⁿ` at `0`.
#check TopComb.BallSphereDegree.degree_ballSphere_eq

/-- info: 'TopComb.BallSphereDegree.degree_ballSphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BallSphereDegree.degree_ballSphere_eq
