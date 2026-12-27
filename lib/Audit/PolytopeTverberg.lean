import TopComb.PolytopeTverberg.CrossPolytope
import TopComb.PolytopeTverberg.Neighborly
import TopComb.PolytopeTverberg.PrimePower
import TopComb.PolytopeTverberg.SmallFaces
import TopComb.PolytopeTverberg.TriangleFree

/-! # Axiom audit of the library: Improved Tverberg theorems for certain families of polytopes

Source: P. Soberón, S. Zerbib, *Improved Tverberg theorems for certain families of polytopes*,
arXiv:2404.11533. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/PolytopeTverberg.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.2 for prime powers.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_isPrimePow

-- Theorem 1.2 for real functions.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_real

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_real' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_real

-- Theorem 2.2.
#check TopComb.PolytopeTverberg.IsCrossPolytope.div_factorial_le_ncard_tverbergFaces

/-- info: 'TopComb.PolytopeTverberg.IsCrossPolytope.div_factorial_le_ncard_tverbergFaces'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsCrossPolytope.div_factorial_le_ncard_tverbergFaces

-- Theorem 3.1.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_prime

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_prime

-- Theorem 3.1 with a better bound.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_odd_prime

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_odd_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_odd_prime

-- Corollary 3.3.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_le_prime

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_le_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_le_prime

-- Corollary 3.3 for large numbers of faces.
#check TopComb.PolytopeTverberg.eventually_exists_disjoint_faces

/-- info: 'TopComb.PolytopeTverberg.eventually_exists_disjoint_faces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.eventually_exists_disjoint_faces

-- Theorem 3.6 with a better bound.
#check TopComb.PolytopeTverberg.exists_isEquallySpaced_of_odd

/-- info: 'TopComb.PolytopeTverberg.exists_isEquallySpaced_of_odd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_isEquallySpaced_of_odd

-- Theorem 3.6.
#check TopComb.PolytopeTverberg.exists_greatCircle_angle_le

/-- info: 'TopComb.PolytopeTverberg.exists_greatCircle_angle_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_greatCircle_angle_le

-- Proposition 4.1.
#check TopComb.PolytopeTverberg.IsNeighborly.exists_disjoint_faces

/-- info: 'TopComb.PolytopeTverberg.IsNeighborly.exists_disjoint_faces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsNeighborly.exists_disjoint_faces

-- Corollary 4.2.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_cyclicPolytope

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_cyclicPolytope' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_cyclicPolytope

-- Theorem 5.1.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_cliqueFree

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_cliqueFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_cliqueFree

-- Theorem 5.1 for the cube.
#check TopComb.PolytopeTverberg.exists_disjoint_faces_cube

/-- info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_cube' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_cube
