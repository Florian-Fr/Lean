module

import TopComb.TopObstruction.AllCoefficients

/-!
# Axiom audit for invariant primitives on tuples ordered by their orbits

Cohomology for the obstruction argument of Theorem 6.3 of arXiv:1502.02975.
-/

#check @TopComb.TopObstruction.exists_vertexEmbedding_of_orbit_strictMono
#check @TopComb.TopObstruction.eq_cellLift_of_invariant
#check @TopComb.TopObstruction.exists_primitive_of_subsingleton

/--
info: 'TopComb.TopObstruction.exists_vertexEmbedding_of_orbit_strictMono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_vertexEmbedding_of_orbit_strictMono

/--
info: 'TopComb.TopObstruction.eq_cellLift_of_invariant' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.eq_cellLift_of_invariant

/--
info: 'TopComb.TopObstruction.exists_primitive_of_subsingleton' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopObstruction.exists_primitive_of_subsingleton
