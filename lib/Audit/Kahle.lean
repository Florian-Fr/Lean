import TopComb.Probability.RandomGraph.Kahle

/-!
# Axiom audit for Kahle's sphere retraction and integral homology theorem

Theorem 3.5 of *Topology of random clique complexes* (2009), general limit conditions and power law case.
-/

#check TopComb.RandomGraph.Kahle.FreeCopy.simplicial_retraction
#check TopComb.RandomGraph.Kahle.FreeCopy.sphere_retraction
#check TopComb.RandomGraph.Kahle.crossGraph_balanced
#check TopComb.RandomGraph.Kahle.whp_freeCopy
#check TopComb.RandomGraph.Kahle.whp_freeCopy_of_limits
#check TopComb.RandomGraph.Kahle.summand_of_sphere_retraction
#check TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology
#check TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology_of_limits
#check TopComb.RandomGraph.Kahle.whp_homology_summand
#check TopComb.RandomGraph.Kahle.whp_homology_summand_of_limits

/--
info: 'TopComb.RandomGraph.Kahle.FreeCopy.simplicial_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.FreeCopy.simplicial_retraction

/--
info: 'TopComb.RandomGraph.Kahle.FreeCopy.sphere_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.FreeCopy.sphere_retraction

/--
info: 'TopComb.RandomGraph.Kahle.crossGraph_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.crossGraph_balanced

/--
info: 'TopComb.RandomGraph.Kahle.whp_freeCopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_freeCopy

/--
info: 'TopComb.RandomGraph.Kahle.summand_of_sphere_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.summand_of_sphere_retraction

/--
info: 'TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology

/--
info: 'TopComb.RandomGraph.Kahle.whp_homology_summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_homology_summand

/--
info: 'TopComb.RandomGraph.Kahle.whp_freeCopy_of_limits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_freeCopy_of_limits

/--
info: 'TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology_of_limits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_sphere_retraction_and_homology_of_limits

/--
info: 'TopComb.RandomGraph.Kahle.whp_homology_summand_of_limits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Kahle.whp_homology_summand_of_limits
