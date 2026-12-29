import TopComb.Polytopes.SimplexRefinement
import TopComb.Polytopes.SkeletonEmbeddings

/-! # Axiom audit: polytopes as refinements of simplices

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SimplexRefinement.lean`.

Source: B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71
(1965), 559–560. -/

#check TopComb.Polytopes.isRefinement_faceComplex

/--
info: 'TopComb.Polytopes.isRefinement_faceComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isRefinement_faceComplex

#check TopComb.Polytopes.isRefinement_properFaceComplex

/--
info: 'TopComb.Polytopes.isRefinement_properFaceComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isRefinement_properFaceComplex

#check TopComb.Polytopes.isTopologicalMinorOf_graph

/--
info: 'TopComb.Polytopes.isTopologicalMinorOf_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isTopologicalMinorOf_graph

#check TopComb.Polytopes.exists_isRefinement_skeleton

/--
info: 'TopComb.Polytopes.exists_isRefinement_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_isRefinement_skeleton

#check TopComb.Polytopes.isEmpty_homeomorph_skeleton

/--
info: 'TopComb.Polytopes.isEmpty_homeomorph_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isEmpty_homeomorph_skeleton

#check TopComb.Polytopes.not_injective_skeleton

/--
info: 'TopComb.Polytopes.not_injective_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.not_injective_skeleton

#check TopComb.Polytopes.exists_injective_skeleton_euclideanSpace

/--
info: 'TopComb.Polytopes.exists_injective_skeleton_euclideanSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_injective_skeleton_euclideanSpace

#check TopComb.PolytopeTverberg.exists_isSimplexCoordinates

/--
info: 'TopComb.PolytopeTverberg.exists_isSimplexCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_isSimplexCoordinates

#check TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement

/--
info: 'TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement
