import TopComb.Shelling.CompletionTightness
import TopComb.Shelling.ConedTriangles

/-! *Completing shellings with `d - 2` extra vertices* (arXiv:2609.32721): public statements and
their transitive axioms, in the order of the paper. No statement has a cited theorem as a
hypothesis. -/

#check TopComb.isDecomposable_iff
/--
info: 'TopComb.isDecomposable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDecomposable_iff

#check TopComb.isDecomposable_zero_iff_isVertexDecomposable
/--
info: 'TopComb.isDecomposable_zero_iff_isVertexDecomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDecomposable_zero_iff_isVertexDecomposable

#check TopComb.isDecomposable_iff_isShellable
/--
info: 'TopComb.isDecomposable_iff_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDecomposable_iff_isShellable

#check TopComb.IsDecomposable.isShellable
/--
info: 'TopComb.IsDecomposable.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.isShellable

#check TopComb.isGluableFace_iff
/--
info: 'TopComb.isGluableFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGluableFace_iff

#check TopComb.IsDecomposable.exists_ordering
/--
info: 'TopComb.IsDecomposable.exists_ordering' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.exists_ordering

#check TopComb.isGluableFace_addFacets
/--
info: 'TopComb.isGluableFace_addFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGluableFace_addFacets

#check TopComb.IsDecomposable.skeleton
/--
info: 'TopComb.IsDecomposable.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.skeleton

#check TopComb.isConed_coning
/--
info: 'TopComb.isConed_coning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConed_coning

#check TopComb.baseComplex_coning
/--
info: 'TopComb.baseComplex_coning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseComplex_coning

#check TopComb.isPure_coning
/--
info: 'TopComb.isPure_coning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_coning

#check TopComb.IsDecomposable.extendsTo_coning
/--
info: 'TopComb.IsDecomposable.extendsTo_coning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.extendsTo_coning

#check TopComb.IsConed.isDecomposable_zero
/--
info: 'TopComb.IsConed.isDecomposable_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConed.isDecomposable_zero

#check TopComb.extendsTo_coning_triangle
/--
info: 'TopComb.extendsTo_coning_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendsTo_coning_triangle

#check TopComb.extendsTo_coning_of_addsTriangle
/--
info: 'TopComb.extendsTo_coning_of_addsTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendsTo_coning_of_addsTriangle

#check TopComb.IsShellable.reflTransGen_edge
/--
info: 'TopComb.IsShellable.reflTransGen_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.reflTransGen_edge

#check TopComb.IsDecomposable.extendsTo_skeleton_of_zero
/--
info: 'TopComb.IsDecomposable.extendsTo_skeleton_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.extendsTo_skeleton_of_zero

#check TopComb.IsDecomposable.extendsTo_skeleton
/--
info: 'TopComb.IsDecomposable.extendsTo_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.extendsTo_skeleton

#check TopComb.IsDecomposable.extendsTo_skeleton_range
/--
info: 'TopComb.IsDecomposable.extendsTo_skeleton_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsDecomposable.extendsTo_skeleton_range

#check TopComb.IsShellable.extendsTo_skeleton
/--
info: 'TopComb.IsShellable.extendsTo_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.extendsTo_skeleton

#check TopComb.IsShellable.extendsTo_skeleton_two
/--
info: 'TopComb.IsShellable.extendsTo_skeleton_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.extendsTo_skeleton_two

#check TopComb.IsShellable.isShellingCompletable
/--
info: 'TopComb.IsShellable.isShellingCompletable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.isShellingCompletable

#check TopComb.isShellingCompletable_iff_extendsTo
/--
info: 'TopComb.isShellingCompletable_iff_extendsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellingCompletable_iff_extendsTo

#check TopComb.not_isShellable_sup_simplex_of_minimal
/--
info: 'TopComb.not_isShellable_sup_simplex_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellable_sup_simplex_of_minimal

#check TopComb.FacetShellable.exists_erase_subset
/--
info: 'TopComb.FacetShellable.exists_erase_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FacetShellable.exists_erase_subset

#check TopComb.inflationSkeleton_eq_echo
/--
info: 'TopComb.inflationSkeleton_eq_echo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflationSkeleton_eq_echo

#check TopComb.isPure_inflationSkeleton_of_card
/--
info: 'TopComb.isPure_inflationSkeleton_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_inflationSkeleton_of_card

#check TopComb.minimal_nonface_inflationSkeleton_iff
/--
info: 'TopComb.minimal_nonface_inflationSkeleton_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.minimal_nonface_inflationSkeleton_iff

#check TopComb.exists_minimal_nonfaces_inflationSkeleton
/--
info: 'TopComb.exists_minimal_nonfaces_inflationSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_minimal_nonfaces_inflationSkeleton

#check TopComb.isSimplyDecomposable_quietTriangles
/--
info: 'TopComb.isSimplyDecomposable_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplyDecomposable_quietTriangles

#check TopComb.deletion_inflationSkeleton
/--
info: 'TopComb.deletion_inflationSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletion_inflationSkeleton

#check TopComb.link_inflationSkeleton
/--
info: 'TopComb.link_inflationSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.link_inflationSkeleton

#check TopComb.isDecomposable_inflationSkeleton_cone
/--
info: 'TopComb.isDecomposable_inflationSkeleton_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDecomposable_inflationSkeleton_cone

#check TopComb.isGluableFace_vertexBundle
/--
info: 'TopComb.isGluableFace_vertexBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGluableFace_vertexBundle

#check TopComb.shedsTo_vertexBundle
/--
info: 'TopComb.shedsTo_vertexBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shedsTo_vertexBundle

#check TopComb.isGluableFace_edgeBundle
/--
info: 'TopComb.isGluableFace_edgeBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGluableFace_edgeBundle

#check TopComb.shedsTo_edgeBundle
/--
info: 'TopComb.shedsTo_edgeBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shedsTo_edgeBundle

#check TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton
/--
info: 'TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplyDecomposable.isDecomposable_inflationSkeleton

#check TopComb.isDecomposable_inflationSkeleton_quietTriangles
/--
info: 'TopComb.isDecomposable_inflationSkeleton_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDecomposable_inflationSkeleton_quietTriangles

#check TopComb.not_extendsTo_inflationSkeleton
/--
info: 'TopComb.not_extendsTo_inflationSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_extendsTo_inflationSkeleton

#check TopComb.not_extendsTo_inflationSkeleton_quietTriangles
/--
info: 'TopComb.not_extendsTo_inflationSkeleton_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_extendsTo_inflationSkeleton_quietTriangles

#check TopComb.exists_isDecomposable_not_extendsTo
/--
info: 'TopComb.exists_isDecomposable_not_extendsTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isDecomposable_not_extendsTo

#check TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles
/--
info: 'TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellingCompletable_inflationSkeleton_quietTriangles
