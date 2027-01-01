import TopComb.CubeColorings.DegenerateSimplexMaps
import TopComb.CubeColorings.RootArrangementComplex

/-! The chains of the fan of the root arrangement and the radial chains of families of roots, for
H. Wu and N. Yang, arXiv:2607.19276: Lemmas 5.2, 5.3 and 5.4, Corollary 5.5, and the analogues of
Propositions 4.5 and 4.6 and Lemma 4.7 for the chains of the fan. Public statements and their
transitive axioms. -/

#check TopComb.CubeColorings.hyperplane_inter_hull
/--
info: 'TopComb.CubeColorings.hyperplane_inter_hull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.hyperplane_inter_hull

#check TopComb.CubeColorings.image_convexHull_scaledGenerator
/--
info: 'TopComb.CubeColorings.image_convexHull_scaledGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.image_convexHull_scaledGenerator

#check TopComb.CubeColorings.linearIndepOn_iff_affineIndependent
/--
info: 'TopComb.CubeColorings.linearIndepOn_iff_affineIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.linearIndepOn_iff_affineIndependent

#check TopComb.CubeColorings.facetImage_eq_convexHull
/--
info: 'TopComb.CubeColorings.facetImage_eq_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.facetImage_eq_convexHull

#check TopComb.CubeColorings.facetImage_subset_codimTwoImage
/--
info: 'TopComb.CubeColorings.facetImage_subset_codimTwoImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.facetImage_subset_codimTwoImage

#check TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage
/--
info: 'TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage

#check TopComb.CubeColorings.exists_two_faces_between
/--
info: 'TopComb.CubeColorings.exists_two_faces_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.exists_two_faces_between

#check TopComb.CubeColorings.exists_two_sides
/--
info: 'TopComb.CubeColorings.exists_two_sides' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.exists_two_sides

#check TopComb.CubeColorings.cellBoundary_cellBoundary
/--
info: 'TopComb.CubeColorings.cellBoundary_cellBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.cellBoundary_cellBoundary

#check TopComb.CubeColorings.sum_cellBoundary
/--
info: 'TopComb.CubeColorings.sum_cellBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.sum_cellBoundary

#check TopComb.CubeColorings.ker_one_add_inv_arrangementComplex
/--
info: 'TopComb.CubeColorings.ker_one_add_inv_arrangementComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ker_one_add_inv_arrangementComplex

#check TopComb.CubeColorings.subsingleton_arrangementComplex
/--
info: 'TopComb.CubeColorings.subsingleton_arrangementComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.subsingleton_arrangementComplex

#check TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero
/--
info: 'TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero

#check TopComb.CubeColorings.cellBoundary_radialChain
/--
info: 'TopComb.CubeColorings.cellBoundary_radialChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.cellBoundary_radialChain

#check TopComb.CubeColorings.radialChain_neg
/--
info: 'TopComb.CubeColorings.radialChain_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radialChain_neg

#check TopComb.CubeColorings.radialChain_ne_zero_iff
/--
info: 'TopComb.CubeColorings.radialChain_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radialChain_ne_zero_iff

#check TopComb.CubeColorings.rootComplex
/--
info: 'TopComb.CubeColorings.rootComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.rootComplex

#check TopComb.CubeColorings.subsingleton_rootComplex
/--
info: 'TopComb.CubeColorings.subsingleton_rootComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.subsingleton_rootComplex

#check TopComb.CubeColorings.ker_one_add_inv_rootComplex
/--
info: 'TopComb.CubeColorings.ker_one_add_inv_rootComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ker_one_add_inv_rootComplex

#check TopComb.CubeColorings.radial
/--
info: 'TopComb.CubeColorings.radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radial

#check TopComb.CubeColorings.radial_of_not_linearIndependent
/--
info: 'TopComb.CubeColorings.radial_of_not_linearIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radial_of_not_linearIndependent

#check TopComb.CubeColorings.radial_ne_zero_iff
/--
info: 'TopComb.CubeColorings.radial_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radial_ne_zero_iff

#check TopComb.CubeColorings.radial_comp_perm
/--
info: 'TopComb.CubeColorings.radial_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.radial_comp_perm

#check TopComb.CubeColorings.aug_radial
/--
info: 'TopComb.CubeColorings.aug_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.aug_radial

#check TopComb.CubeColorings.sum_radial_succAbove_eq_zero
/--
info: 'TopComb.CubeColorings.sum_radial_succAbove_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.sum_radial_succAbove_eq_zero

#check TopComb.CubeColorings.d_radial
/--
info: 'TopComb.CubeColorings.d_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.d_radial

#check TopComb.CubeColorings.inv_radial
/--
info: 'TopComb.CubeColorings.inv_radial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.inv_radial
