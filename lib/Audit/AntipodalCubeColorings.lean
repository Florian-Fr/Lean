import TopComb.CubeColorings.CubeChains
import TopComb.CubeColorings.GalleryChains
import TopComb.CubeColorings.InvolutiveComplexes
import TopComb.CubeColorings.RookGalleries
import TopComb.CubeColorings.NorineConjecture
import TopComb.CubeColorings.RookLabelings

/-! Norine's conjecture on antipodal colourings of the cube, arXiv:2607.19276: public statements and
their transitive axioms. -/

#check TopComb.CubeColorings.isRookLabeling_connectedComponent
/--
info: 'TopComb.CubeColorings.isRookLabeling_connectedComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.isRookLabeling_connectedComponent

#check TopComb.CubeColorings.exists_isRookLabeling
/--
info: 'TopComb.CubeColorings.exists_isRookLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.exists_isRookLabeling

#check TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom
/--
info: 'TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom

#check TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff
/--
info: 'TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff

#check TopComb.CubeColorings.cubeBoundary_cubeBoundary
/--
info: 'TopComb.CubeColorings.cubeBoundary_cubeBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.cubeBoundary_cubeBoundary

#check TopComb.CubeColorings.ker_d_cubeBoundaryComplex
/--
info: 'TopComb.CubeColorings.ker_d_cubeBoundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ker_d_cubeBoundaryComplex

#check TopComb.CubeColorings.ker_aug_cubeBoundaryComplex
/--
info: 'TopComb.CubeColorings.ker_aug_cubeBoundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.ker_aug_cubeBoundaryComplex

#check TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex
/--
info: 'TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex

#check TopComb.CubeColorings.finrank_span_rootVector_add_two_le
/--
info: 'TopComb.CubeColorings.finrank_span_rootVector_add_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.finrank_span_rootVector_add_two_le

#check TopComb.CubeColorings.adj_gallery
/--
info: 'TopComb.CubeColorings.adj_gallery' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.adj_gallery

#check TopComb.CubeColorings.sum_faceOrders_facets
/--
info: 'TopComb.CubeColorings.sum_faceOrders_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.sum_faceOrders_facets

#check TopComb.CubeColorings.sum_faceOrders_antipode
/--
info: 'TopComb.CubeColorings.sum_faceOrders_antipode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.sum_faceOrders_antipode

#check TopComb.CubeColorings.d_faceChain
/--
info: 'TopComb.CubeColorings.d_faceChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.d_faceChain

#check TopComb.CubeColorings.rookChainMap
/--
info: 'TopComb.CubeColorings.rookChainMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.rookChainMap

#check TopComb.CubeColorings.not_isRookLabeling_of_card_le
/--
info: 'TopComb.CubeColorings.not_isRookLabeling_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.not_isRookLabeling_of_card_le

#check TopComb.CubeColorings.not_isRookLabeling
/--
info: 'TopComb.CubeColorings.not_isRookLabeling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.not_isRookLabeling

#check TopComb.CubeColorings.exists_monochromatic_path_antipode
/--
info: 'TopComb.CubeColorings.exists_monochromatic_path_antipode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.exists_monochromatic_path_antipode

#check TopComb.CubeColorings.not_isAntipodal_of_unique
/--
info: 'TopComb.CubeColorings.not_isAntipodal_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeColorings.not_isAntipodal_of_unique
