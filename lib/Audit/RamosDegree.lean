module

import TopComb.Index.Products.RamosDegreeComparison
import TopComb.Obstruction.LocalIndex

/-! The degree invariant for products of spheres: statements and transitive axioms. -/

/-! ### Hemisphere charts and the printed degree -/

#check TopComb.brouwerLocalIndex
/--
info: 'TopComb.brouwerLocalIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.brouwerLocalIndex

#check TopComb.brouwerDegree_eq_sum_localIndex
/--
info: 'TopComb.brouwerDegree_eq_sum_localIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.brouwerDegree_eq_sum_localIndex

#check TopComb.Products.closedBallHomeomorphB
/--
info: 'TopComb.Products.closedBallHomeomorphB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.closedBallHomeomorphB

#check TopComb.Products.ballHomeomorphB
/--
info: 'TopComb.Products.ballHomeomorphB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.ballHomeomorphB

#check TopComb.brouwerDegree_ball_eq_normalizedSphereDegree
/--
info: 'TopComb.brouwerDegree_ball_eq_normalizedSphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.brouwerDegree_ball_eq_normalizedSphereDegree

#check TopComb.brouwerDegree_ball_eq_normalizedBoundaryDegree
/--
info: 'TopComb.brouwerDegree_ball_eq_normalizedBoundaryDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.brouwerDegree_ball_eq_normalizedBoundaryDegree

#check TopComb.Products.brouwerDegree_chartB_eq_sphereDegree
/--
info: 'TopComb.Products.brouwerDegree_chartB_eq_sphereDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.brouwerDegree_chartB_eq_sphereDegree

#check TopComb.Products.degParity_eq_boundaryDegree
/--
info: 'TopComb.Products.degParity_eq_boundaryDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_eq_boundaryDegree

#check TopComb.Products.degParity_independent_targetEquiv
/--
info: 'TopComb.Products.degParity_independent_targetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_independent_targetEquiv

#check TopComb.Products.degParity_eq_one_iff_odd_zeros
/--
info: 'TopComb.Products.degParity_eq_one_iff_odd_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_eq_one_iff_odd_zeros

#check TopComb.Products.degParity_eq_ncard_zeros
/--
info: 'TopComb.Products.degParity_eq_ncard_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_eq_ncard_zeros

/-! ### Stratum dimension and equivariant avoidance -/

#check TopComb.Hyperoctahedral.GrpAct.exists_avoid
/--
info: 'TopComb.Hyperoctahedral.GrpAct.exists_avoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Hyperoctahedral.GrpAct.exists_avoid

#check TopComb.Products.SphereStratum.dimH_image_Icc_prod_le
/--
info: 'TopComb.Products.SphereStratum.dimH_image_Icc_prod_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.SphereStratum.dimH_image_Icc_prod_le

#check TopComb.Products.dense_compl_image_badSphereSet
/--
info: 'TopComb.Products.dense_compl_image_badSphereSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.dense_compl_image_badSphereSet

#check TopComb.Products.RamosAvoid.exists_equivariant_extension
/--
info: 'TopComb.Products.RamosAvoid.exists_equivariant_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosAvoid.exists_equivariant_extension

#check TopComb.Products.RamosAvoid.exists_avoiding_homotopy
/--
info: 'TopComb.Products.RamosAvoid.exists_avoiding_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosAvoid.exists_avoiding_homotopy

/-! ### Degree comparison through the radial collar -/

#check TopComb.RadialCollar.retract_neg
/--
info: 'TopComb.RadialCollar.retract_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialCollar.retract_neg

#check TopComb.RadialCollar.brouwerDegree_collar_eq_endpoint
/--
info: 'TopComb.RadialCollar.brouwerDegree_collar_eq_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialCollar.brouwerDegree_collar_eq_endpoint

#check TopComb.RadialCollar.degree_eq_add_sum
/--
info: 'TopComb.RadialCollar.degree_eq_add_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialCollar.degree_eq_add_sum

#check TopComb.RadialCollar.even_sub_degrees
/--
info: 'TopComb.RadialCollar.even_sub_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialCollar.even_sub_degrees

#check TopComb.Products.RamosCollar.even_degree_difference
/--
info: 'TopComb.Products.RamosCollar.even_degree_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosCollar.even_degree_difference

/-! ### The reference map, its regular zeros, and its degree -/

#check TopComb.Products.RamosReference.referenceZeros_eq_range
/--
info: 'TopComb.Products.RamosReference.referenceZeros_eq_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.referenceZeros_eq_range

#check TopComb.Products.RamosReference.finite_referenceZeros
/--
info: 'TopComb.Products.RamosReference.finite_referenceZeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.finite_referenceZeros

#check TopComb.Products.RamosReference.ncard_referenceZeros
/--
info: 'TopComb.Products.RamosReference.ncard_referenceZeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.ncard_referenceZeros

#check TopComb.Products.RamosReference.last_pos_of_reference_zero
/--
info: 'TopComb.Products.RamosReference.last_pos_of_reference_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.last_pos_of_reference_zero

#check TopComb.Products.RamosReference.fderiv_referenceMap_chartB_injective
/--
info: 'TopComb.Products.RamosReference.fderiv_referenceMap_chartB_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.fderiv_referenceMap_chartB_injective

#check TopComb.Products.RamosReference.isLocalHomeomorphOn_referenceMap_chartB
/--
info: 'TopComb.Products.RamosReference.isLocalHomeomorphOn_referenceMap_chartB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.isLocalHomeomorphOn_referenceMap_chartB

#check TopComb.Products.RamosReference.isAdmissible_referenceMap
/--
info: 'TopComb.Products.RamosReference.isAdmissible_referenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.isAdmissible_referenceMap

#check TopComb.Products.RamosReference.degParity_referenceMap_eq_ramosParity
/--
info: 'TopComb.Products.RamosReference.degParity_referenceMap_eq_ramosParity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.degParity_referenceMap_eq_ramosParity

#check TopComb.Products.RamosReference.exists_admissible_reference
/--
info: 'TopComb.Products.RamosReference.exists_admissible_reference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.RamosReference.exists_admissible_reference

/-! ### Independence of the map and identification of the invariant -/

#check TopComb.Products.degParity_eq_of_admissible
/--
info: 'TopComb.Products.degParity_eq_of_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_eq_of_admissible

#check TopComb.Products.degParity_eq_ramosParity
/--
info: 'TopComb.Products.degParity_eq_ramosParity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.degParity_eq_ramosParity

#check TopComb.Products.zeros_closedBset_eq_Bset
/--
info: 'TopComb.Products.zeros_closedBset_eq_Bset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.zeros_closedBset_eq_Bset

