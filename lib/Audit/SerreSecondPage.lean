module

import TopComb.SerreSecondPage.BalancedClasses
import TopComb.SerreSecondPage.BalancedTheory
import TopComb.SerreSecondPage.CellClasses
import TopComb.SerreSecondPage.CellValues
import TopComb.SerreSecondPage.CocycleClasses
import TopComb.SerreSecondPage.Coefficients
import TopComb.SerreSecondPage.ColumnZero
import TopComb.SerreSecondPage.EquivariantCochains
import TopComb.SerreSecondPage.FiberRestriction
import TopComb.SerreSecondPage.Pages
import TopComb.SerreSecondPage.PathConnected
import TopComb.SerreSecondPage.RelativeSimplices
import TopComb.SerreSecondPage.TowerCochains
import TopComb.SerreSecondPage.UnionPairs
import TopComb.SerreSecondPage.UniversalCells

#check @TopComb.balancedTheory
/--
info: 'TopComb.balancedTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedTheory

#check @TopComb.exists_balancedClass
/--
info: 'TopComb.exists_balancedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_balancedClass

#check @TopComb.cobd_balancedClass
/--
info: 'TopComb.cobd_balancedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cobd_balancedClass

#check @TopComb.balancedScalar
/--
info: 'TopComb.balancedScalar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedScalar

#check @TopComb.fiberRes
/--
info: 'TopComb.fiberRes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberRes

#check @TopComb.pairRepresentation
/--
info: 'TopComb.pairRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRepresentation

#check @TopComb.fiberRes_smul
/--
info: 'TopComb.fiberRes_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fiberRes_smul

#check @TopComb.eq_zero_of_fiberRes_eq_zero
/--
info: 'TopComb.eq_zero_of_fiberRes_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_fiberRes_eq_zero

#check @TopComb.exists_fiberRes_eq
/--
info: 'TopComb.exists_fiberRes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fiberRes_eq

#check @TopComb.EquivariantHomologyTheory.universalCellClass
/--
info: 'TopComb.EquivariantHomologyTheory.universalCellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.universalCellClass

#check @TopComb.EquivariantHomologyTheory.subBd_universalCellClass
/--
info: 'TopComb.EquivariantHomologyTheory.subBd_universalCellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.subBd_universalCellClass

#check @TopComb.EquivariantCohomologyTheory.universalCellClass
/--
info: 'TopComb.EquivariantCohomologyTheory.universalCellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.universalCellClass

#check @TopComb.EquivariantCohomologyTheory.subCobd_universalCellClass
/--
info: 'TopComb.EquivariantCohomologyTheory.subCobd_universalCellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.subCobd_universalCellClass

#check @TopComb.exists_relCochain_eq
/--
info: 'TopComb.exists_relCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relCochain_eq

#check @TopComb.exists_skeletonClass
/--
info: 'TopComb.exists_skeletonClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_skeletonClass

#check @TopComb.skeletonClass_eq_zero_iff
/--
info: 'TopComb.skeletonClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skeletonClass_eq_zero_iff

#check @TopComb.subCobd_skeletonClass
/--
info: 'TopComb.subCobd_skeletonClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subCobd_skeletonClass

#check @TopComb.equivariantCochains
/--
info: 'TopComb.equivariantCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCochains

#check @TopComb.equivariantCoboundary_apply
/--
info: 'TopComb.equivariantCoboundary_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCoboundary_apply

#check @TopComb.equivariantCohomologyIso
/--
info: 'TopComb.equivariantCohomologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantCohomologyIso

#check @TopComb.cellValue_d
/--
info: 'TopComb.cellValue_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValue_d

#check @TopComb.cellValue_eq_zero_iff
/--
info: 'TopComb.cellValue_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellValue_eq_zero_iff

#check @TopComb.exists_cellValue_eq
/--
info: 'TopComb.exists_cellValue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cellValue_eq

#check @TopComb.exists_firstPageEquiv
/--
info: 'TopComb.exists_firstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_firstPageEquiv

#check @TopComb.exists_secondPageEquiv
/--
info: 'TopComb.exists_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv

#check @TopComb.nonempty_secondPageEquiv
/--
info: 'TopComb.nonempty_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_secondPageEquiv

#check @TopComb.firstPageValue_zero_apply
/--
info: 'TopComb.firstPageValue_zero_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPageValue_zero_apply

#check @TopComb.firstPageValue_zero_eq_fiberRestriction
/--
info: 'TopComb.firstPageValue_zero_eq_fiberRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPageValue_zero_eq_fiberRestriction

#check @TopComb.cohomologySystemIso
/--
info: 'TopComb.cohomologySystemIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologySystemIso

#check @TopComb.exists_secondPageEquiv_localCoefficients
/--
info: 'TopComb.exists_secondPageEquiv_localCoefficients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_localCoefficients

#check @TopComb.pairRepresentation_eq_self_iff
/--
info: 'TopComb.pairRepresentation_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRepresentation_eq_self_iff

#check @TopComb.exists_secondPageEquiv_of_trivial
/--
info: 'TopComb.exists_secondPageEquiv_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_of_trivial

#check @TopComb.exists_secondPageEquiv_zero_of_trivial
/--
info: 'TopComb.exists_secondPageEquiv_zero_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_zero_of_trivial

#check @TopComb.exists_groupCohomology_trivial_tensor
/--
info: 'TopComb.exists_groupCohomology_trivial_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_groupCohomology_trivial_tensor

#check @TopComb.exists_secondPageEquiv_tensor
/--
info: 'TopComb.exists_secondPageEquiv_tensor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_tensor

#check @TopComb.exists_secondPageEquiv_row_zero
/--
info: 'TopComb.exists_secondPageEquiv_row_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_row_zero

#check @TopComb.exists_secondPageEquiv_tensor_page
/--
info: 'TopComb.exists_secondPageEquiv_tensor_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_tensor_page

#check @TopComb.exists_pairCohomology_zero_equiv
/--
info: 'TopComb.exists_pairCohomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairCohomology_zero_equiv

#check @TopComb.pairRepresentation_zero_apply
/--
info: 'TopComb.pairRepresentation_zero_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairRepresentation_zero_apply

#check @TopComb.exists_secondPageEquiv_tensor_page_of_pathConnected
/--
info: 'TopComb.exists_secondPageEquiv_tensor_page_of_pathConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_secondPageEquiv_tensor_page_of_pathConnected
