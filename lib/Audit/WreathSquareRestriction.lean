module

import TopComb.WreathSquareSpectral.RestrictionDimensions

/-! # Audit of the comparison of the spectral sequences over `ℝP^k` and `ℝP^∞`

The statements and the axioms of the main results of `TopComb.WreathSquareSpectral.BaseChange`,
`BundleMaps`, `RestrictionMaps` and `RestrictionDimensions`.
-/

namespace TopComb

#check @TopComb.baseChangeMap
/--
info: 'TopComb.baseChangeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChangeMap

#check @TopComb.baseChangeMap_filteredPageClass
/--
info: 'TopComb.baseChangeMap_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseChangeMap_filteredPageClass

#check @TopComb.columnDegenerates_of_baseChange
/--
info: 'TopComb.columnDegenerates_of_baseChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.columnDegenerates_of_baseChange

#check @TopComb.ChartSystem.exists_columnZeroEquiv
/--
info: 'TopComb.ChartSystem.exists_columnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChartSystem.exists_columnZeroEquiv

#check @TopComb.WreathSquareSpectral.bundleSequenceMap
/--
info: 'TopComb.WreathSquareSpectral.bundleSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.bundleSequenceMap

#check @WreathSquareSpectral.IsAssociatedBundle.injective_bundleSequenceMap_zero
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_bundleSequenceMap_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.IsAssociatedBundle.injective_bundleSequenceMap_zero

#check @WreathSquareSpectral.IsAssociatedBundle.bundleSequenceMap_powerClass
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.bundleSequenceMap_powerClass'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.IsAssociatedBundle.bundleSequenceMap_powerClass

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap

#check @TopComb.WreathSquareSpectral.restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.restrictionMap

#check @TopComb.WreathSquareSpectral.restrictionPageMap_powerClass
/--
info: 'TopComb.WreathSquareSpectral.restrictionPageMap_powerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.restrictionPageMap_powerClass

#check @TopComb.WreathSquareSpectral.bijective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.bijective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.bijective_restrictionMap

#check @TopComb.WreathSquareSpectral.injective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.injective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.injective_restrictionMap

#check @TopComb.WreathSquareSpectral.subsingleton_finitePage
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finitePage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.subsingleton_finitePage

#check @TopComb.WreathSquareSpectral.injective_restrictionMap_iff
/--
info: 'TopComb.WreathSquareSpectral.injective_restrictionMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.injective_restrictionMap_iff

#check @TopComb.WreathSquareSpectral.not_injective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.not_injective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.not_injective_restrictionMap

#check @TopComb.WreathSquareSpectral.degenerates_of_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.degenerates_of_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.degenerates_of_restrictionMap

#check @TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod
/--
info: 'TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod

#check @TopComb.WreathSquareSpectral.finrank_normClasses
/--
info: 'TopComb.WreathSquareSpectral.finrank_normClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.finrank_normClasses

#check @TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_pi
/--
info: 'TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_pi

#check @TopComb.WreathSquareSpectral.finrank_topColumn
/--
info: 'TopComb.WreathSquareSpectral.finrank_topColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.finrank_topColumn

#check @TopComb.WreathSquareSpectral.bijective_restrictionMap_top_iff
/--
info: 'TopComb.WreathSquareSpectral.bijective_restrictionMap_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.bijective_restrictionMap_top_iff

end TopComb
