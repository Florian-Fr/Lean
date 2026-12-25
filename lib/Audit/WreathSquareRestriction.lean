module

import TopComb.WreathSquareSpectral.RestrictionDimensions

/-! # Audit of the comparison of the spectral sequences over `ℝP^k` and `ℝP^∞`

The statements and the axioms of the main results of `TopComb.WreathSquareSpectral.BaseChange`,
`BundleMaps`, `RestrictionMaps` and `RestrictionDimensions`.
-/

namespace TopComb

#check @baseChangeMap
/--
info: 'TopComb.baseChangeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baseChangeMap

#check @baseChangeMap_filteredPageClass
/--
info: 'TopComb.baseChangeMap_filteredPageClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baseChangeMap_filteredPageClass

#check @columnDegenerates_of_baseChange
/--
info: 'TopComb.columnDegenerates_of_baseChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms columnDegenerates_of_baseChange

#check @ChartSystem.exists_columnZeroEquiv
/--
info: 'TopComb.ChartSystem.exists_columnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartSystem.exists_columnZeroEquiv

#check @WreathSquareSpectral.bundleSequenceMap
/--
info: 'TopComb.WreathSquareSpectral.bundleSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.bundleSequenceMap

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

#check @WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.IsAssociatedBundle.surjective_secondPageMap

#check @WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.IsAssociatedBundle.injective_secondPageMap

#check @WreathSquareSpectral.restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.restrictionMap

#check @WreathSquareSpectral.restrictionPageMap_powerClass
/--
info: 'TopComb.WreathSquareSpectral.restrictionPageMap_powerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.restrictionPageMap_powerClass

#check @WreathSquareSpectral.bijective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.bijective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.bijective_restrictionMap

#check @WreathSquareSpectral.injective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.injective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.injective_restrictionMap

#check @WreathSquareSpectral.subsingleton_finitePage
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finitePage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.subsingleton_finitePage

#check @WreathSquareSpectral.injective_restrictionMap_iff
/--
info: 'TopComb.WreathSquareSpectral.injective_restrictionMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.injective_restrictionMap_iff

#check @WreathSquareSpectral.not_injective_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.not_injective_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.not_injective_restrictionMap

#check @WreathSquareSpectral.degenerates_of_restrictionMap
/--
info: 'TopComb.WreathSquareSpectral.degenerates_of_restrictionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.degenerates_of_restrictionMap

#check @WreathSquareSpectral.nonempty_topColumn_equiv_prod
/--
info: 'TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.nonempty_topColumn_equiv_prod

#check @WreathSquareSpectral.finrank_normClasses
/--
info: 'TopComb.WreathSquareSpectral.finrank_normClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.finrank_normClasses

#check @WreathSquareSpectral.nonempty_topColumn_equiv_pi
/--
info: 'TopComb.WreathSquareSpectral.nonempty_topColumn_equiv_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.nonempty_topColumn_equiv_pi

#check @WreathSquareSpectral.finrank_topColumn
/--
info: 'TopComb.WreathSquareSpectral.finrank_topColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.finrank_topColumn

#check @WreathSquareSpectral.bijective_restrictionMap_top_iff
/--
info: 'TopComb.WreathSquareSpectral.bijective_restrictionMap_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WreathSquareSpectral.bijective_restrictionMap_top_iff

end TopComb
