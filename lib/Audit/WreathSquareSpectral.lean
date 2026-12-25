module

import TopComb.WreathSquareSpectral.TensorSquare
import TopComb.WreathSquareSpectral.ModuleStructure

/-! # Audit of the spectral sequences of the wreath squares

The statements and the axioms of the main results of `TopComb.WreathSquareSpectral`.
-/

namespace TopComb.WreathSquareSpectral

#check @tensorSquareEquiv
/--
info: 'TopComb.WreathSquareSpectral.tensorSquareEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tensorSquareEquiv

#check @map_tensorSquareEquiv_gradedPart
/--
info: 'TopComb.WreathSquareSpectral.map_tensorSquareEquiv_gradedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_tensorSquareEquiv_gradedPart

#check @IsAssociatedBundle.pageEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.pageEquiv

#check @IsAssociatedBundle.pageEquivGroupCohomology
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquivGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.pageEquivGroupCohomology

#check @IsAssociatedBundle.columnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.columnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.columnZeroEquiv

#check @IsAssociatedBundle.exists_columnEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.exists_columnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.exists_columnEquiv

#check @IsAssociatedBundle.nonempty_topColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.nonempty_topColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.nonempty_topColumnEquiv

#check @IsAssociatedBundle.subsingleton_page
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.subsingleton_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.subsingleton_page

#check @IsAssociatedBundle.degenerates_of_acyclic
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.degenerates_of_acyclic

#check @IsAssociatedBundle.degenerates_of_sphere
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.degenerates_of_sphere

#check @exists_crossEval_eq
/--
info: 'TopComb.WreathSquareSpectral.exists_crossEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_crossEval_eq

#check @diagonalPart_eq_zero_iff
/--
info: 'TopComb.WreathSquareSpectral.diagonalPart_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonalPart_eq_zero_iff

#check @exists_norm_of_odd
/--
info: 'TopComb.WreathSquareSpectral.exists_norm_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_of_odd

#check @exists_cross_self_add_norm
/--
info: 'TopComb.WreathSquareSpectral.exists_cross_self_add_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_cross_self_add_norm

#check @exists_restriction_eq
/--
info: 'TopComb.WreathSquareSpectral.exists_restriction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_restriction_eq

#check @degenerates_square_of_acyclic
/--
info: 'TopComb.WreathSquareSpectral.degenerates_square_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degenerates_square_of_acyclic

#check @degenerates_square_of_sphere
/--
info: 'TopComb.WreathSquareSpectral.degenerates_square_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degenerates_square_of_sphere

#check @degenerates_wreathSquare
/--
info: 'TopComb.WreathSquareSpectral.degenerates_wreathSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degenerates_wreathSquare

#check @degenerates_infiniteWreathSquare
/--
info: 'TopComb.WreathSquareSpectral.degenerates_infiniteWreathSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms degenerates_infiniteWreathSquare

#check @IsAssociatedBundle.baseAction_w₁_powerClass
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_w₁_powerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.baseAction_w₁_powerClass

#check @IsAssociatedBundle.baseAction_mono_powerClass
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_mono_powerClass'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.baseAction_mono_powerClass

#check @nonempty_page_equiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_page_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_page_equiv

#check @nonempty_page_equiv_gradedPiece
/--
info: 'TopComb.WreathSquareSpectral.nonempty_page_equiv_gradedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_page_equiv_gradedPiece

#check @infinitePageEquivGroupCohomology
/--
info: 'TopComb.WreathSquareSpectral.infinitePageEquivGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infinitePageEquivGroupCohomology

#check @infiniteColumnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.infiniteColumnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infiniteColumnZeroEquiv

#check @nonempty_infiniteEvenColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_infiniteEvenColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_infiniteEvenColumnEquiv

#check @subsingleton_infiniteOddColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_infiniteOddColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsingleton_infiniteOddColumn

#check @nonempty_finiteColumnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteColumnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_finiteColumnZeroEquiv

#check @nonempty_finiteTopColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteTopColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_finiteTopColumnEquiv

#check @nonempty_finiteEvenColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteEvenColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_finiteEvenColumnEquiv

#check @subsingleton_finiteOddColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finiteOddColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsingleton_finiteOddColumn

#check @subsingleton_finiteHighColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finiteHighColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsingleton_finiteHighColumn

#check @pairBasis_apply
/--
info: 'TopComb.WreathSquareSpectral.pairBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairBasis_apply

#check @columnZeroBasis
/--
info: 'TopComb.WreathSquareSpectral.columnZeroBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms columnZeroBasis

#check @exists_columnBasis
/--
info: 'TopComb.WreathSquareSpectral.exists_columnBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_columnBasis

#check @baseAction_infinitePowerClass
/--
info: 'TopComb.WreathSquareSpectral.baseAction_infinitePowerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baseAction_infinitePowerClass

#check @infinitePowerClass_pairClass
/--
info: 'TopComb.WreathSquareSpectral.infinitePowerClass_pairClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infinitePowerClass_pairClass

#check @exists_moduleDecomposition
/--
info: 'TopComb.WreathSquareSpectral.exists_moduleDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_moduleDecomposition

end TopComb.WreathSquareSpectral
