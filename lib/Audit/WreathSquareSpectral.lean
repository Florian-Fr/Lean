module

import TopComb.WreathSquareSpectral.TensorSquare
import TopComb.WreathSquareSpectral.ModuleStructure

/-! # Audit of the spectral sequences of the wreath squares

The statements and the axioms of the main results of `TopComb.WreathSquareSpectral`.
-/

namespace TopComb.WreathSquareSpectral

#check @TopComb.WreathSquareSpectral.tensorSquareEquiv
/--
info: 'TopComb.WreathSquareSpectral.tensorSquareEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.tensorSquareEquiv

#check @TopComb.WreathSquareSpectral.map_tensorSquareEquiv_gradedPart
/--
info: 'TopComb.WreathSquareSpectral.map_tensorSquareEquiv_gradedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.map_tensorSquareEquiv_gradedPart

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquivGroupCohomology
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquivGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquivGroupCohomology

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.columnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.columnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.columnZeroEquiv

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.exists_columnEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.exists_columnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.exists_columnEquiv

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.nonempty_topColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.nonempty_topColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.nonempty_topColumnEquiv

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.subsingleton_page
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.subsingleton_page' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.subsingleton_page

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_acyclic
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_acyclic

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_sphere
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.degenerates_of_sphere

#check @TopComb.WreathSquareSpectral.exists_crossEval_eq
/--
info: 'TopComb.WreathSquareSpectral.exists_crossEval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_crossEval_eq

#check @TopComb.WreathSquareSpectral.diagonalPart_eq_zero_iff
/--
info: 'TopComb.WreathSquareSpectral.diagonalPart_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.diagonalPart_eq_zero_iff

#check @TopComb.WreathSquareSpectral.exists_norm_of_odd
/--
info: 'TopComb.WreathSquareSpectral.exists_norm_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_norm_of_odd

#check @TopComb.WreathSquareSpectral.exists_cross_self_add_norm
/--
info: 'TopComb.WreathSquareSpectral.exists_cross_self_add_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_cross_self_add_norm

#check @TopComb.WreathSquareSpectral.exists_restriction_eq
/--
info: 'TopComb.WreathSquareSpectral.exists_restriction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_restriction_eq

#check @TopComb.WreathSquareSpectral.degenerates_square_of_acyclic
/--
info: 'TopComb.WreathSquareSpectral.degenerates_square_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.degenerates_square_of_acyclic

#check @TopComb.WreathSquareSpectral.degenerates_square_of_sphere
/--
info: 'TopComb.WreathSquareSpectral.degenerates_square_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.degenerates_square_of_sphere

#check @TopComb.WreathSquareSpectral.degenerates_wreathSquare
/--
info: 'TopComb.WreathSquareSpectral.degenerates_wreathSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.degenerates_wreathSquare

#check @TopComb.WreathSquareSpectral.degenerates_infiniteWreathSquare
/--
info: 'TopComb.WreathSquareSpectral.degenerates_infiniteWreathSquare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.degenerates_infiniteWreathSquare

#check @TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_w₁_powerClass
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_w₁_powerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_w₁_powerClass

#check @IsAssociatedBundle.baseAction_mono_powerClass
/--
info: 'TopComb.WreathSquareSpectral.IsAssociatedBundle.baseAction_mono_powerClass'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsAssociatedBundle.baseAction_mono_powerClass

#check @TopComb.WreathSquareSpectral.nonempty_page_equiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_page_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_page_equiv

#check @TopComb.WreathSquareSpectral.nonempty_page_equiv_gradedPiece
/--
info: 'TopComb.WreathSquareSpectral.nonempty_page_equiv_gradedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_page_equiv_gradedPiece

#check @TopComb.WreathSquareSpectral.infinitePageEquivGroupCohomology
/--
info: 'TopComb.WreathSquareSpectral.infinitePageEquivGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.infinitePageEquivGroupCohomology

#check @TopComb.WreathSquareSpectral.infiniteColumnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.infiniteColumnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.infiniteColumnZeroEquiv

#check @TopComb.WreathSquareSpectral.nonempty_infiniteEvenColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_infiniteEvenColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_infiniteEvenColumnEquiv

#check @TopComb.WreathSquareSpectral.subsingleton_infiniteOddColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_infiniteOddColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.subsingleton_infiniteOddColumn

#check @TopComb.WreathSquareSpectral.nonempty_finiteColumnZeroEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteColumnZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_finiteColumnZeroEquiv

#check @TopComb.WreathSquareSpectral.nonempty_finiteTopColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteTopColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_finiteTopColumnEquiv

#check @TopComb.WreathSquareSpectral.nonempty_finiteEvenColumnEquiv
/--
info: 'TopComb.WreathSquareSpectral.nonempty_finiteEvenColumnEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.nonempty_finiteEvenColumnEquiv

#check @TopComb.WreathSquareSpectral.subsingleton_finiteOddColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finiteOddColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.subsingleton_finiteOddColumn

#check @TopComb.WreathSquareSpectral.subsingleton_finiteHighColumn
/--
info: 'TopComb.WreathSquareSpectral.subsingleton_finiteHighColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.subsingleton_finiteHighColumn

#check @TopComb.WreathSquareSpectral.pairBasis_apply
/--
info: 'TopComb.WreathSquareSpectral.pairBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.pairBasis_apply

#check @TopComb.WreathSquareSpectral.columnZeroBasis
/--
info: 'TopComb.WreathSquareSpectral.columnZeroBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.columnZeroBasis

#check @TopComb.WreathSquareSpectral.exists_columnBasis
/--
info: 'TopComb.WreathSquareSpectral.exists_columnBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_columnBasis

#check @TopComb.WreathSquareSpectral.baseAction_infinitePowerClass
/--
info: 'TopComb.WreathSquareSpectral.baseAction_infinitePowerClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.baseAction_infinitePowerClass

#check @TopComb.WreathSquareSpectral.infinitePowerClass_pairClass
/--
info: 'TopComb.WreathSquareSpectral.infinitePowerClass_pairClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.infinitePowerClass_pairClass

#check @TopComb.WreathSquareSpectral.exists_moduleDecomposition
/--
info: 'TopComb.WreathSquareSpectral.exists_moduleDecomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquareSpectral.exists_moduleDecomposition

end TopComb.WreathSquareSpectral
