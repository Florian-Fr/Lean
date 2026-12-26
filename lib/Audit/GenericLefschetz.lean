module

import TopComb.GenericLefschetz.Overview

/-! Lefschetz theorems for triangulated spheres beyond positivity: anisotropy in characteristic two
and zero, the generic Lefschetz theorem, Hall–Laman relations, biased Poincaré duality. -/

#check TopComb.GenericLefschetz.IsNondegenerateOn.exists_mul_ne_zero_of_ideal
/--
info: 'TopComb.GenericLefschetz.IsNondegenerateOn.exists_mul_ne_zero_of_ideal' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.IsNondegenerateOn.exists_mul_ne_zero_of_ideal

#check TopComb.GenericLefschetz.nondegenerate_restrict_iff
/--
info: 'TopComb.GenericLefschetz.nondegenerate_restrict_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.nondegenerate_restrict_iff

#check TopComb.GenericLefschetz.IsAnisotropicFamily.isNondegenerateOn
/--
info: 'TopComb.GenericLefschetz.IsAnisotropicFamily.isNondegenerateOn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.IsAnisotropicFamily.isNondegenerateOn

#check TopComb.GenericLefschetz.IsLefschetzAlgebra.bijective_lefschetzMap
/--
info: 'TopComb.GenericLefschetz.IsLefschetzAlgebra.bijective_lefschetzMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.IsLefschetzAlgebra.bijective_lefschetzMap

#check TopComb.GenericLefschetz.IsLefschetzAlgebra.exists_mul_ne_zero
/--
info: 'TopComb.GenericLefschetz.IsLefschetzAlgebra.exists_mul_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.IsLefschetzAlgebra.exists_mul_ne_zero

#check TopComb.GenericLefschetz.IsLefschetzAlgebra.isNondegenerateOn_annihilator
/--
info: 'TopComb.GenericLefschetz.IsLefschetzAlgebra.isNondegenerateOn_annihilator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.IsLefschetzAlgebra.isNondegenerateOn_annihilator

#check TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo
/--
info: 'TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isAnisotropicFamily_of_charTwo

#check TopComb.GenericLefschetz.isLefschetzAlgebra_of_isGorensteinStar
/--
info: 'TopComb.GenericLefschetz.isLefschetzAlgebra_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isLefschetzAlgebra_of_isGorensteinStar

#check TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize
/--
info: 'TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isAnisotropicFamily_of_specialize

#check TopComb.GenericLefschetz.isGorensteinStar_genericField
/--
info: 'TopComb.GenericLefschetz.isGorensteinStar_genericField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isGorensteinStar_genericField

#check TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero
/--
info: 'TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isAnisotropicFamily_of_charZero

#check TopComb.GenericLefschetz.isLefschetzAlgebra_genericMatrix
/--
info: 'TopComb.GenericLefschetz.isLefschetzAlgebra_genericMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.isLefschetzAlgebra_genericMatrix

#check TopComb.GenericLefschetz.squarefreeIdeal_inf_gradedPiece
/--
info: 'TopComb.GenericLefschetz.squarefreeIdeal_inf_gradedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.squarefreeIdeal_inf_gradedPiece

#check TopComb.GenericLefschetz.holdsGenerically_isNondegenerateOn
/--
info: 'TopComb.GenericLefschetz.holdsGenerically_isNondegenerateOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.holdsGenerically_isNondegenerateOn

#check TopComb.GenericLefschetz.holdsGenerically_hasHallLamanRelations
/--
info: 'TopComb.GenericLefschetz.holdsGenerically_hasHallLamanRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.holdsGenerically_hasHallLamanRelations

#check TopComb.GenericLefschetz.exists_polynomial_of_isAnisotropicFamily
/--
info: 'TopComb.GenericLefschetz.exists_polynomial_of_isAnisotropicFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_polynomial_of_isAnisotropicFamily

#check TopComb.GenericLefschetz.exists_polynomial_rat
/--
info: 'TopComb.GenericLefschetz.exists_polynomial_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_polynomial_rat

#check TopComb.GenericLefschetz.exists_polynomial_zmod_two
/--
info: 'TopComb.GenericLefschetz.exists_polynomial_zmod_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_polynomial_zmod_two

#check TopComb.GenericLefschetz.exists_polynomial_of_infinite
/--
info: 'TopComb.GenericLefschetz.exists_polynomial_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_polynomial_of_infinite

#check TopComb.GenericLefschetz.exists_isOpen_dense_of_polynomial
/--
info: 'TopComb.GenericLefschetz.exists_isOpen_dense_of_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_isOpen_dense_of_polynomial

#check TopComb.GenericLefschetz.exists_isOpen_dense_hasHallLamanRelations
/--
info: 'TopComb.GenericLefschetz.exists_isOpen_dense_hasHallLamanRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_isOpen_dense_hasHallLamanRelations

#check TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar
/--
info: 'TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar

#check TopComb.GenericLefschetz.biasedPoincareDuality_of_isGorensteinStar
/--
info: 'TopComb.GenericLefschetz.biasedPoincareDuality_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.biasedPoincareDuality_of_isGorensteinStar

#check TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere
/--
info: 'TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere

#check TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere
/--
info: 'TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere

#check TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere
/--
info: 'TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere

#check TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere
/--
info: 'TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere

#check TopComb.GenericLefschetz.exists_isOpen_dense_quadrilateral
/--
info: 'TopComb.GenericLefschetz.exists_isOpen_dense_quadrilateral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.exists_isOpen_dense_quadrilateral

#check TopComb.GenericLefschetz.spansFace_quadrilateralForms
/--
info: 'TopComb.GenericLefschetz.spansFace_quadrilateralForms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.spansFace_quadrilateralForms

#check TopComb.GenericLefschetz.not_separatingLeft_quadrilateral
/--
info: 'TopComb.GenericLefschetz.not_separatingLeft_quadrilateral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GenericLefschetz.not_separatingLeft_quadrilateral
