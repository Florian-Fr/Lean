module

import TopComb.Cohomology.BorelFormulaSubtori
import TopComb.Cohomology.BorelFormulaDimension
import TopComb.Cohomology.BorelFormulaRestriction

/-! Axiom audit for Borel's formula in tom Dieck, *Transformation Groups*, III.(4.35)–(4.40). -/

#check @TopComb.BorelFormula.CharacterProduct
/--
info: 'TopComb.BorelFormula.CharacterProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.CharacterProduct

#check @TopComb.BorelFormula.pow_eq_one
/--
info: 'TopComb.BorelFormula.pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.pow_eq_one

#check @TopComb.BorelFormula.exists_characterProduct
/--
info: 'TopComb.BorelFormula.exists_characterProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exists_characterProduct

#check @TopComb.BorelFormula.exists_characterProduct_of_global
/--
info: 'TopComb.BorelFormula.exists_characterProduct_of_global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exists_characterProduct_of_global

#check @TopComb.BorelFormula.CharacterProduct.denominator_iff_not_vanishes
/--
info: 'TopComb.BorelFormula.CharacterProduct.denominator_iff_not_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.CharacterProduct.denominator_iff_not_vanishes

#check @TopComb.BorelFormula.CharacterProduct.mem_global_iff
/--
info: 'TopComb.BorelFormula.CharacterProduct.mem_global_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.CharacterProduct.mem_global_iff

#check @TopComb.BorelFormula.CharacterProduct.mem_away_iff
/--
info: 'TopComb.BorelFormula.CharacterProduct.mem_away_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.CharacterProduct.mem_away_iff

#check @TopComb.BorelFormula.CharacterProduct.degree
/--
info: 'TopComb.BorelFormula.CharacterProduct.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.CharacterProduct.degree

#check @TopComb.BorelFormula.fixedDimension
/--
info: 'TopComb.BorelFormula.fixedDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedDimension

#check @TopComb.BorelFormula.fixedDimension_empty
/--
info: 'TopComb.BorelFormula.fixedDimension_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedDimension_empty

#check @TopComb.BorelFormula.fixedDimension_sphere
/--
info: 'TopComb.BorelFormula.fixedDimension_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedDimension_sphere

#check @TopComb.BorelFormula.fixedDimension_spec
/--
info: 'TopComb.BorelFormula.fixedDimension_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedDimension_spec

#check @TopComb.BorelFormula.fixedDimension_antitone
/--
info: 'TopComb.BorelFormula.fixedDimension_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedDimension_antitone

#check @TopComb.BorelFormula.DimensionFormula.integer
/--
info: 'TopComb.BorelFormula.DimensionFormula.integer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.DimensionFormula.integer

#check @TopComb.BorelFormula.exterior_sub_pow
/--
info: 'TopComb.BorelFormula.exterior_sub_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exterior_sub_pow

#check @TopComb.BorelFormula.exterior_nilpotent
/--
info: 'TopComb.BorelFormula.exterior_nilpotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exterior_nilpotent

#check @TopComb.BorelFormula.Projection
/--
info: 'TopComb.BorelFormula.Projection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Projection

#check @TopComb.BorelFormula.polynomial
/--
info: 'TopComb.BorelFormula.polynomial' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.polynomial

#check @TopComb.BorelFormula.exterior
/--
info: 'TopComb.BorelFormula.exterior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exterior

#check @TopComb.BorelFormula.Cokernel
/--
info: 'TopComb.BorelFormula.Cokernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Cokernel

#check @TopComb.BorelFormula.residue
/--
info: 'TopComb.BorelFormula.residue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.residue

#check @TopComb.BorelFormula.residue_eq_zero_iff
/--
info: 'TopComb.BorelFormula.residue_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.residue_eq_zero_iff

#check @TopComb.BorelFormula.residue_self
/--
info: 'TopComb.BorelFormula.residue_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.residue_self

#check @TopComb.BorelFormula.Projection.dvd_of_residue_zero
/--
info: 'TopComb.BorelFormula.Projection.dvd_of_residue_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Projection.dvd_of_residue_zero

#check @TopComb.BorelFormula.Projection.vanishing_iff
/--
info: 'TopComb.BorelFormula.Projection.vanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Projection.vanishing_iff

#check @TopComb.BorelFormula.Forms
/--
info: 'TopComb.BorelFormula.Forms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms

#check @TopComb.BorelFormula.totalDegree_associated
/--
info: 'TopComb.BorelFormula.totalDegree_associated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.totalDegree_associated

#check @TopComb.BorelFormula.Forms.prime
/--
info: 'TopComb.BorelFormula.Forms.prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.prime

#check @TopComb.BorelFormula.Forms.global
/--
info: 'TopComb.BorelFormula.Forms.global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.global

#check @TopComb.BorelFormula.Forms.away
/--
info: 'TopComb.BorelFormula.Forms.away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.away

#check @TopComb.BorelFormula.Forms.mem_away
/--
info: 'TopComb.BorelFormula.Forms.mem_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.mem_away

#check @TopComb.BorelFormula.Forms.mem_global
/--
info: 'TopComb.BorelFormula.Forms.mem_global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.mem_global

#check @TopComb.BorelFormula.Forms.form_mem_away_iff
/--
info: 'TopComb.BorelFormula.Forms.form_mem_away_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.form_mem_away_iff

#check @TopComb.BorelFormula.Forms.global_of_dvd
/--
info: 'TopComb.BorelFormula.Forms.global_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.global_of_dvd

#check @TopComb.BorelFormula.Forms.away_of_dvd
/--
info: 'TopComb.BorelFormula.Forms.away_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.away_of_dvd

#check @TopComb.BorelFormula.Forms.product
/--
info: 'TopComb.BorelFormula.Forms.product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product

#check @TopComb.BorelFormula.Forms.product_add
/--
info: 'TopComb.BorelFormula.Forms.product_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product_add

#check @TopComb.BorelFormula.Forms.product_single
/--
info: 'TopComb.BorelFormula.Forms.product_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product_single

#check @TopComb.BorelFormula.Forms.product_ne
/--
info: 'TopComb.BorelFormula.Forms.product_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product_ne

#check @TopComb.BorelFormula.Forms.product_degree
/--
info: 'TopComb.BorelFormula.Forms.product_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product_degree

#check @TopComb.BorelFormula.Forms.mem_global_iff
/--
info: 'TopComb.BorelFormula.Forms.mem_global_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.mem_global_iff

#check @TopComb.BorelFormula.Forms.product_away
/--
info: 'TopComb.BorelFormula.Forms.product_away' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.product_away

#check @TopComb.BorelFormula.Forms.pow_dvd_product_iff
/--
info: 'TopComb.BorelFormula.Forms.pow_dvd_product_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.pow_dvd_product_iff

#check @TopComb.BorelFormula.Forms.distinct_multiplicities
/--
info: 'TopComb.BorelFormula.Forms.distinct_multiplicities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Forms.distinct_multiplicities

#check @TopComb.BorelFormula.cup
/--
info: 'TopComb.BorelFormula.cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.cup

#check @TopComb.BorelFormula.PolynomialPart
/--
info: 'TopComb.BorelFormula.PolynomialPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.PolynomialPart

#check @TopComb.BorelFormula.GysinKernel
/--
info: 'TopComb.BorelFormula.GysinKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.GysinKernel

#check @TopComb.BorelFormula.PolynomialPart.of_product
/--
info: 'TopComb.BorelFormula.PolynomialPart.of_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.PolynomialPart.of_product

#check @TopComb.BorelFormula.PolynomialPart.of_powers
/--
info: 'TopComb.BorelFormula.PolynomialPart.of_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.PolynomialPart.of_powers

#check @TopComb.BorelFormula.GysinKernel.dvd
/--
info: 'TopComb.BorelFormula.GysinKernel.dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.GysinKernel.dvd

#check @TopComb.BorelFormula.PolynomialPart.local_factor
/--
info: 'TopComb.BorelFormula.PolynomialPart.local_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.PolynomialPart.local_factor

#check @TopComb.BorelFormula.DimensionFormula
/--
info: 'TopComb.BorelFormula.DimensionFormula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.DimensionFormula

#check @TopComb.BorelFormula.PolynomialPart.dimension_formula
/--
info: 'TopComb.BorelFormula.PolynomialPart.dimension_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.PolynomialPart.dimension_formula

#check @TopComb.BorelFormula.DimensionFormula.sum
/--
info: 'TopComb.BorelFormula.DimensionFormula.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.DimensionFormula.sum

#check @TopComb.BorelFormula.exists_power_vanishesOn_fixed
/--
info: 'TopComb.BorelFormula.exists_power_vanishesOn_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exists_power_vanishesOn_fixed

#check @TopComb.BorelFormula.vanishes_after_denominator
/--
info: 'TopComb.BorelFormula.vanishes_after_denominator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.vanishes_after_denominator

#check @TopComb.BorelFormula.global_of_gysin
/--
info: 'TopComb.BorelFormula.global_of_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.global_of_gysin

#check @TopComb.BorelFormula.local_of_gysin
/--
info: 'TopComb.BorelFormula.local_of_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.local_of_gysin

#check @TopComb.BorelFormula.formula_of_gysin
/--
info: 'TopComb.BorelFormula.formula_of_gysin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.formula_of_gysin

#check @TopComb.BorelFormula.Hyperplane
/--
info: 'TopComb.BorelFormula.Hyperplane' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Hyperplane

#check @TopComb.BorelFormula.card_cyclic
/--
info: 'TopComb.BorelFormula.card_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.card_cyclic

#check @TopComb.BorelFormula.character_surjective
/--
info: 'TopComb.BorelFormula.character_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.character_surjective

#check @TopComb.BorelFormula.index_ker_character
/--
info: 'TopComb.BorelFormula.index_ker_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.index_ker_character

#check @TopComb.BorelFormula.Hyperplane.character
/--
info: 'TopComb.BorelFormula.Hyperplane.character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Hyperplane.character

#check @TopComb.BorelFormula.Hyperplane.ker_character
/--
info: 'TopComb.BorelFormula.Hyperplane.ker_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Hyperplane.ker_character

#check @TopComb.BorelFormula.Hyperplane.character_ne_one
/--
info: 'TopComb.BorelFormula.Hyperplane.character_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Hyperplane.character_ne_one

#check @TopComb.BorelFormula.functional
/--
info: 'TopComb.BorelFormula.functional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.functional

#check @TopComb.BorelFormula.functional_apply
/--
info: 'TopComb.BorelFormula.functional_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.functional_apply

#check @TopComb.BorelFormula.form
/--
info: 'TopComb.BorelFormula.form' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form

#check @TopComb.BorelFormula.form_homogeneous
/--
info: 'TopComb.BorelFormula.form_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_homogeneous

#check @TopComb.BorelFormula.eval_form
/--
info: 'TopComb.BorelFormula.eval_form' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.eval_form

#check @TopComb.BorelFormula.eval_form_eq_zero
/--
info: 'TopComb.BorelFormula.eval_form_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.eval_form_eq_zero

#check @TopComb.BorelFormula.form_ne
/--
info: 'TopComb.BorelFormula.form_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_ne

#check @TopComb.BorelFormula.exists_form
/--
info: 'TopComb.BorelFormula.exists_form' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exists_form

#check @TopComb.BorelFormula.form_dvd_iff
/--
info: 'TopComb.BorelFormula.form_dvd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_dvd_iff

#check @TopComb.BorelFormula.form_associated_iff
/--
info: 'TopComb.BorelFormula.form_associated_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_associated_iff

#check @TopComb.BorelFormula.hyperplaneForms
/--
info: 'TopComb.BorelFormula.hyperplaneForms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.hyperplaneForms

#check @TopComb.BorelFormula.hyperplane_zeros
/--
info: 'TopComb.BorelFormula.hyperplane_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.hyperplane_zeros

#check @TopComb.BorelFormula.form_mem_global_iff
/--
info: 'TopComb.BorelFormula.form_mem_global_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_mem_global_iff

#check @TopComb.BorelFormula.form_mem_away_iff
/--
info: 'TopComb.BorelFormula.form_mem_away_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.form_mem_away_iff

#check @TopComb.BorelFormula.hyperplane_global
/--
info: 'TopComb.BorelFormula.hyperplane_global' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.hyperplane_global

#check @TopComb.BorelFormula.global_vanishing_iff
/--
info: 'TopComb.BorelFormula.global_vanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.global_vanishing_iff

#check @TopComb.BorelFormula.away_vanishing_iff
/--
info: 'TopComb.BorelFormula.away_vanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.away_vanishing_iff

#check @TopComb.BorelFormula.powers_vanishing_iff
/--
info: 'TopComb.BorelFormula.powers_vanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.powers_vanishing_iff

#check @TopComb.BorelFormula.Comparison
/--
info: 'TopComb.BorelFormula.Comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison

#check @TopComb.BorelFormula.Comparison.multiplicity_iff
/--
info: 'TopComb.BorelFormula.Comparison.multiplicity_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison.multiplicity_iff

#check @TopComb.BorelFormula.Comparison.factors
/--
info: 'TopComb.BorelFormula.Comparison.factors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison.factors

#check @TopComb.BorelFormula.Comparison.degrees
/--
info: 'TopComb.BorelFormula.Comparison.degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison.degrees

#check @TopComb.BorelFormula.Comparison.formula
/--
info: 'TopComb.BorelFormula.Comparison.formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison.formula

#check @TopComb.BorelFormula.Comparison.formula_fintype
/--
info: 'TopComb.BorelFormula.Comparison.formula_fintype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Comparison.formula_fintype

#check @TopComb.BorelFormula.Extends
/--
info: 'TopComb.BorelFormula.Extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Extends

#check @TopComb.BorelFormula.EulerImage
/--
info: 'TopComb.BorelFormula.EulerImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.EulerImage

#check @TopComb.BorelFormula.EulerImage.dvd
/--
info: 'TopComb.BorelFormula.EulerImage.dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.EulerImage.dvd

#check @TopComb.BorelFormula.Extends.restrict
/--
info: 'TopComb.BorelFormula.Extends.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Extends.restrict

#check @TopComb.BorelFormula.Extends.after_denominator
/--
info: 'TopComb.BorelFormula.Extends.after_denominator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Extends.after_denominator

#check @TopComb.BorelFormula.fixedInclusion
/--
info: 'TopComb.BorelFormula.fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.fixedInclusion

#check @TopComb.BorelFormula.exists_fixed_power_extension
/--
info: 'TopComb.BorelFormula.exists_fixed_power_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.exists_fixed_power_extension

#check @TopComb.BorelFormula.formula_of_restriction
/--
info: 'TopComb.BorelFormula.formula_of_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.formula_of_restriction

#check @TopComb.BorelFormula.surjective_of_not_le
/--
info: 'TopComb.BorelFormula.surjective_of_not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.surjective_of_not_le

#check @TopComb.BorelFormula.ShiftedSphere.of_homeomorph
/--
info: 'TopComb.BorelFormula.ShiftedSphere.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.ShiftedSphere.of_homeomorph

#check @TopComb.BorelFormula.torus_formula_on_fixed
/--
info: 'TopComb.BorelFormula.torus_formula_on_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.torus_formula_on_fixed

#check @TopComb.BorelFormula.torus_formula_subtori
/--
info: 'TopComb.BorelFormula.torus_formula_subtori' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.torus_formula_subtori

#check @TopComb.BorelFormula.Subtorus
/--
info: 'TopComb.BorelFormula.Subtorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.Subtorus

#check @TopComb.BorelFormula.weightForm
/--
info: 'TopComb.BorelFormula.weightForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weightForm

#check @TopComb.BorelFormula.eval_weightForm
/--
info: 'TopComb.BorelFormula.eval_weightForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.eval_weightForm

#check @TopComb.BorelFormula.weightForm_ne
/--
info: 'TopComb.BorelFormula.weightForm_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weightForm_ne

#check @TopComb.BorelFormula.weightForm_smul
/--
info: 'TopComb.BorelFormula.weightForm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weightForm_smul

#check @TopComb.BorelFormula.weightForm_dvd_iff
/--
info: 'TopComb.BorelFormula.weightForm_dvd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weightForm_dvd_iff

#check @TopComb.BorelFormula.weight
/--
info: 'TopComb.BorelFormula.weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weight

#check @TopComb.BorelFormula.weight_primitive
/--
info: 'TopComb.BorelFormula.weight_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weight_primitive

#check @TopComb.BorelFormula.weight_ker
/--
info: 'TopComb.BorelFormula.weight_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.weight_ker

#check @TopComb.BorelFormula.torusForms
/--
info: 'TopComb.BorelFormula.torusForms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.torusForms

#check @TopComb.BorelFormula.ShiftedSphere
/--
info: 'TopComb.BorelFormula.ShiftedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.ShiftedSphere

#check @TopComb.BorelFormula.ShiftedSphere.eq
/--
info: 'TopComb.BorelFormula.ShiftedSphere.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.ShiftedSphere.eq

#check @TopComb.BorelFormula.ShiftedSphere.nonempty_iff
/--
info: 'TopComb.BorelFormula.ShiftedSphere.nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.ShiftedSphere.nonempty_iff

#check @TopComb.BorelFormula.torus_formula
/--
info: 'TopComb.BorelFormula.torus_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelFormula.torus_formula
