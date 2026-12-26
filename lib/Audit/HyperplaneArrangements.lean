module

import TopComb.Arrangement.HyperplaneOverview

/-! # Axiom audit of the library: hyperplane arrangements

Prints the principal statements of `TopComb/Arrangement/Zaslavsky/`, `TopComb/Arrangement/Salvetti/`
and `TopComb/Arrangement/Poincare/` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HyperplaneArrangements.lean`. The file imports only the
entry module of these results, not the root `TopComb`. -/

#check TopComb.AffineArrangement.charPolyOn_insert
/-- info: 'TopComb.AffineArrangement.charPolyOn_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.charPolyOn_insert

#check TopComb.AffineArrangement.ncard_regions
/-- info: 'TopComb.AffineArrangement.ncard_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_regions

#check TopComb.AffineArrangement.ncard_regions_eq_natAbs
/-- info: 'TopComb.AffineArrangement.ncard_regions_eq_natAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_regions_eq_natAbs

#check TopComb.AffineArrangement.ncard_boundedRegions
/-- info: 'TopComb.AffineArrangement.ncard_boundedRegions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_boundedRegions

#check TopComb.AffineArrangement.ncard_boundedRegions_eq_natAbs
/-- info: 'TopComb.AffineArrangement.ncard_boundedRegions_eq_natAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_boundedRegions_eq_natAbs

#check TopComb.AffineArrangement.IntersectionPoset.mu_eq_sum
/-- info: 'TopComb.AffineArrangement.IntersectionPoset.mu_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IntersectionPoset.mu_eq_sum

#check TopComb.AffineArrangement.charPoly_eq_sum_mu
/-- info: 'TopComb.AffineArrangement.charPoly_eq_sum_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.charPoly_eq_sum_mu

#check TopComb.AffineArrangement.sum_charPoly_restriction
/-- info: 'TopComb.AffineArrangement.sum_charPoly_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.sum_charPoly_restriction

#check TopComb.AffineArrangement.affineSpan_faceSet
/-- info: 'TopComb.AffineArrangement.affineSpan_faceSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.affineSpan_faceSet

#check TopComb.AffineArrangement.ncard_faces_dim
/-- info: 'TopComb.AffineArrangement.ncard_faces_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_faces_dim

#check TopComb.AffineArrangement.ncard_faces_dim_eq_sum_mu
/-- info: 'TopComb.AffineArrangement.ncard_faces_dim_eq_sum_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_faces_dim_eq_sum_mu

#check TopComb.AffineArrangement.sum_faces_neg_one_pow
/-- info: 'TopComb.AffineArrangement.sum_faces_neg_one_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.sum_faces_neg_one_pow

#check TopComb.AffineArrangement.bijective_regionOfComponent
/-- info: 'TopComb.AffineArrangement.bijective_regionOfComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.bijective_regionOfComponent

#check TopComb.AffineArrangement.natCard_connectedComponents_complement
/-- info: 'TopComb.AffineArrangement.natCard_connectedComponents_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.natCard_connectedComponents_complement

#check TopComb.AffineArrangement.ncard_isBounded_connectedComponents
/-- info: 'TopComb.AffineArrangement.ncard_isBounded_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_isBounded_connectedComponents

#check TopComb.AffineArrangement.isGeneralPosition_momentForm
/-- info: 'TopComb.AffineArrangement.isGeneralPosition_momentForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isGeneralPosition_momentForm

#check TopComb.AffineArrangement.IsGeneralPosition.ncard_regions
/-- info: 'TopComb.AffineArrangement.IsGeneralPosition.ncard_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsGeneralPosition.ncard_regions

#check TopComb.AffineArrangement.IsGeneralPosition.ncard_boundedRegions
/-- info: 'TopComb.AffineArrangement.IsGeneralPosition.ncard_boundedRegions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsGeneralPosition.ncard_boundedRegions

#check TopComb.AffineArrangement.eval_charPoly_graphForm
/-- info: 'TopComb.AffineArrangement.eval_charPoly_graphForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.eval_charPoly_graphForm

#check TopComb.AffineArrangement.charPoly_braidForm
/-- info: 'TopComb.AffineArrangement.charPoly_braidForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.charPoly_braidForm

#check TopComb.AffineArrangement.ncard_regions_braidForm
/-- info: 'TopComb.AffineArrangement.ncard_regions_braidForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.ncard_regions_braidForm

#check TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset
/-- info: 'TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_poset

#check TopComb.AffineArrangement.closure_faceSet
/-- info: 'TopComb.AffineArrangement.closure_faceSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.closure_faceSet

#check TopComb.AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet
/-- info: 'TopComb.AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet

#check TopComb.AffineArrangement.contractibleSpace_orderComplex_face
/-- info: 'TopComb.AffineArrangement.contractibleSpace_orderComplex_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.contractibleSpace_orderComplex_face

#check TopComb.AffineArrangement.nonempty_homotopyEquiv_leadingStratum
/-- info: 'TopComb.AffineArrangement.nonempty_homotopyEquiv_leadingStratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_homotopyEquiv_leadingStratum

#check TopComb.AffineArrangement.SalvettiPoset.iciOrderIso
/-- info: 'TopComb.AffineArrangement.SalvettiPoset.iciOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.SalvettiPoset.iciOrderIso

#check TopComb.AffineArrangement.nonempty_salvettiPoset_orderIso
/-- info: 'TopComb.AffineArrangement.nonempty_salvettiPoset_orderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_salvettiPoset_orderIso

#check TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset
/-- info: 'TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset

#check TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset_complexify
/-- info: 'TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_homotopyEquiv_salvettiPoset_complexify

#check TopComb.nonempty_configurationCell_orderIso
/-- info: 'TopComb.nonempty_configurationCell_orderIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_configurationCell_orderIso

#check TopComb.nonempty_homotopyEquiv_configurationCell
/-- info: 'TopComb.nonempty_homotopyEquiv_configurationCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_configurationCell

#check TopComb.nonempty_homotopyEquiv_configurationCell_euclidean
/-- info: 'TopComb.nonempty_homotopyEquiv_configurationCell_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_configurationCell_euclidean

#check TopComb.nonempty_homotopyEquiv_configurationCell_complex
/-- info: 'TopComb.nonempty_homotopyEquiv_configurationCell_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_configurationCell_complex

#check TopComb.AffineArrangement.exists_homeomorph_sphere
/-- info: 'TopComb.AffineArrangement.exists_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.exists_homeomorph_sphere

#check TopComb.AffineArrangement.exists_homeomorph_closedCell
/-- info: 'TopComb.AffineArrangement.exists_homeomorph_closedCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.exists_homeomorph_closedCell

#check TopComb.AffineArrangement.faceOrderIsoCovector
/-- info: 'TopComb.AffineArrangement.faceOrderIsoCovector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.faceOrderIsoCovector

#check TopComb.isAtomistic_intersectionLattice
/-- info: 'TopComb.isAtomistic_intersectionLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAtomistic_intersectionLattice

#check TopComb.isUpperModularLattice_intersectionLattice
/-- info: 'TopComb.isUpperModularLattice_intersectionLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUpperModularLattice_intersectionLattice

#check TopComb.height_intersectionLattice
/-- info: 'TopComb.height_intersectionLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_intersectionLattice

#check TopComb.AffineArrangement.coeff_charPoly_centralForms
/-- info: 'TopComb.AffineArrangement.coeff_charPoly_centralForms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.coeff_charPoly_centralForms

#check TopComb.finrank_augCellHomology_Ioo
/-- info: 'TopComb.finrank_augCellHomology_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_augCellHomology_Ioo

#check TopComb.bettiNumber_hyperplaneComplement_eq_sum
/-- info: 'TopComb.bettiNumber_hyperplaneComplement_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_hyperplaneComplement_eq_sum

#check TopComb.AffineArrangement.bettiNumber_eq_coeff_charPoly
/-- info: 'TopComb.AffineArrangement.bettiNumber_eq_coeff_charPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.bettiNumber_eq_coeff_charPoly

#check TopComb.AffineArrangement.bettiNumber_complexify_eq_coeff_charPoly
/-- info: 'TopComb.AffineArrangement.bettiNumber_complexify_eq_coeff_charPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.bettiNumber_complexify_eq_coeff_charPoly

#check TopComb.bettiNumber_braidArrangement_eq_coeff
/-- info: 'TopComb.bettiNumber_braidArrangement_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_braidArrangement_eq_coeff

#check TopComb.bettiNumber_braidArrangement_three
/-- info: 'TopComb.bettiNumber_braidArrangement_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_braidArrangement_three
