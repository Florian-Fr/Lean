module

import TopComb.Arrangement.Regions

/-!
# Axiom audit: complements of subspace arrangements

The statements of the results on the cohomology of the complement of a subspace arrangement, the
formula of Goresky and MacPherson, the sums of the Betti numbers, and the regions of a real
hyperplane arrangement, and a check that they depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
-/

#check TopComb.realizationHomeomorphConeLink
/--
info: 'TopComb.realizationHomeomorphConeLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationHomeomorphConeLink

#check TopComb.chainConeHomeomorph
/--
info: 'TopComb.chainConeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainConeHomeomorph

#check TopComb.nonempty_chainConeCohomologyEquiv
/--
info: 'TopComb.nonempty_chainConeCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_chainConeCohomologyEquiv

#check TopComb.FlatSystem.isCompact_model
/--
info: 'TopComb.FlatSystem.isCompact_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.isCompact_model

#check TopComb.FlatSystem.bijective_cohomologyMap_part
/--
info: 'TopComb.FlatSystem.bijective_cohomologyMap_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.bijective_cohomologyMap_part

#check TopComb.FlatSystem.stratumHomeomorph
/--
info: 'TopComb.FlatSystem.stratumHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.stratumHomeomorph

#check TopComb.FlatSystem.nonempty_stratumEquiv
/--
info: 'TopComb.FlatSystem.nonempty_stratumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_stratumEquiv

#check TopComb.FlatSystem.nonempty_unionPartEquiv
/--
info: 'TopComb.FlatSystem.nonempty_unionPartEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_unionPartEquiv

#check TopComb.FlatSystem.nonempty_homology_equiv_of_pos
/--
info: 'TopComb.FlatSystem.nonempty_homology_equiv_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_homology_equiv_of_pos

#check TopComb.FlatSystem.nonempty_homology_zero_equiv
/--
info: 'TopComb.FlatSystem.nonempty_homology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_homology_zero_equiv

#check TopComb.nonempty_homotopyEquiv_of_homology
/--
info: 'TopComb.nonempty_homotopyEquiv_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_of_homology

#check TopComb.nonempty_homComplex_homology_equiv
/--
info: 'TopComb.nonempty_homComplex_homology_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homComplex_homology_equiv

#check TopComb.homAugCellChainsIso
/--
info: 'TopComb.homAugCellChainsIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homAugCellChainsIso

#check TopComb.bijective_chainPairing
/--
info: 'TopComb.bijective_chainPairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_chainPairing

#check TopComb.nonempty_homComplex_reversedCochains_equiv
/--
info: 'TopComb.nonempty_homComplex_reversedCochains_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homComplex_reversedCochains_equiv

#check TopComb.homPiComplexHomologyEquiv
/--
info: 'TopComb.homPiComplexHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPiComplexHomologyEquiv

#check TopComb.nonempty_cellHomology_zero_equiv
/--
info: 'TopComb.nonempty_cellHomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cellHomology_zero_equiv

#check TopComb.FlatSystem.nonempty_reducedHomology_equiv
/--
info: 'TopComb.FlatSystem.nonempty_reducedHomology_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_reducedHomology_equiv

#check TopComb.FlatSystem.nonempty_augCellCohomology_complement_equiv
/--
info: 'TopComb.FlatSystem.nonempty_augCellCohomology_complement_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlatSystem.nonempty_augCellCohomology_complement_equiv

#check TopComb.nonempty_reducedCohomology_equiv_of_ne_top
/--
info: 'TopComb.nonempty_reducedCohomology_equiv_of_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedCohomology_equiv_of_ne_top

#check TopComb.nonempty_reducedCohomology_arrangementComplement_equiv
/--
info: 'TopComb.nonempty_reducedCohomology_arrangementComplement_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedCohomology_arrangementComplement_equiv

#check TopComb.nonempty_homology_arrangementComplement_equiv
/--
info: 'TopComb.nonempty_homology_arrangementComplement_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_arrangementComplement_equiv

#check TopComb.nonempty_homology_zero_arrangementComplement_equiv
/--
info: 'TopComb.nonempty_homology_zero_arrangementComplement_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_zero_arrangementComplement_equiv

#check TopComb.nonempty_augCellHomology_neg_one_equiv
/--
info: 'TopComb.nonempty_augCellHomology_neg_one_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_augCellHomology_neg_one_equiv

#check TopComb.subsingleton_augCellHomology_of_isEmpty
/--
info: 'TopComb.subsingleton_augCellHomology_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_augCellHomology_of_isEmpty

#check TopComb.nonempty_augCellHomology_succ_equiv
/--
info: 'TopComb.nonempty_augCellHomology_succ_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_augCellHomology_succ_equiv

#check TopComb.nonempty_augCellHomology_zero_equiv
/--
info: 'TopComb.nonempty_augCellHomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_augCellHomology_zero_equiv

#check TopComb.nonempty_reducedCohomology_succ_equiv
/--
info: 'TopComb.nonempty_reducedCohomology_succ_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedCohomology_succ_equiv

#check TopComb.nonempty_reducedCohomology_zero_equiv
/--
info: 'TopComb.nonempty_reducedCohomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedCohomology_zero_equiv

#check TopComb.bettiNumber_arrangementComplement_eq
/--
info: 'TopComb.bettiNumber_arrangementComplement_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_arrangementComplement_eq

#check TopComb.bettiNumber_int_arrangementComplement_eq
/--
info: 'TopComb.bettiNumber_int_arrangementComplement_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_int_arrangementComplement_eq

#check TopComb.finsum_bettiNumber_arrangementComplement
/--
info: 'TopComb.finsum_bettiNumber_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_arrangementComplement

#check TopComb.finsum_bettiNumber_int_arrangementComplement
/--
info: 'TopComb.finsum_bettiNumber_int_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_int_arrangementComplement

#check TopComb.finsum_bettiNumber_eq_of_orderIso
/--
info: 'TopComb.finsum_bettiNumber_eq_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_eq_of_orderIso

#check TopComb.finsum_bettiNumber_int_eq_of_orderIso
/--
info: 'TopComb.finsum_bettiNumber_int_eq_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_int_eq_of_orderIso

#check TopComb.finsum_bettiNumber_complexify
/--
info: 'TopComb.finsum_bettiNumber_complexify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_complexify

#check TopComb.finsum_bettiNumber_int_complexify
/--
info: 'TopComb.finsum_bettiNumber_int_complexify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_int_complexify

#check TopComb.image_connectedComponent_eq_arrangementRegion
/--
info: 'TopComb.image_connectedComponent_eq_arrangementRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_connectedComponent_eq_arrangementRegion

#check TopComb.nonempty_homotopyEquiv_range_arrangementSigns
/--
info: 'TopComb.nonempty_homotopyEquiv_range_arrangementSigns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_range_arrangementSigns

#check TopComb.connectedComponent_arrangementComplement
/--
info: 'TopComb.connectedComponent_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponent_arrangementComplement

#check TopComb.finite_connectedComponents_arrangementComplement
/--
info: 'TopComb.finite_connectedComponents_arrangementComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_connectedComponents_arrangementComplement

#check TopComb.bettiNumber_hyperplaneComplement
/--
info: 'TopComb.bettiNumber_hyperplaneComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bettiNumber_hyperplaneComplement

#check TopComb.finsum_bettiNumber_hyperplaneComplement
/--
info: 'TopComb.finsum_bettiNumber_hyperplaneComplement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_hyperplaneComplement

#check TopComb.finsum_bettiNumber_complexify_eq_natCard
/--
info: 'TopComb.finsum_bettiNumber_complexify_eq_natCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_complexify_eq_natCard

#check TopComb.finsum_bettiNumber_int_complexify_eq_natCard
/--
info: 'TopComb.finsum_bettiNumber_int_complexify_eq_natCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_int_complexify_eq_natCard

#check TopComb.isCoatom_braidArrangement
/--
info: 'TopComb.isCoatom_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCoatom_braidArrangement

#check TopComb.finsum_bettiNumber_braidArrangement
/--
info: 'TopComb.finsum_bettiNumber_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_braidArrangement

#check TopComb.finsum_bettiNumber_int_braidArrangement
/--
info: 'TopComb.finsum_bettiNumber_int_braidArrangement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_bettiNumber_int_braidArrangement
