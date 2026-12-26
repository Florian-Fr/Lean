module

import TopComb.Arrangement.Deligne.Overview

/-! # Axiom audit of the library: simplicial arrangements and Deligne's theorem

Prints the principal statements of `TopComb/Arrangement/Deligne/` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/DeligneArrangements.lean`. The file imports only the
entry module of these results, not the root `TopComb`. -/

#check TopComb.Gallery.cancel_right
/-- info: 'TopComb.Gallery.cancel_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.cancel_right

#check TopComb.Gallery.cancel_left
/-- info: 'TopComb.Gallery.cancel_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.cancel_left

#check TopComb.Gallery.exists_greatest_endsWith
/-- info: 'TopComb.Gallery.exists_greatest_endsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.exists_greatest_endsWith

#check TopComb.Gallery.gmk_injective
/-- info: 'TopComb.Gallery.gmk_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.gmk_injective

#check TopComb.Gallery.exists_comp_eq_gmk
/-- info: 'TopComb.Gallery.exists_comp_eq_gmk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.exists_comp_eq_gmk

#check TopComb.Gallery.PosFrom.instLattice
/-- info: 'TopComb.Gallery.PosFrom.instLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.PosFrom.instLattice

#check TopComb.Gallery.BasedAt.instLattice
/-- info: 'TopComb.Gallery.BasedAt.instLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.BasedAt.instLattice

#check TopComb.Gallery.GalFrom.instLattice
/-- info: 'TopComb.Gallery.GalFrom.instLattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.GalFrom.instLattice

#check TopComb.Gallery.existsUnique_isNormal
/-- info: 'TopComb.Gallery.existsUnique_isNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.existsUnique_isNormal

#check TopComb.Gallery.evalList_eq_iff_normalize_eq
/-- info: 'TopComb.Gallery.evalList_eq_iff_normalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.evalList_eq_iff_normalize_eq

#check TopComb.Gallery.isMulTorsionFree_vertexGroup
/-- info: 'TopComb.Gallery.isMulTorsionFree_vertexGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.isMulTorsionFree_vertexGroup

#check TopComb.AffineArrangement.IsSimplicial.hasLocalJoins
/-- info: 'TopComb.AffineArrangement.IsSimplicial.hasLocalJoins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.hasLocalJoins

#check TopComb.AffineArrangement.isSimplicial_of_linearIndependent
/-- info: 'TopComb.AffineArrangement.isSimplicial_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isSimplicial_of_linearIndependent

#check TopComb.AffineArrangement.isSimplicial_of_finrank_le_two
/-- info: 'TopComb.AffineArrangement.isSimplicial_of_finrank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isSimplicial_of_finrank_le_two

#check TopComb.AffineArrangement.isSimplicial_pairForm_braidPairs
/-- info: 'TopComb.AffineArrangement.isSimplicial_pairForm_braidPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isSimplicial_pairForm_braidPairs

#check TopComb.AffineArrangement.IsSimplicial.localization
/-- info: 'TopComb.AffineArrangement.IsSimplicial.localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.localization

#check TopComb.AffineArrangement.IsSimplicial.restrict
/-- info: 'TopComb.AffineArrangement.IsSimplicial.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.restrict

#check TopComb.AffineArrangement.isSimplicial_reflectionGroup
/-- info: 'TopComb.AffineArrangement.isSimplicial_reflectionGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isSimplicial_reflectionGroup

#check TopComb.isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset
/-- info: 'TopComb.isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEilenbergMacLaneSpaceOne_of_contractible_arrowPoset

#check TopComb.AffineArrangement.IsSimplicial.contractibleSpace_arrowPoset
/-- info: 'TopComb.AffineArrangement.IsSimplicial.contractibleSpace_arrowPoset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.contractibleSpace_arrowPoset

#check TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne
/-- info: 'TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne

#check TopComb.AffineArrangement.IsSimplicial.isAspherical
/-- info: 'TopComb.AffineArrangement.IsSimplicial.isAspherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.isAspherical

#check TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne_complexify
/-- info: 'TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.isEilenbergMacLaneSpaceOne_complexify

#check TopComb.AffineArrangement.IsSimplicial.isAspherical_complexify
/-- info: 'TopComb.AffineArrangement.IsSimplicial.isAspherical_complexify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.isAspherical_complexify

#check TopComb.AffineArrangement.IsSimplicial.nonempty_fundamentalGroup_mulEquiv
/-- info: 'TopComb.AffineArrangement.IsSimplicial.nonempty_fundamentalGroup_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsSimplicial.nonempty_fundamentalGroup_mulEquiv

#check TopComb.Gallery.Chambers.pureArtinEquiv
/-- info: 'TopComb.Gallery.Chambers.pureArtinEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.Chambers.pureArtinEquiv

#check TopComb.Gallery.Chambers.prod_gen_eq_iff_braidEquivalent
/-- info: 'TopComb.Gallery.Chambers.prod_gen_eq_iff_braidEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.Chambers.prod_gen_eq_iff_braidEquivalent

#check TopComb.Gallery.Chambers.exists_eq_inv_mul_prod_gen
/-- info: 'TopComb.Gallery.Chambers.exists_eq_inv_mul_prod_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.Chambers.exists_eq_inv_mul_prod_gen

#check TopComb.Gallery.Chambers.artinEquiv_le_iff
/-- info: 'TopComb.Gallery.Chambers.artinEquiv_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.Chambers.artinEquiv_le_iff

#check TopComb.Gallery.Chambers.isMulTorsionFree_artinGroup
/-- info: 'TopComb.Gallery.Chambers.isMulTorsionFree_artinGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.Chambers.isMulTorsionFree_artinGroup

#check TopComb.Gallery.IsInversionCocycle.length_coxeterSystem
/-- info: 'TopComb.Gallery.IsInversionCocycle.length_coxeterSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Gallery.IsInversionCocycle.length_coxeterSystem

#check TopComb.AffineArrangement.IsRootFamily.coxeterSystem
/-- info: 'TopComb.AffineArrangement.IsRootFamily.coxeterSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsRootFamily.coxeterSystem

#check TopComb.AffineArrangement.IsRootFamily.regionEquiv
/-- info: 'TopComb.AffineArrangement.IsRootFamily.regionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsRootFamily.regionEquiv

#check TopComb.AffineArrangement.IsRootFamily.d_groupRegion
/-- info: 'TopComb.AffineArrangement.IsRootFamily.d_groupRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsRootFamily.d_groupRegion

#check TopComb.AffineArrangement.IsRootFamily.isEilenbergMacLaneSpaceOne_ker_toCoxeterGroup
/-- info: 'TopComb.AffineArrangement.IsRootFamily.isEilenbergMacLaneSpaceOne_ker_toCoxeterGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.IsRootFamily.isEilenbergMacLaneSpaceOne_ker_toCoxeterGroup

#check TopComb.AffineArrangement.isAspherical_injective
/-- info: 'TopComb.AffineArrangement.isAspherical_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isAspherical_injective

#check TopComb.AffineArrangement.isAspherical_orderedConfiguration
/-- info: 'TopComb.AffineArrangement.isAspherical_orderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isAspherical_orderedConfiguration

#check TopComb.AffineArrangement.isAspherical_unorderedConfiguration
/-- info: 'TopComb.AffineArrangement.isAspherical_unorderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isAspherical_unorderedConfiguration

#check TopComb.AffineArrangement.d_permRegion
/-- info: 'TopComb.AffineArrangement.d_permRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.d_permRegion

#check TopComb.AffineArrangement.isEilenbergMacLaneSpaceOne_pureSubgroup
/-- info: 'TopComb.AffineArrangement.isEilenbergMacLaneSpaceOne_pureSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isEilenbergMacLaneSpaceOne_pureSubgroup

#check TopComb.AffineArrangement.nonempty_fundamentalGroup_mulEquiv_pureSubgroup
/-- info: 'TopComb.AffineArrangement.nonempty_fundamentalGroup_mulEquiv_pureSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.nonempty_fundamentalGroup_mulEquiv_pureSubgroup

#check TopComb.AffineArrangement.isMulTorsionFree_braidGroup
/-- info: 'TopComb.AffineArrangement.isMulTorsionFree_braidGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AffineArrangement.isMulTorsionFree_braidGroup
