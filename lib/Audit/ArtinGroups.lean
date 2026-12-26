module

import TopComb.ArtinGroups.Overview

/-! # Axiom audit of the library: Artin groups of finite type

Prints the principal statements of `TopComb/ArtinGroups/` and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ArtinGroups.lean`. The file imports only the entry module
of these results, not the root `TopComb`. -/

#check TopComb.ArtinGroups.CoxeterArrangement.act_eq_of_le
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.act_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.act_eq_of_le

#check TopComb.ArtinGroups.CoxeterArrangement.eq_one_of_le_of_le
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.eq_one_of_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.eq_one_of_le_of_le

#check TopComb.ArtinGroups.CoxeterArrangement.contractibleSpace_orderComplex_artinPair
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.contractibleSpace_orderComplex_artinPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.contractibleSpace_orderComplex_artinPair

#check TopComb.ArtinGroups.CoxeterArrangement.nonempty_homotopyEquiv_orbitSpace
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.nonempty_homotopyEquiv_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.nonempty_homotopyEquiv_orbitSpace

#check TopComb.ArtinGroups.CoxeterArrangement.isEilenbergMacLaneSpaceOne_orbitSpace
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.isEilenbergMacLaneSpaceOne_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.isEilenbergMacLaneSpaceOne_orbitSpace

#check TopComb.ArtinGroups.CoxeterArrangement.nonempty_fundamentalGroup_orbitSpace
/-- info: 'TopComb.ArtinGroups.CoxeterArrangement.nonempty_fundamentalGroup_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.nonempty_fundamentalGroup_orbitSpace

#check TopComb.ArtinGroups.coxeterArrangement
/-- info: 'TopComb.ArtinGroups.coxeterArrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.coxeterArrangement

#check TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_reflectionGroup
/-- info: 'TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_reflectionGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_reflectionGroup

#check TopComb.ArtinGroups.nonempty_fundamentalGroup_reflectionGroup
/-- info: 'TopComb.ArtinGroups.nonempty_fundamentalGroup_reflectionGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.nonempty_fundamentalGroup_reflectionGroup

#check TopComb.ArtinGroups.braidArrangement
/-- info: 'TopComb.ArtinGroups.braidArrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.braidArrangement

#check TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_unorderedConfiguration
/-- info: 'TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_unorderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.isEilenbergMacLaneSpaceOne_unorderedConfiguration

#check TopComb.ArtinGroups.nonempty_fundamentalGroup_unorderedConfiguration
/-- info: 'TopComb.ArtinGroups.nonempty_fundamentalGroup_unorderedConfiguration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.nonempty_fundamentalGroup_unorderedConfiguration

#check TopComb.ArtinGroups.artinMonoidEquiv
/-- info: 'TopComb.ArtinGroups.artinMonoidEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.artinMonoidEquiv

#check TopComb.ArtinGroups.posLift_mul
/-- info: 'TopComb.ArtinGroups.posLift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.posLift_mul

#check TopComb.ArtinGroups.halfTurn_sq_mem_center
/-- info: 'TopComb.ArtinGroups.halfTurn_sq_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.halfTurn_sq_mem_center

#check TopComb.ArtinGroups.exists_halfTurn_sq_pow_mul
/-- info: 'TopComb.ArtinGroups.exists_halfTurn_sq_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.exists_halfTurn_sq_pow_mul

#check TopComb.ArtinGroups.halfTurn_inv_mul_mem_of_forall
/-- info: 'TopComb.ArtinGroups.halfTurn_inv_mul_mem_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.halfTurn_inv_mul_mem_of_forall

#check TopComb.ArtinGroups.existsUnique_isGarsideList
/-- info: 'TopComb.ArtinGroups.existsUnique_isGarsideList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.existsUnique_isGarsideList

#check TopComb.ArtinGroups.existsUnique_garsideNormalForm
/-- info: 'TopComb.ArtinGroups.existsUnique_garsideNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.existsUnique_garsideNormalForm

#check TopComb.ArtinGroups.exists_eq_halfTurn_pow
/-- info: 'TopComb.ArtinGroups.exists_eq_halfTurn_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.exists_eq_halfTurn_pow

#check TopComb.ArtinGroups.center_eq_zpowers_halfTurn
/-- info: 'TopComb.ArtinGroups.center_eq_zpowers_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.center_eq_zpowers_halfTurn

#check TopComb.ArtinGroups.center_eq_zpowers_halfTurn_sq
/-- info: 'TopComb.ArtinGroups.center_eq_zpowers_halfTurn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.center_eq_zpowers_halfTurn_sq

#check TopComb.ArtinGroups.nonempty_center_mulEquiv_int
/-- info: 'TopComb.ArtinGroups.nonempty_center_mulEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.nonempty_center_mulEquiv_int

#check TopComb.ArtinGroups.ArtinAlgorithm.garsideProd_eq_iff
/-- info: 'TopComb.ArtinGroups.ArtinAlgorithm.garsideProd_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.ArtinAlgorithm.garsideProd_eq_iff

#check TopComb.ArtinGroups.ArtinAlgorithm.artinWord_eq_iff
/-- info: 'TopComb.ArtinGroups.ArtinAlgorithm.artinWord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.ArtinAlgorithm.artinWord_eq_iff

#check TopComb.ArtinGroups.ArtinAlgorithm.decidableArtinWordEq
/-- info: 'TopComb.ArtinGroups.ArtinAlgorithm.decidableArtinWordEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.ArtinAlgorithm.decidableArtinWordEq

#check TopComb.ArtinGroups.coxeterBraid_pow_eq_halfTurn_sq
/-- info: 'TopComb.ArtinGroups.coxeterBraid_pow_eq_halfTurn_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.coxeterBraid_pow_eq_halfTurn_sq

#check TopComb.ArtinGroups.center_braidGroup_eq_zpowers
/-- info: 'TopComb.ArtinGroups.center_braidGroup_eq_zpowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.center_braidGroup_eq_zpowers

#check TopComb.ArtinGroups.nonempty_center_braidGroup_mulEquiv_int
/-- info: 'TopComb.ArtinGroups.nonempty_center_braidGroup_mulEquiv_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.nonempty_center_braidGroup_mulEquiv_int

#check TopComb.ArtinGroups.toBraid_eq_iff
/-- info: 'TopComb.ArtinGroups.toBraid_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.toBraid_eq_iff

#check TopComb.ArtinGroups.toBraid_three_ne
/-- info: 'TopComb.ArtinGroups.toBraid_three_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.toBraid_three_ne

#check TopComb.ArtinGroups.toBraid_three_eq
/-- info: 'TopComb.ArtinGroups.toBraid_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.toBraid_three_eq

#check TopComb.ArtinGroups.center_braidGroup_three
/-- info: 'TopComb.ArtinGroups.center_braidGroup_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.center_braidGroup_three

#check TopComb.ArtinGroups.CoxeterArrangement.exists_reflection
/--
info: 'TopComb.ArtinGroups.CoxeterArrangement.exists_reflection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.exists_reflection

#check TopComb.ArtinGroups.CoxeterArrangement.isSimplicial
/--
info: 'TopComb.ArtinGroups.CoxeterArrangement.isSimplicial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ArtinGroups.CoxeterArrangement.isSimplicial
