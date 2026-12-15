module

import TopComb.Smith.Transfer

/-!
# Axiom audit for the transfer of a regular action

Section III.2 of Bredon's *Introduction to Compact Transformation Groups* (`Smith/Transfer.lean`):
Lemma III.2.1, the transfer `μ`, (2.2), (2.3), Theorem III.2.4, (2.5), (2.6) and naturality.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.orbitCell
#check @TopComb.Smith.liftCell
#check @TopComb.Smith.descendMap
#check @TopComb.Smith.normMap
#check @TopComb.Smith.transferChainMap
#check @TopComb.Smith.transferChainComplexMap
#check @TopComb.Smith.normChainComplexMap
#check @TopComb.Smith.transfer
#check @TopComb.Smith.homologyRep
#check @TopComb.Smith.subgroupQuotientSimplicialMap
#check @TopComb.Smith.subgroupQuotientChainComplexMap
#check @TopComb.Smith.rightCosetSumMap
#check @TopComb.Smith.subgroupTransferChainMap
#check @TopComb.Smith.subgroupTransferChainComplexMap
#check @TopComb.Smith.subgroupTransfer
#check @TopComb.Smith.quotientSimplicialMap

/--
info: 'TopComb.Smith.orbitCell' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.orbitCell

/--
info: 'TopComb.Smith.liftCell' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.liftCell

/--
info: 'TopComb.Smith.descendMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.descendMap

/--
info: 'TopComb.Smith.normMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normMap

/--
info: 'TopComb.Smith.transferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainMap

/--
info: 'TopComb.Smith.transferChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainComplexMap

/--
info: 'TopComb.Smith.normChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normChainComplexMap

/--
info: 'TopComb.Smith.transfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transfer

/--
info: 'TopComb.Smith.homologyRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyRep

/--
info: 'TopComb.Smith.subgroupQuotientSimplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupQuotientSimplicialMap

/--
info: 'TopComb.Smith.subgroupQuotientChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupQuotientChainComplexMap

/--
info: 'TopComb.Smith.rightCosetSumMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rightCosetSumMap

/--
info: 'TopComb.Smith.subgroupTransferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainMap

/--
info: 'TopComb.Smith.subgroupTransferChainComplexMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainComplexMap

/--
info: 'TopComb.Smith.subgroupTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransfer

/--
info: 'TopComb.Smith.quotientSimplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientSimplicialMap

/--
info: 'TopComb.Smith.exists_smul_eq_of_orbitCell_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_smul_eq_of_orbitCell_eq

/--
info: 'TopComb.Smith.exists_orbitCell_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_orbitCell_eq

/--
info: 'TopComb.Smith.quotientChainMap_surjective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_surjective

/--
info: 'TopComb.Smith.descendMap_quotientChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.descendMap_quotientChainMap

/--
info: 'TopComb.Smith.quotientChainMap_comp_normMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_comp_normMap

/--
info: 'TopComb.Smith.transferChainMap_quotientChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainMap_quotientChainMap

/--
info: 'TopComb.Smith.quotientChainMap_comp_transferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainMap_comp_transferChainMap

/--
info: 'TopComb.Smith.chainRep_comp_transferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.chainRep_comp_transferChainMap

/--
info: 'TopComb.Smith.boundary_comp_transferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_transferChainMap

/--
info: 'TopComb.Smith.normChainComplexMap_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.normChainComplexMap_eq_sum

/--
info: 'TopComb.Smith.ker_normMap_eq_ker_quotientChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_normMap_eq_ker_quotientChainMap

/--
info: 'TopComb.Smith.transfer_comp_quotientHomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transfer_comp_quotientHomologyMap

/--
info: 'TopComb.Smith.quotientHomologyMap_comp_transfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientHomologyMap_comp_transfer

/--
info: 'TopComb.Smith.quotientHomologyMap_comp_transfer_eq_norm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientHomologyMap_comp_transfer_eq_norm

/--
info: 'TopComb.Smith.transfer_mem_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transfer_mem_invariants

/--
info: 'TopComb.Smith.transfer_quotientHomologyMap_of_mem_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transfer_quotientHomologyMap_of_mem_invariants

/--
info: 'TopComb.Smith.bijective_quotientHomologyMap_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_quotientHomologyMap_invariants

/--
info: 'TopComb.Smith.bijective_transfer_invariants' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.bijective_transfer_invariants

/--
info: 'TopComb.Smith.injective_transfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_transfer

/--
info: 'TopComb.Smith.ker_quotientHomologyMap_eq_ker_normHomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ker_quotientHomologyMap_eq_ker_normHomologyMap

/--
info: 'TopComb.Smith.subgroupQuotientChainMap_comp_quotientChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupQuotientChainMap_comp_quotientChainMap

/--
info: 'TopComb.Smith.rightCosetSumMap_eq_sum' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rightCosetSumMap_eq_sum

/--
info: 'TopComb.Smith.rightCosetSumMap_comp_chainRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rightCosetSumMap_comp_chainRep

/--
info: 'TopComb.Smith.subgroupTransferChainMap_quotientChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransferChainMap_quotientChainMap

/--
info: 'TopComb.Smith.subgroupQuotientChainMap_comp_subgroupTransferChainMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupQuotientChainMap_comp_subgroupTransferChainMap

/--
info: 'TopComb.Smith.subgroupTransfer_comp_subgroupQuotientHomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.subgroupTransfer_comp_subgroupQuotientHomologyMap

/--
info: 'TopComb.Smith.surjective_subgroupQuotientHomologyMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.surjective_subgroupQuotientHomologyMap

/--
info: 'TopComb.Smith.injective_subgroupTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.injective_subgroupTransfer

/--
info: 'TopComb.Smith.transferChainMap_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transferChainMap_naturality

/--
info: 'TopComb.Smith.transfer_naturality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.transfer_naturality
