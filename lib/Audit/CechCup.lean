module

import TopComb.Cech.CupConnecting

/-!
# Axiom audit for cup products in Čech cohomology

`Smith/CupProduct.lean`, `Smith/CupNaturality.lean` and `Cech/CupProduct.lean`: the
Alexander–Whitney product of simplicial cochains of pairs with its Leibniz rule, associativity,
unit and coefficient compatibility; its naturality for all simplicial maps through tuple chains
and the homotopy from the identity to sorting; the cup product in Čech cohomology with its
associativity, unit, naturality for maps, inclusions of subsets and coefficient homomorphisms,
and the vanishing of `αᵏ ∪ β` on finitistic spaces (Bredon, *Introduction to Compact
Transformation Groups*, Lemma III.10.8, p. 163). `Smith/CupTriple.lean` and
`Cech/CupConnecting.lean`: the products on pairs of subcomplexes and on the groups `Ȟ_X(A, B)` of
triples, their compatibility with the connecting maps of triples and of closed pairs (with the
sign `(−1)^q` in the second factor), with the maps `i^*` and with equivariant maps, and the
pairing of directed colimits of modules. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.CochainPairing

/--
info: 'TopComb.Smith.CochainPairing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing

#check @TopComb.Smith.CochainPairing.toFunHom

/--
info: 'TopComb.Smith.CochainPairing.toFunHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.toFunHom

#check @TopComb.Smith.CochainPairing.leibnizHom

/--
info: 'TopComb.Smith.CochainPairing.leibnizHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.leibnizHom

#check @TopComb.Smith.CochainPairing.cyclesLeft

/--
info: 'TopComb.Smith.CochainPairing.cyclesLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.cyclesLeft

#check @TopComb.Smith.CochainPairing.iCycles_cyclesLeft

/--
info: 'TopComb.Smith.CochainPairing.iCycles_cyclesLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.iCycles_cyclesLeft

#check @TopComb.Smith.CochainPairing.cycles

/--
info: 'TopComb.Smith.CochainPairing.cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.cycles

#check @TopComb.Smith.CochainPairing.iCycles_cycles

/--
info: 'TopComb.Smith.CochainPairing.iCycles_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.iCycles_cycles

#check @TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_right

/--
info: 'TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_right

#check @TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_left

/--
info: 'TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyπ_cycles_toCycles_left

#check @TopComb.Smith.CochainPairing.homologyLeft

/--
info: 'TopComb.Smith.CochainPairing.homologyLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyLeft

#check @TopComb.Smith.CochainPairing.homologyLeft_homologyπ

/--
info: 'TopComb.Smith.CochainPairing.homologyLeft_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyLeft_homologyπ

#check @TopComb.Smith.CochainPairing.cyclesHomology

/--
info: 'TopComb.Smith.CochainPairing.cyclesHomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.cyclesHomology

#check @TopComb.Smith.CochainPairing.toCycles_comp_cyclesHomology

/--
info: 'TopComb.Smith.CochainPairing.toCycles_comp_cyclesHomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.toCycles_comp_cyclesHomology

#check @TopComb.Smith.CochainPairing.homologyPairing

/--
info: 'TopComb.Smith.CochainPairing.homologyPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyPairing

#check @TopComb.Smith.CochainPairing.homologyPairing_homologyπ

/--
info: 'TopComb.Smith.CochainPairing.homologyPairing_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CochainPairing.homologyPairing_homologyπ

#check @TopComb.Smith.seqSeg

/--
info: 'TopComb.Smith.seqSeg' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg

#check @TopComb.Smith.seqDel

/--
info: 'TopComb.Smith.seqDel' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqDel

#check @TopComb.Smith.seqExt

/--
info: 'TopComb.Smith.seqExt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqExt

#check @TopComb.Smith.seqSeg_congr

/--
info: 'TopComb.Smith.seqSeg_congr' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg_congr

#check @TopComb.Smith.seqExt_apply_of_le

/--
info: 'TopComb.Smith.seqExt_apply_of_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqExt_apply_of_le

#check @TopComb.Smith.seqSeg_seqExt

/--
info: 'TopComb.Smith.seqSeg_seqExt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg_seqExt

#check @TopComb.Smith.val_succAbove_eq_ite

/--
info: 'TopComb.Smith.val_succAbove_eq_ite' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.val_succAbove_eq_ite

#check @TopComb.Smith.seqSeg_comp_succAbove

/--
info: 'TopComb.Smith.seqSeg_comp_succAbove' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg_comp_succAbove

#check @TopComb.Smith.seqExt_comp_succAbove

/--
info: 'TopComb.Smith.seqExt_comp_succAbove' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqExt_comp_succAbove

#check @TopComb.Smith.image_seqSeg

/--
info: 'TopComb.Smith.image_seqSeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_seqSeg

#check @TopComb.Smith.image_range_seqExt

/--
info: 'TopComb.Smith.image_range_seqExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_range_seqExt

#check @TopComb.Smith.cochainHom

/--
info: 'TopComb.Smith.cochainHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom

#check @TopComb.Smith.cochainHom_comp

/--
info: 'TopComb.Smith.cochainHom_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_comp

#check @TopComb.Smith.cochainHom_add

/--
info: 'TopComb.Smith.cochainHom_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_add

#check @TopComb.Smith.cochainHom_smul

/--
info: 'TopComb.Smith.cochainHom_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_smul

#check @TopComb.Smith.cochainHom_zsmul

/--
info: 'TopComb.Smith.cochainHom_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_zsmul

#check @TopComb.Smith.cochainHom_zero

/--
info: 'TopComb.Smith.cochainHom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_zero

#check @TopComb.Smith.cochain_ext

/--
info: 'TopComb.Smith.cochain_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochain_ext

#check @TopComb.Smith.cochainHom_d_comp

/--
info: 'TopComb.Smith.cochainHom_d_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_d_comp

#check @TopComb.Smith.cochainHom_map_comp

/--
info: 'TopComb.Smith.cochainHom_map_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_map_comp

#check @TopComb.Smith.tupleEval

/--
info: 'TopComb.Smith.tupleEval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval

#check @TopComb.Smith.tupleEval_add

/--
info: 'TopComb.Smith.tupleEval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_add

#check @TopComb.Smith.tupleEval_smul

/--
info: 'TopComb.Smith.tupleEval_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_smul

#check @TopComb.Smith.tupleEval_zero

/--
info: 'TopComb.Smith.tupleEval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_zero

#check @TopComb.Smith.tupleEval_vertexEmbedding

/--
info: 'TopComb.Smith.tupleEval_vertexEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_vertexEmbedding

#check @TopComb.Smith.tupleEval_eq_zero_of_mem

/--
info: 'TopComb.Smith.tupleEval_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_eq_zero_of_mem

#check @TopComb.Smith.tupleEval_d

/--
info: 'TopComb.Smith.tupleEval_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d

#check @TopComb.Smith.tupleEval_d_seqSeg

/--
info: 'TopComb.Smith.tupleEval_d_seqSeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_seqSeg

#check @TopComb.Smith.tupleEval_map

/--
info: 'TopComb.Smith.tupleEval_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_map

#check @TopComb.Smith.tupleEval_comp

/--
info: 'TopComb.Smith.tupleEval_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_comp

#check @TopComb.Smith.neg_one_pow_zsmul

/--
info: 'TopComb.Smith.neg_one_pow_zsmul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.neg_one_pow_zsmul

#check @TopComb.Smith.seqCup

/--
info: 'TopComb.Smith.seqCup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqCup

#check @TopComb.Smith.seqCup_congr

/--
info: 'TopComb.Smith.seqCup_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqCup_congr

#check @TopComb.Smith.seqCup_leibniz

/--
info: 'TopComb.Smith.seqCup_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqCup_leibniz

#check @TopComb.Smith.cupAbs

/--
info: 'TopComb.Smith.cupAbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupAbs

#check @TopComb.Smith.cupAbs_single

/--
info: 'TopComb.Smith.cupAbs_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupAbs_single

#check @TopComb.Smith.cupCochain

/--
info: 'TopComb.Smith.cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain

#check @TopComb.Smith.cochainHom_cupCochain

/--
info: 'TopComb.Smith.cochainHom_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_cupCochain

#check @TopComb.Smith.cupCochain_single

/--
info: 'TopComb.Smith.cupCochain_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_single

#check @TopComb.Smith.CupCompatible

/--
info: 'TopComb.Smith.CupCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.CupCompatible

#check @TopComb.Smith.cupAbs_single_of_mem

/--
info: 'TopComb.Smith.cupAbs_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupAbs_single_of_mem

#check @TopComb.Smith.cupAbs_comp_incl_proj

/--
info: 'TopComb.Smith.cupAbs_comp_incl_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupAbs_comp_incl_proj

#check @TopComb.Smith.cupCochain_leibniz

/--
info: 'TopComb.Smith.cupCochain_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_leibniz

#check @TopComb.Smith.cupPairing

/--
info: 'TopComb.Smith.cupPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupPairing

#check @TopComb.Smith.cupPairing_toFun

/--
info: 'TopComb.Smith.cupPairing_toFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupPairing_toFun

#check @TopComb.Smith.image_mem_of_subset

/--
info: 'TopComb.Smith.image_mem_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_mem_of_subset

#check @TopComb.Smith.seqExt_mem_image

/--
info: 'TopComb.Smith.seqExt_mem_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqExt_mem_image

#check @TopComb.Smith.image_seqSeg_shift_mem

/--
info: 'TopComb.Smith.image_seqSeg_shift_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_seqSeg_shift_mem

#check @TopComb.Smith.strictMono_seqSeg_shift

/--
info: 'TopComb.Smith.strictMono_seqSeg_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.strictMono_seqSeg_shift

#check @TopComb.Smith.strictMono_seqSeg

/--
info: 'TopComb.Smith.strictMono_seqSeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.strictMono_seqSeg

#check @TopComb.Smith.image_seqSeg_mem

/--
info: 'TopComb.Smith.image_seqSeg_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_seqSeg_mem

#check @TopComb.Smith.seqSeg_seqExt_seqSeg

/--
info: 'TopComb.Smith.seqSeg_seqExt_seqSeg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg_seqExt_seqSeg

#check @TopComb.Smith.seqSeg_shift_seqExt_seqSeg

/--
info: 'TopComb.Smith.seqSeg_shift_seqExt_seqSeg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.seqSeg_shift_seqExt_seqSeg

#check @TopComb.Smith.tupleEval_cupCochain

/--
info: 'TopComb.Smith.tupleEval_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_cupCochain

#check @TopComb.Smith.cupCochain_assoc

/--
info: 'TopComb.Smith.cupCochain_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_assoc

#check @TopComb.Smith.cupCochain_comp

/--
info: 'TopComb.Smith.cupCochain_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_comp

#check @TopComb.Smith.smulPairing

/--
info: 'TopComb.Smith.smulPairing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smulPairing

#check @TopComb.Smith.smulPairing_apply

/--
info: 'TopComb.Smith.smulPairing_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smulPairing_apply

#check @TopComb.Smith.unitCochain

/--
info: 'TopComb.Smith.unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.unitCochain

#check @TopComb.Smith.tupleEval_unitCochain

/--
info: 'TopComb.Smith.tupleEval_unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_unitCochain

#check @TopComb.Smith.d_comp_unitCochain

/--
info: 'TopComb.Smith.d_comp_unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.d_comp_unitCochain

#check @TopComb.Smith.unitClass

/--
info: 'TopComb.Smith.unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.unitClass

#check @TopComb.Smith.cupCochain_unitCochain

/--
info: 'TopComb.Smith.cupCochain_unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_unitCochain

#check @TopComb.Smith.cochain_cupCochain_unitCochain

/--
info: 'TopComb.Smith.cochain_cupCochain_unitCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochain_cupCochain_unitCochain

#check @TopComb.Smith.cupHom

/--
info: 'TopComb.Smith.cupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom

#check @TopComb.Smith.cupHom_homologyπ

/--
info: 'TopComb.Smith.cupHom_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_homologyπ

#check @TopComb.Smith.iCycles_cupPairing_cycles

/--
info: 'TopComb.Smith.iCycles_cupPairing_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.iCycles_cupPairing_cycles

#check @TopComb.Smith.cupHom_assoc

/--
info: 'TopComb.Smith.cupHom_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_assoc

#check @TopComb.Smith.iCycles_unitClass

/--
info: 'TopComb.Smith.iCycles_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.iCycles_unitClass

#check @TopComb.Smith.cupHom_unitClass

/--
info: 'TopComb.Smith.cupHom_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_unitClass

#check @TopComb.Smith.cupHom_unitClass_right

/--
info: 'TopComb.Smith.cupHom_unitClass_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_unitClass_right

#check @TopComb.Smith.cupHom_coefficients

/--
info: 'TopComb.Smith.cupHom_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_coefficients

#check @TopComb.Smith.relCohomology_eq_zero_of_dimLE

/--
info: 'TopComb.Smith.relCohomology_eq_zero_of_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relCohomology_eq_zero_of_dimLE

#check @TopComb.Smith.TupleChain

/--
info: 'TopComb.Smith.TupleChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.TupleChain

#check @TopComb.Smith.tupleBoundary

/--
info: 'TopComb.Smith.tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary

#check @TopComb.Smith.tupleBoundary_single

/--
info: 'TopComb.Smith.tupleBoundary_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_single

#check @TopComb.Smith.tupleCone

/--
info: 'TopComb.Smith.tupleCone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCone

#check @TopComb.Smith.tupleCone_single

/--
info: 'TopComb.Smith.tupleCone_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCone_single

#check @TopComb.Smith.cons_comp_succAbove_succ

/--
info: 'TopComb.Smith.cons_comp_succAbove_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cons_comp_succAbove_succ

#check @TopComb.Smith.tupleBoundary_tupleCone

/--
info: 'TopComb.Smith.tupleBoundary_tupleCone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_tupleCone

#check @TopComb.Smith.succAbove_comp_succAbove

/--
info: 'TopComb.Smith.succAbove_comp_succAbove' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.succAbove_comp_succAbove

#check @TopComb.Smith.tupleBoundary_tupleBoundary

/--
info: 'TopComb.Smith.tupleBoundary_tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_tupleBoundary

#check @TopComb.Smith.tupleSupp

/--
info: 'TopComb.Smith.tupleSupp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleSupp

#check @TopComb.Smith.single_mem_tupleSupp

/--
info: 'TopComb.Smith.single_mem_tupleSupp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.single_mem_tupleSupp

#check @TopComb.Smith.mem_tupleSupp_of_single

/--
info: 'TopComb.Smith.mem_tupleSupp_of_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_tupleSupp_of_single

#check @TopComb.Smith.eq_on_tupleSupp

/--
info: 'TopComb.Smith.eq_on_tupleSupp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.eq_on_tupleSupp

#check @TopComb.Smith.image_comp_subset

/--
info: 'TopComb.Smith.image_comp_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_comp_subset

#check @TopComb.Smith.tupleBoundary_mem

/--
info: 'TopComb.Smith.tupleBoundary_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_mem

#check @TopComb.Smith.tupleCone_mem

/--
info: 'TopComb.Smith.tupleCone_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCone_mem

#check @TopComb.Smith.tupleSort

/--
info: 'TopComb.Smith.tupleSort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleSort

#check @TopComb.Smith.tupleSort_single

/--
info: 'TopComb.Smith.tupleSort_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleSort_single

#check @TopComb.Smith.tupleBoundary_comp_lmapDomain

/--
info: 'TopComb.Smith.tupleBoundary_comp_lmapDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_comp_lmapDomain

#check @TopComb.Smith.exists_vertexEmbedding_eq

/--
info: 'TopComb.Smith.exists_vertexEmbedding_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_vertexEmbedding_eq

#check @TopComb.Smith.tupleSort_zero

/--
info: 'TopComb.Smith.tupleSort_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleSort_zero

#check @TopComb.Smith.tupleBoundary_tupleSort

/--
info: 'TopComb.Smith.tupleBoundary_tupleSort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_tupleSort

#check @TopComb.Smith.tupleSort_mem

/--
info: 'TopComb.Smith.tupleSort_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleSort_mem

#check @TopComb.Smith.tupleHomotopy

/--
info: 'TopComb.Smith.tupleHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleHomotopy

#check @TopComb.Smith.tupleHomotopyLower

/--
info: 'TopComb.Smith.tupleHomotopyLower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleHomotopyLower

#check @TopComb.Smith.tupleHomotopy_succ_single

/--
info: 'TopComb.Smith.tupleHomotopy_succ_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleHomotopy_succ_single

#check @TopComb.Smith.tupleHomotopyLower_tupleBoundary

/--
info: 'TopComb.Smith.tupleHomotopyLower_tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleHomotopyLower_tupleBoundary

#check @TopComb.Smith.tupleHomotopy_mem

/--
info: 'TopComb.Smith.tupleHomotopy_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleHomotopy_mem

#check @TopComb.Smith.tupleBoundary_tupleHomotopy

/--
info: 'TopComb.Smith.tupleBoundary_tupleHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleBoundary_tupleHomotopy

#check @TopComb.Smith.tupleCup

/--
info: 'TopComb.Smith.tupleCup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup

#check @TopComb.Smith.tupleCup_single

/--
info: 'TopComb.Smith.tupleCup_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup_single

#check @TopComb.Smith.tupleCup_tupleBoundary

/--
info: 'TopComb.Smith.tupleCup_tupleBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup_tupleBoundary

#check @TopComb.Smith.tupleCup_tupleSort

/--
info: 'TopComb.Smith.tupleCup_tupleSort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup_tupleSort

#check @TopComb.Smith.tupleCup_eq_zero

/--
info: 'TopComb.Smith.tupleCup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup_eq_zero

#check @TopComb.Smith.cupHomotopy

/--
info: 'TopComb.Smith.cupHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHomotopy

#check @TopComb.Smith.cochainHom_sub

/--
info: 'TopComb.Smith.cochainHom_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_sub

#check @TopComb.Smith.image_vertexEmbedding_mem

/--
info: 'TopComb.Smith.image_vertexEmbedding_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_vertexEmbedding_mem

#check @TopComb.Smith.cupCochain_map_single

/--
info: 'TopComb.Smith.cupCochain_map_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_map_single

#check @TopComb.Smith.map_cupCochain_single

/--
info: 'TopComb.Smith.map_cupCochain_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_cupCochain_single

#check @TopComb.Smith.cupCochain_map_zero

/--
info: 'TopComb.Smith.cupCochain_map_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_map_zero

#check @TopComb.Smith.cochainHom_cupHomotopy_proj

/--
info: 'TopComb.Smith.cochainHom_cupHomotopy_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_cupHomotopy_proj

#check @TopComb.Smith.cupCochain_map_sub

/--
info: 'TopComb.Smith.cupCochain_map_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_map_sub

#check @TopComb.Smith.cupHom_naturality

/--
info: 'TopComb.Smith.cupHom_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupHom_naturality

#check @TopComb.Smith.cohomologyMap_unitClass

/--
info: 'TopComb.Smith.cohomologyMap_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_unitClass

#check @TopComb.Cech.toCohomology_projection_apply

/--
info: 'TopComb.Cech.toCohomology_projection_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_projection_apply

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_apply_apply

/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_apply_apply

#check @TopComb.Cech.exists_toCohomology_eq_of_refines

/--
info: 'TopComb.Cech.exists_toCohomology_eq_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_toCohomology_eq_of_refines

#check @TopComb.Cech.exists_rep_toCohomology

/--
info: 'TopComb.Cech.exists_rep_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_rep_toCohomology

#check @TopComb.Cech.GCovering.cupCompatible

/--
info: 'TopComb.Cech.GCovering.cupCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.cupCompatible

#check @TopComb.Cech.GCovering.notMem_subnerve_rel_empty

/--
info: 'TopComb.Cech.GCovering.notMem_subnerve_rel_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.notMem_subnerve_rel_empty

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_cupHom

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_cupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_cupHom

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_cupHom

/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_cupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_cupHom

#check @TopComb.Cech.toCohomology_cupHom_eq

/--
info: 'TopComb.Cech.toCohomology_cupHom_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cupHom_eq

#check @TopComb.Cech.cupInner

/--
info: 'TopComb.Cech.cupInner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInner

#check @TopComb.Cech.cupInner_apply

/--
info: 'TopComb.Cech.cupInner_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInner_apply

#check @TopComb.Cech.cupInnerCocone

/--
info: 'TopComb.Cech.cupInnerCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInnerCocone

#check @TopComb.Cech.cupOuterFun

/--
info: 'TopComb.Cech.cupOuterFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuterFun

#check @TopComb.Cech.toCohomology_cupOuterFun

/--
info: 'TopComb.Cech.toCohomology_cupOuterFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cupOuterFun

#check @TopComb.Cech.cupOuterFun_add

/--
info: 'TopComb.Cech.cupOuterFun_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuterFun_add

#check @TopComb.Cech.cupOuterFun_smul

/--
info: 'TopComb.Cech.cupOuterFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuterFun_smul

#check @TopComb.Cech.cupOuterFun_projection

/--
info: 'TopComb.Cech.cupOuterFun_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuterFun_projection

#check @TopComb.Cech.cupOuter

/--
info: 'TopComb.Cech.cupOuter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuter

#check @TopComb.Cech.cupOuterCocone

/--
info: 'TopComb.Cech.cupOuterCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupOuterCocone

#check @TopComb.Cech.cup

/--
info: 'TopComb.Cech.cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup

#check @TopComb.Cech.cup_toCohomology_toCohomology

/--
info: 'TopComb.Cech.cup_toCohomology_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_toCohomology_toCohomology

#check @TopComb.Cech.cup_toCohomology

/--
info: 'TopComb.Cech.cup_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_toCohomology

#check @TopComb.Cech.cup_toCohomology_self

/--
info: 'TopComb.Cech.cup_toCohomology_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_toCohomology_self

#check @TopComb.Cech.exists_rep_toCohomology₂

/--
info: 'TopComb.Cech.exists_rep_toCohomology₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_rep_toCohomology₂

#check @TopComb.Cech.cup_assoc

/--
info: 'TopComb.Cech.cup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_assoc

#check @TopComb.Cech.one

/--
info: 'TopComb.Cech.one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_unitClass

/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_unitClass

#check @TopComb.Cech.toCohomology_unitClass

/--
info: 'TopComb.Cech.toCohomology_unitClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_unitClass

#check @TopComb.Cech.one_cup

/--
info: 'TopComb.Cech.one_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_cup

#check @TopComb.Cech.cup_one

/--
info: 'TopComb.Cech.cup_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cup_one

#check @TopComb.Cech.cohomologyMap_cup

/--
info: 'TopComb.Cech.cohomologyMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cup

#check @TopComb.Cech.cohomologyMapOfSubset_cup

/--
info: 'TopComb.Cech.cohomologyMapOfSubset_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset_cup

#check @TopComb.Cech.coefficientMap_cup

/--
info: 'TopComb.Cech.coefficientMap_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coefficientMap_cup

#check @TopComb.Cech.cupPow

/--
info: 'TopComb.Cech.cupPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupPow

#check @TopComb.Cech.exists_toCohomology_cupPow

/--
info: 'TopComb.Cech.exists_toCohomology_cupPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_toCohomology_cupPow

#check @TopComb.Cech.cupPow_cup_eq_zero

/--
info: 'TopComb.Cech.cupPow_cup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupPow_cup_eq_zero

#check @TopComb.Smith.proj_tupleChain_eq_zero

/--
info: 'TopComb.Smith.proj_tupleChain_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.proj_tupleChain_eq_zero

#check @TopComb.Smith.proj_tupleChain_mem_tripleChains

/--
info: 'TopComb.Smith.proj_tupleChain_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.proj_tupleChain_mem_tripleChains

#check @TopComb.Smith.tripleCochain_ext

/--
info: 'TopComb.Smith.tripleCochain_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCochain_ext

#check @TopComb.Smith.tripleRestrict

/--
info: 'TopComb.Smith.tripleRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleRestrict

#check @TopComb.Smith.tripleRestrict_comp_subtype

/--
info: 'TopComb.Smith.tripleRestrict_comp_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleRestrict_comp_subtype

#check @TopComb.Smith.tripleLift

/--
info: 'TopComb.Smith.tripleLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleLift

#check @TopComb.Smith.tripleInclusion_comp_tripleLift

/--
info: 'TopComb.Smith.tripleInclusion_comp_tripleLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_comp_tripleLift

#check @TopComb.Smith.tripleLift_zero

/--
info: 'TopComb.Smith.tripleLift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleLift_zero

#check @TopComb.Smith.tripleLift_add

/--
info: 'TopComb.Smith.tripleLift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleLift_add

#check @TopComb.Smith.tripleLift_smul

/--
info: 'TopComb.Smith.tripleLift_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleLift_smul

#check @TopComb.Smith.tripleInclusion_d_tripleLift

/--
info: 'TopComb.Smith.tripleInclusion_d_tripleLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_d_tripleLift

#check @TopComb.Smith.tupleEval_eq_of_tripleInclusion

/--
info: 'TopComb.Smith.tupleEval_eq_of_tripleInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_eq_of_tripleInclusion

#check @TopComb.Smith.image_seqSeg_shift_mem_of_mem

/--
info: 'TopComb.Smith.image_seqSeg_shift_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_seqSeg_shift_mem_of_mem

#check @TopComb.Smith.coe_simplicialMap_id

/--
info: 'TopComb.Smith.coe_simplicialMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.coe_simplicialMap_id

#check @TopComb.Smith.image_seqSeg_mem_of_mem

/--
info: 'TopComb.Smith.image_seqSeg_mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_seqSeg_mem_of_mem

#check @TopComb.Smith.tripleInclusion_cupCochain_congr_left

/--
info: 'TopComb.Smith.tripleInclusion_cupCochain_congr_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_cupCochain_congr_left

#check @TopComb.Smith.tripleInclusion_cupCochain_congr_right

/--
info: 'TopComb.Smith.tripleInclusion_cupCochain_congr_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_cupCochain_congr_right

#check @TopComb.Smith.cupCochain_zero_left

/--
info: 'TopComb.Smith.cupCochain_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_zero_left

#check @TopComb.Smith.cupCochain_zero_right

/--
info: 'TopComb.Smith.cupCochain_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_zero_right

#check @TopComb.Smith.tripleProjection_cupCochain_left

/--
info: 'TopComb.Smith.tripleProjection_cupCochain_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection_cupCochain_left

#check @TopComb.Smith.tripleProjection_cupCochain_right

/--
info: 'TopComb.Smith.tripleProjection_cupCochain_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection_cupCochain_right

#check @TopComb.Smith.tripleCup

/--
info: 'TopComb.Smith.tripleCup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCup

#check @TopComb.Smith.tripleCupLeft

/--
info: 'TopComb.Smith.tripleCupLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupLeft

#check @TopComb.Smith.cupCompatible_of_le_left

/--
info: 'TopComb.Smith.cupCompatible_of_le_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCompatible_of_le_left

#check @TopComb.Smith.cupCompatible_of_le_right

/--
info: 'TopComb.Smith.cupCompatible_of_le_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCompatible_of_le_right

#check @TopComb.Smith.tripleCup_leibniz

/--
info: 'TopComb.Smith.tripleCup_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCup_leibniz

#check @TopComb.Smith.tripleCupLeft_leibniz

/--
info: 'TopComb.Smith.tripleCupLeft_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupLeft_leibniz

#check @TopComb.Smith.triplePairing

/--
info: 'TopComb.Smith.triplePairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.triplePairing

#check @TopComb.Smith.triplePairingLeft

/--
info: 'TopComb.Smith.triplePairingLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.triplePairingLeft

#check @TopComb.Smith.tripleCupHom

/--
info: 'TopComb.Smith.tripleCupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupHom

#check @TopComb.Smith.tripleCupHomLeft

/--
info: 'TopComb.Smith.tripleCupHomLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupHomLeft

#check @TopComb.Smith.cohomologyMap_tripleInclusion_cupHom

/--
info: 'TopComb.Smith.cohomologyMap_tripleInclusion_cupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_tripleInclusion_cupHom

#check @TopComb.Smith.cohomologyMap_tripleInclusion_cupHom'

/--
info: 'TopComb.Smith.cohomologyMap_tripleInclusion_cupHom'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_tripleInclusion_cupHom'

#check @TopComb.Smith.exists_tripleLift_d

/--
info: 'TopComb.Smith.exists_tripleLift_d' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.exists_tripleLift_d

#check @TopComb.Smith.tripleProjection_cupCochain_d_tripleLift

/--
info: 'TopComb.Smith.tripleProjection_cupCochain_d_tripleLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection_cupCochain_d_tripleLift

#check @TopComb.Smith.tripleProjection_cupCochain_d_tripleLift'

/--
info: 'TopComb.Smith.tripleProjection_cupCochain_d_tripleLift'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection_cupCochain_d_tripleLift'

#check @TopComb.Smith.tripleCohomologyConnecting_tripleCupHom

/--
info: 'TopComb.Smith.tripleCohomologyConnecting_tripleCupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyConnecting_tripleCupHom

#check @TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeft

/--
info: 'TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeft

#check @TopComb.Smith.tupleCup_tupleBoundary_of

/--
info: 'TopComb.Smith.tupleCup_tupleBoundary_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleCup_tupleBoundary_of

#check @TopComb.Smith.cupCochain_map_sub_single

/--
info: 'TopComb.Smith.cupCochain_map_sub_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cupCochain_map_sub_single

#check @TopComb.Smith.tripleInclusion_cupCochain_map_sub

/--
info: 'TopComb.Smith.tripleInclusion_cupCochain_map_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_cupCochain_map_sub

#check @TopComb.Smith.tupleEval_d_tripleLift

/--
info: 'TopComb.Smith.tupleEval_d_tripleLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_tripleLift

#check @TopComb.Smith.tupleEval_d_of_eq_zero

/--
info: 'TopComb.Smith.tupleEval_d_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_of_eq_zero

#check @TopComb.Smith.tripleCupHom_naturality

/--
info: 'TopComb.Smith.tripleCupHom_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupHom_naturality

#check @TopComb.Smith.tripleCupHomLeft_naturality

/--
info: 'TopComb.Smith.tripleCupHomLeft_naturality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupHomLeft_naturality

#check @TopComb.Cech.exists_colimit_ι_eq

/--
info: 'TopComb.Cech.exists_colimit_ι_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_colimit_ι_eq

#check @TopComb.Cech.exists_colimit_ι_eq₂

/--
info: 'TopComb.Cech.exists_colimit_ι_eq₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_colimit_ι_eq₂

#check @TopComb.Cech.colimit_ι_pairing_eq

/--
info: 'TopComb.Cech.colimit_ι_pairing_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimit_ι_pairing_eq

#check @TopComb.Cech.upperBound

/--
info: 'TopComb.Cech.upperBound' depends on axioms: [Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.upperBound

#check @TopComb.Cech.le_upperBound_left

/--
info: 'TopComb.Cech.le_upperBound_left' depends on axioms: [Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.le_upperBound_left

#check @TopComb.Cech.le_upperBound_right

/--
info: 'TopComb.Cech.le_upperBound_right' depends on axioms: [Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.le_upperBound_right

#check @TopComb.Cech.colimitPairingCocone

/--
info: 'TopComb.Cech.colimitPairingCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingCocone

#check @TopComb.Cech.colimitPairingRight

/--
info: 'TopComb.Cech.colimitPairingRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingRight

#check @TopComb.Cech.colimitPairingRight_ι

/--
info: 'TopComb.Cech.colimitPairingRight_ι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingRight_ι

#check @TopComb.Cech.colimitPairingRight_map

/--
info: 'TopComb.Cech.colimitPairingRight_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingRight_map

#check @TopComb.Cech.colimitPairingOuter

/--
info: 'TopComb.Cech.colimitPairingOuter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingOuter

#check @TopComb.Cech.colimitPairingOuterCocone

/--
info: 'TopComb.Cech.colimitPairingOuterCocone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairingOuterCocone

#check @TopComb.Cech.colimitPairing

/--
info: 'TopComb.Cech.colimitPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairing

#check @TopComb.Cech.colimitPairing_ι_ι

/--
info: 'TopComb.Cech.colimitPairing_ι_ι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairing_ι_ι

#check @TopComb.Cech.colimitPairing_ι

/--
info: 'TopComb.Cech.colimitPairing_ι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.colimitPairing_ι

#check @TopComb.Cech.toCohomologyIn_cohomologyInConnecting_apply

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInConnecting_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInConnecting_apply

#check @TopComb.Cech.toCohomology_cohomologyToIn_apply

/--
info: 'TopComb.Cech.toCohomology_cohomologyToIn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyToIn_apply

#check @TopComb.Cech.toCohomologyIn_cohomologyInMap_apply

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInMap_apply

#check @TopComb.Cech.toCohomology_cohomologyMap_apply

/--
info: 'TopComb.Cech.toCohomology_cohomologyMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyMap_apply

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHom

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHom

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_tripleCupHomLeft

#check @TopComb.Cech.exists_rep_toCohomologyIn_toCohomology

/--
info: 'TopComb.Cech.exists_rep_toCohomologyIn_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_rep_toCohomologyIn_toCohomology

#check @TopComb.Cech.exists_rep_toCohomology_toCohomologyIn

/--
info: 'TopComb.Cech.exists_rep_toCohomology_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_rep_toCohomology_toCohomologyIn

#check @TopComb.Cech.cupInNerve

/--
info: 'TopComb.Cech.cupInNerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInNerve

#check @TopComb.Cech.cupInNerve_map

/--
info: 'TopComb.Cech.cupInNerve_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInNerve_map

#check @TopComb.Cech.cupIn

/--
info: 'TopComb.Cech.cupIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupIn

#check @TopComb.Cech.cupIn_toCohomologyIn

/--
info: 'TopComb.Cech.cupIn_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupIn_toCohomologyIn

#check @TopComb.Cech.cohomologyInConnecting_cupIn

/--
info: 'TopComb.Cech.cohomologyInConnecting_cupIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_cupIn

#check @TopComb.Cech.cohomologyToIn_cup

/--
info: 'TopComb.Cech.cohomologyToIn_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_cup

#check @TopComb.Cech.cupInLeftNerve

/--
info: 'TopComb.Cech.cupInLeftNerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInLeftNerve

#check @TopComb.Cech.cupInLeftNerve_map

/--
info: 'TopComb.Cech.cupInLeftNerve_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInLeftNerve_map

#check @TopComb.Cech.cupInLeft

/--
info: 'TopComb.Cech.cupInLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInLeft

#check @TopComb.Cech.cupInLeft_toCohomologyIn

/--
info: 'TopComb.Cech.cupInLeft_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInLeft_toCohomologyIn

#check @TopComb.Cech.cohomologyInConnecting_cupInLeft

/--
info: 'TopComb.Cech.cohomologyInConnecting_cupInLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_cupInLeft

#check @TopComb.Cech.cohomologyToIn_cup'

/--
info: 'TopComb.Cech.cohomologyToIn_cup'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_cup'

#check @TopComb.Cech.cohomologyInMap_cupIn

/--
info: 'TopComb.Cech.cohomologyInMap_cupIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_cupIn

#check @TopComb.Cech.cohomologyInMap_cupInLeft

/--
info: 'TopComb.Cech.cohomologyInMap_cupInLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_cupInLeft

#check @TopComb.Cech.cohomologyInIsoOfClosed_hom_cohomologyToIn_apply

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosed_hom_cohomologyToIn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed_hom_cohomologyToIn_apply

#check @TopComb.Cech.cohomologyToIn_univ_injective

/--
info: 'TopComb.Cech.cohomologyToIn_univ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_univ_injective

#check @TopComb.Cech.cohomologyInIsoOfClosed_hom_cupIn

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosed_hom_cupIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed_hom_cupIn

#check @TopComb.Cech.cohomologyInIsoOfClosed_hom_cupInLeft

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosed_hom_cupInLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed_hom_cupInLeft

#check @TopComb.Cech.cohomologyInIsoOfClosed_inv_hom_apply

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosed_inv_hom_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed_inv_hom_apply

#check @TopComb.Cech.cohomologyInIsoOfClosed_hom_inv_apply

/--
info: 'TopComb.Cech.cohomologyInIsoOfClosed_hom_inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInIsoOfClosed_hom_inv_apply

#check @TopComb.Cech.closedConnecting_cup_restriction

/--
info: 'TopComb.Cech.closedConnecting_cup_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedConnecting_cup_restriction

#check @TopComb.Cech.closedConnecting_restriction_cup

/--
info: 'TopComb.Cech.closedConnecting_restriction_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.closedConnecting_restriction_cup

#check @TopComb.Cech.cohomologyRestriction_cup

/--
info: 'TopComb.Cech.cohomologyRestriction_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyRestriction_cup
