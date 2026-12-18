module

import TopComb.Smith.Contiguity
import TopComb.Smith.ContiguitySmith

/-!
# Axiom audit for contiguous simplicial maps

The prism operator of contiguous simplicial maps and the chain homotopies it gives, absolute,
relative, on `ρ`-chains, on fixed complexes and on orbit complexes (`Smith/Contiguity.lean`,
`Smith/ContiguitySmith.lean`), for the remark at the end of Section III.3 (p. 126) of Bredon's
*Introduction to Compact Transformation Groups*. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.prismTuple

/--
info: 'TopComb.Smith.prismTuple' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple

#check @TopComb.Smith.val_succAbove

/--
info: 'TopComb.Smith.val_succAbove' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.val_succAbove

#check @TopComb.Smith.prismTuple_of_le

/--
info: 'TopComb.Smith.prismTuple_of_le' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_of_le

#check @TopComb.Smith.prismTuple_of_lt

/--
info: 'TopComb.Smith.prismTuple_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_of_lt

#check @TopComb.Smith.prismTuple_zero_comp_succAbove_zero

/--
info: 'TopComb.Smith.prismTuple_zero_comp_succAbove_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_zero_comp_succAbove_zero

#check @TopComb.Smith.prismTuple_last_comp_succAbove_last

/--
info: 'TopComb.Smith.prismTuple_last_comp_succAbove_last' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_last_comp_succAbove_last

#check @TopComb.Smith.prismTuple_succ_comp_succAbove_castSucc

/--
info: 'TopComb.Smith.prismTuple_succ_comp_succAbove_castSucc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_succ_comp_succAbove_castSucc

#check @TopComb.Smith.prismTuple_succ_comp_succAbove_eq

/--
info: 'TopComb.Smith.prismTuple_succ_comp_succAbove_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_succ_comp_succAbove_eq

#check @TopComb.Smith.prismTuple_castSucc_comp_succAbove_succ

/--
info: 'TopComb.Smith.prismTuple_castSucc_comp_succAbove_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_castSucc_comp_succAbove_succ

#check @TopComb.Smith.prism_identity

/--
info: 'TopComb.Smith.prism_identity' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_identity

#check @TopComb.Smith.prism_identity_zero

/--
info: 'TopComb.Smith.prism_identity_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_identity_zero

#check @TopComb.Smith.image_prismTuple_subset

/--
info: 'TopComb.Smith.image_prismTuple_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_prismTuple_subset

#check @TopComb.Smith.neg_one_pow_smul_eq_zsmul

/--
info: 'TopComb.Smith.neg_one_pow_smul_eq_zsmul' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.neg_one_pow_smul_eq_zsmul

#check @TopComb.Smith.prism

/--
info: 'TopComb.Smith.prism' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism

#check @TopComb.Smith.prism_single

/--
info: 'TopComb.Smith.prism_single' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_single

#check @TopComb.Smith.image_prismTuple_mem

/--
info: 'TopComb.Smith.image_prismTuple_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_prismTuple_mem

#check @TopComb.Smith.boundary_comp_prism_add_prism_comp_boundary

/--
info: 'TopComb.Smith.boundary_comp_prism_add_prism_comp_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_prism_add_prism_comp_boundary

#check @TopComb.Smith.boundary_comp_prism_zero

/--
info: 'TopComb.Smith.boundary_comp_prism_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.boundary_comp_prism_zero

#check @TopComb.Smith.RelChain.proj_tupleChain_of_mem

/--
info: 'TopComb.Smith.RelChain.proj_tupleChain_of_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.proj_tupleChain_of_mem

#check @TopComb.Smith.RelChain.mapsTo_left

/--
info: 'TopComb.Smith.RelChain.mapsTo_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.mapsTo_left

#check @TopComb.Smith.RelChain.mapsTo_right

/--
info: 'TopComb.Smith.RelChain.mapsTo_right' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.mapsTo_right

#check @TopComb.Smith.RelChain.proj_prism_single_of_mem

/--
info: 'TopComb.Smith.RelChain.proj_prism_single_of_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.proj_prism_single_of_mem

#check @TopComb.Smith.RelChain.prism

/--
info: 'TopComb.Smith.RelChain.prism' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism

#check @TopComb.Smith.RelChain.prism_comp_proj

/--
info: 'TopComb.Smith.RelChain.prism_comp_proj' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_comp_proj

#check @TopComb.Smith.RelChain.boundary_comp_prism_add_prism_comp_boundary

/--
info: 'TopComb.Smith.RelChain.boundary_comp_prism_add_prism_comp_boundary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_comp_prism_add_prism_comp_boundary

#check @TopComb.Smith.RelChain.boundary_comp_prism_zero

/--
info: 'TopComb.Smith.RelChain.boundary_comp_prism_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.boundary_comp_prism_zero

#check @TopComb.Smith.relChainHomotopy

/--
info: 'TopComb.Smith.relChainHomotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainHomotopy

#check @TopComb.Smith.relChainHomotopy_hom

/--
info: 'TopComb.Smith.relChainHomotopy_hom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainHomotopy_hom

#check @TopComb.Smith.homologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.homologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_eq_of_areContiguous

#check @TopComb.Smith.cohomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.cohomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_eq_of_areContiguous

#check @TopComb.Smith.homologyMap_eq_of_sameContiguityClass

/--
info: 'TopComb.Smith.homologyMap_eq_of_sameContiguityClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyMap_eq_of_sameContiguityClass

#check @TopComb.Smith.cohomologyMap_eq_of_sameContiguityClass

/--
info: 'TopComb.Smith.cohomologyMap_eq_of_sameContiguityClass' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_eq_of_sameContiguityClass

#check @TopComb.Smith.prismTuple_comp

/--
info: 'TopComb.Smith.prismTuple_comp' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prismTuple_comp

#check @TopComb.Smith.prism_comp_map_smul

/--
info: 'TopComb.Smith.prism_comp_map_smul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_comp_map_smul

#check @TopComb.Smith.RelChain.prism_comp_chainRep

/--
info: 'TopComb.Smith.RelChain.prism_comp_chainRep' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_comp_chainRep

#check @TopComb.Smith.RelChain.prism_comp_tauChain

/--
info: 'TopComb.Smith.RelChain.prism_comp_tauChain' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_comp_tauChain

#check @TopComb.Smith.RelChain.prism_comp_tauChain_pow

/--
info: 'TopComb.Smith.RelChain.prism_comp_tauChain_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_comp_tauChain_pow

#check @TopComb.Smith.RelChain.prism_mem_smithChains

/--
info: 'TopComb.Smith.RelChain.prism_mem_smithChains' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_mem_smithChains

#check @TopComb.Smith.smithPrism

/--
info: 'TopComb.Smith.smithPrism' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithPrism

#check @TopComb.Smith.smithChainHomotopy

/--
info: 'TopComb.Smith.smithChainHomotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithChainHomotopy

#check @TopComb.Smith.smithHomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.smithHomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithHomologyMap_eq_of_areContiguous

#check @TopComb.Smith.smithCohomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.smithCohomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.smithCohomologyMap_eq_of_areContiguous

#check @TopComb.Smith.map_image_fixedSimplicialMap_union

/--
info: 'TopComb.Smith.map_image_fixedSimplicialMap_union' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.map_image_fixedSimplicialMap_union

#check @TopComb.Smith.areContiguous_fixedSimplicialMap

/--
info: 'TopComb.Smith.areContiguous_fixedSimplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.areContiguous_fixedSimplicialMap

#check @TopComb.Smith.fixedSimplicialMap_union_mem

/--
info: 'TopComb.Smith.fixedSimplicialMap_union_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedSimplicialMap_union_mem

#check @TopComb.Smith.fixedChainHomotopy

/--
info: 'TopComb.Smith.fixedChainHomotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedChainHomotopy

#check @TopComb.Smith.fixedHomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.fixedHomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedHomologyMap_eq_of_areContiguous

#check @TopComb.Smith.fixedCohomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.fixedCohomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.fixedCohomologyMap_eq_of_areContiguous

#check @TopComb.Smith.image_quotientSimplicialMap_union

/--
info: 'TopComb.Smith.image_quotientSimplicialMap_union' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.image_quotientSimplicialMap_union

#check @TopComb.Smith.areContiguous_quotientSimplicialMap

/--
info: 'TopComb.Smith.areContiguous_quotientSimplicialMap' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.areContiguous_quotientSimplicialMap

#check @TopComb.Smith.quotientSimplicialMap_union_mem

/--
info: 'TopComb.Smith.quotientSimplicialMap_union_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientSimplicialMap_union_mem

#check @TopComb.Smith.quotientChainHomotopy

/--
info: 'TopComb.Smith.quotientChainHomotopy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientChainHomotopy

#check @TopComb.Smith.quotientHomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.quotientHomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientHomologyMap_eq_of_areContiguous

#check @TopComb.Smith.quotientCohomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.quotientCohomologyMap_eq_of_areContiguous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.quotientCohomologyMap_eq_of_areContiguous
