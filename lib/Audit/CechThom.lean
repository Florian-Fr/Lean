module

import TopComb.Cech.Gysin

/-!
# Axiom audit for the Thom isomorphism and the Gysin sequence of a free circle action

`Cech/TripleExcision.lean`, `Cech/CupUnion.lean`, `Cech/TripleGluing.lean`: closed excision for
maps of triples, the cup product `Ȟ(E, S) ⊗ Ȟ_E(A₁, A₂) → Ȟ_E(S ∪ A₁, S ∪ A₂)` and the gluing of
classes of pairs along a closed covering. `Cech/ThomMaps.lean`: Thom maps and the transfer of the
Thom property along the sequences of triples and along local models. `Cech/DiskThom.lean`: the
Thom class of the product disk bundle `C × (D², S¹)` and its Thom isomorphism.
`Cech/FinitisticCover.lean`, `Cech/CircleBundle.lean`: finite closed coverings of finitistic
spaces with sections of a free circle action, and the disk charts of its mapping cylinder.
`Cech/DiskRotation.lean`: rotations fix the Thom class of the product bundle.
`Cech/ThomClass.lean`, `Cech/ThomIsomorphism.lean`, `Cech/Gysin.lean`: the Thom class, the Thom
isomorphism, the Euler class and the Gysin sequence of a free circle action with finitistic orbit
space (Bredon, *Introduction to Compact Transformation Groups*, p. 161). Every guarded axiom list
is contained in `[propext, Classical.choice, Quot.sound]`.
Run with `lake env lean -DwarningAsError=true Audit/CechThom.lean`.
-/

#check TopComb.Cech.bijective_cohomologyInMap_homeomorph
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_homeomorph

#check TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding

#check TopComb.Cech.bijective_cohomologyInMap_excision_aux
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_excision_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_excision_aux

#check TopComb.Cech.bijective_cohomologyInMap_excision
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_excision

#check TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding_of_subset
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_of_isClosedEmbedding_of_subset

#check TopComb.Smith.tripleInclusion_cupCochain_congr_right_union
/-- info: 'TopComb.Smith.tripleInclusion_cupCochain_congr_right_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleInclusion_cupCochain_congr_right_union

#check TopComb.Smith.tripleCupLeft_leibniz_union
/-- info: 'TopComb.Smith.tripleCupLeft_leibniz_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupLeft_leibniz_union

#check TopComb.Smith.triplePairingLeftUnion
/-- info: 'TopComb.Smith.triplePairingLeftUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.triplePairingLeftUnion

#check TopComb.Smith.tripleCupHomLeftUnion
/-- info: 'TopComb.Smith.tripleCupHomLeftUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCupHomLeftUnion

#check TopComb.Smith.tripleProjection_cupCochain_d_tripleLift_union
/-- info: 'TopComb.Smith.tripleProjection_cupCochain_d_tripleLift_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleProjection_cupCochain_d_tripleLift_union

#check TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeftUnion
/-- info: 'TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeftUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyConnecting_tripleCupHomLeftUnion

#check TopComb.Smith.relChainComplexMap_id_cupCochain
/-- info: 'TopComb.Smith.relChainComplexMap_id_cupCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_id_cupCochain

#check TopComb.Smith.cohomologyMap_tripleChainMap_tripleCupHomLeftUnion
/-- info: 'TopComb.Smith.cohomologyMap_tripleChainMap_tripleCupHomLeftUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_tripleChainMap_tripleCupHomLeftUnion

#check TopComb.Cech.unionTrace
/-- info: 'TopComb.Cech.unionTrace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionTrace

#check TopComb.Cech.unionTrace_subset
/-- info: 'TopComb.Cech.unionTrace_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionTrace_subset

#check TopComb.Cech.unionTrace_subset_union
/-- info: 'TopComb.Cech.unionTrace_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionTrace_subset_union

#check TopComb.Cech.unionExcision
/-- info: 'TopComb.Cech.unionExcision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionExcision

#check TopComb.Cech.bijective_unionExcision
/-- info: 'TopComb.Cech.bijective_unionExcision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_unionExcision

#check TopComb.Cech.unionExcisionEquiv
/-- info: 'TopComb.Cech.unionExcisionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionExcisionEquiv

#check TopComb.Cech.cupInUnion
/-- info: 'TopComb.Cech.cupInUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cupInUnion

#check TopComb.Cech.unionExcision_cupInUnion
/-- info: 'TopComb.Cech.unionExcision_cupInUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unionExcision_cupInUnion

#check TopComb.Cech.cohomologyToIn_cupInUnion
/-- info: 'TopComb.Cech.cohomologyToIn_cupInUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_cupInUnion

#check TopComb.Cech.cohomologyInConnecting_cupInUnion
/-- info: 'TopComb.Cech.cohomologyInConnecting_cupInUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_cupInUnion

#check TopComb.Cech.cohomologyMapOfSubset_refl
/-- info: 'TopComb.Cech.cohomologyMapOfSubset_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset_refl

#check TopComb.Cech.thomMap
/-- info: 'TopComb.Cech.thomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomMap

#check TopComb.Cech.thomMap_apply
/-- info: 'TopComb.Cech.thomMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomMap_apply

#check TopComb.Cech.thomMapIn
/-- info: 'TopComb.Cech.thomMapIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomMapIn

#check TopComb.Cech.thomMapIn_apply
/-- info: 'TopComb.Cech.thomMapIn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomMapIn_apply

#check TopComb.Cech.thomMap_cohomologyMapOfSubset
/-- info: 'TopComb.Cech.thomMap_cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomMap_cohomologyMapOfSubset

#check TopComb.Cech.cohomologyToIn_thomMap
/-- info: 'TopComb.Cech.cohomologyToIn_thomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn_thomMap

#check TopComb.Cech.cohomologyInConnecting_thomMapIn
/-- info: 'TopComb.Cech.cohomologyInConnecting_thomMapIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting_thomMapIn

#check TopComb.Cech.IsThom
/-- info: 'TopComb.Cech.IsThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThom

#check TopComb.Cech.IsThomIn
/-- info: 'TopComb.Cech.IsThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomIn

#check TopComb.Cech.eq_zero_of_subsingleton
/-- info: 'TopComb.Cech.eq_zero_of_subsingleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_subsingleton

#check TopComb.Cech.IsThom.of_isThomIn_left
/-- info: 'TopComb.Cech.IsThom.of_isThomIn_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThom.of_isThomIn_left

#check TopComb.Cech.IsThom.of_isThomIn_right
/-- info: 'TopComb.Cech.IsThom.of_isThomIn_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThom.of_isThomIn_right

#check TopComb.Cech.IsThomIn.of_isThom
/-- info: 'TopComb.Cech.IsThomIn.of_isThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomIn.of_isThom

#check TopComb.Cech.pairRestrict
/-- info: 'TopComb.Cech.pairRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairRestrict

#check TopComb.Cech.pairMap
/-- info: 'TopComb.Cech.pairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairMap

#check TopComb.Cech.pairMap_pairRestrict
/-- info: 'TopComb.Cech.pairMap_pairRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairMap_pairRestrict

#check TopComb.Cech.pairMap_comp
/-- info: 'TopComb.Cech.pairMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairMap_comp

#check TopComb.Cech.glueTrace
/-- info: 'TopComb.Cech.glueTrace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.glueTrace

#check TopComb.Cech.glueVal
/-- info: 'TopComb.Cech.glueVal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.glueVal

#check TopComb.Cech.range_glueVal
/-- info: 'TopComb.Cech.range_glueVal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_glueVal

#check TopComb.Cech.isClosedEmbedding_glueVal
/-- info: 'TopComb.Cech.isClosedEmbedding_glueVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_glueVal

#check TopComb.Cech.pairMap_glueVal_pairRestrict
/-- info: 'TopComb.Cech.pairMap_glueVal_pairRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairMap_glueVal_pairRestrict

#check TopComb.Cech.cohomologyInMap_cohomologyToIn
/-- info: 'TopComb.Cech.cohomologyInMap_cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_cohomologyToIn

#check TopComb.Cech.bijective_pairMap
/-- info: 'TopComb.Cech.bijective_pairMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_pairMap

#check TopComb.Cech.exists_pairRestrict_eq
/-- info: 'TopComb.Cech.exists_pairRestrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_pairRestrict_eq

#check TopComb.Cech.eq_zero_of_pairRestrict_eq_zero
/-- info: 'TopComb.Cech.eq_zero_of_pairRestrict_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_pairRestrict_eq_zero

#check TopComb.Cech.cohomologyMap_one
/-- info: 'TopComb.Cech.cohomologyMap_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_one

#check TopComb.Cech.bijective_cohomologyInConnecting
/-- info: 'TopComb.Cech.bijective_cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInConnecting

#check TopComb.Cech.segEnds
/-- info: 'TopComb.Cech.segEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segEnds

#check TopComb.Cech.segTop
/-- info: 'TopComb.Cech.segTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segTop

#check TopComb.Cech.diskLow
/-- info: 'TopComb.Cech.diskLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskLow

#check TopComb.Cech.isClosed_segEnds
/-- info: 'TopComb.Cech.isClosed_segEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_segEnds

#check TopComb.Cech.isClosed_segTop
/-- info: 'TopComb.Cech.isClosed_segTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_segTop

#check TopComb.Cech.isClosed_diskLow
/-- info: 'TopComb.Cech.isClosed_diskLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_diskLow

#check TopComb.Cech.segTop_subset_segEnds
/-- info: 'TopComb.Cech.segTop_subset_segEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segTop_subset_segEnds

#check TopComb.Cech.diskLow_subset_diskCircle
/-- info: 'TopComb.Cech.diskLow_subset_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskLow_subset_diskCircle

#check TopComb.Cech.segBot
/-- info: 'TopComb.Cech.segBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBot

#check TopComb.Cech.continuous_segBot
/-- info: 'TopComb.Cech.continuous_segBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_segBot

#check TopComb.Cech.isClosedEmbedding_segBot
/-- info: 'TopComb.Cech.isClosedEmbedding_segBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_segBot

#check TopComb.Cech.range_segBot_subset
/-- info: 'TopComb.Cech.range_segBot_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_segBot_subset

#check TopComb.Cech.segEnds_subset
/-- info: 'TopComb.Cech.segEnds_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segEnds_subset

#check TopComb.Cech.segBot_preimage_segTop
/-- info: 'TopComb.Cech.segBot_preimage_segTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBot_preimage_segTop

#check TopComb.Cech.arcPoint
/-- info: 'TopComb.Cech.arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.arcPoint

#check TopComb.Cech.arcPoint_re
/-- info: 'TopComb.Cech.arcPoint_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.arcPoint_re

#check TopComb.Cech.arcPoint_im
/-- info: 'TopComb.Cech.arcPoint_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.arcPoint_im

#check TopComb.Cech.norm_arcPoint
/-- info: 'TopComb.Cech.norm_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_arcPoint

#check TopComb.Cech.continuous_arcPoint
/-- info: 'TopComb.Cech.continuous_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_arcPoint

#check TopComb.Cech.injective_arcPoint
/-- info: 'TopComb.Cech.injective_arcPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_arcPoint

#check TopComb.Cech.segArc
/-- info: 'TopComb.Cech.segArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segArc

#check TopComb.Cech.continuous_segArc
/-- info: 'TopComb.Cech.continuous_segArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_segArc

#check TopComb.Cech.isClosedEmbedding_segArc
/-- info: 'TopComb.Cech.isClosedEmbedding_segArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_segArc

#check TopComb.Cech.range_segArc_subset
/-- info: 'TopComb.Cech.range_segArc_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_segArc_subset

#check TopComb.Cech.diskCircle_subset
/-- info: 'TopComb.Cech.diskCircle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCircle_subset

#check TopComb.Cech.segArc_preimage_diskLow
/-- info: 'TopComb.Cech.segArc_preimage_diskLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segArc_preimage_diskLow

#check TopComb.Cech.segShift_mem
/-- info: 'TopComb.Cech.segShift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segShift_mem

#check TopComb.Cech.segShift
/-- info: 'TopComb.Cech.segShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segShift

#check TopComb.Cech.segShiftHomotopy
/-- info: 'TopComb.Cech.segShiftHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segShiftHomotopy

#check TopComb.Cech.subsingleton_cohomology_segTop
/-- info: 'TopComb.Cech.subsingleton_cohomology_segTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_segTop

#check TopComb.Cech.norm_diskPush_le
/-- info: 'TopComb.Cech.norm_diskPush_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_diskPush_le

#check TopComb.Cech.diskLowPush
/-- info: 'TopComb.Cech.diskLowPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskLowPush

#check TopComb.Cech.diskLowHomotopy
/-- info: 'TopComb.Cech.diskLowHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskLowHomotopy

#check TopComb.Cech.subsingleton_cohomology_diskLow
/-- info: 'TopComb.Cech.subsingleton_cohomology_diskLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_diskLow

#check TopComb.Cech.cohomologyInMap_cohomologyToIn'
/-- info: 'TopComb.Cech.cohomologyInMap_cohomologyToIn'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_cohomologyToIn'

#check TopComb.Cech.segBotMap
/-- info: 'TopComb.Cech.segBotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBotMap

#check TopComb.Cech.segArcMap
/-- info: 'TopComb.Cech.segArcMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segArcMap

#check TopComb.Cech.bijective_segBotMap
/-- info: 'TopComb.Cech.bijective_segBotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segBotMap

#check TopComb.Cech.bijective_segArcMap
/-- info: 'TopComb.Cech.bijective_segArcMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segArcMap

#check TopComb.Cech.bijective_segTopConnecting
/-- info: 'TopComb.Cech.bijective_segTopConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segTopConnecting

#check TopComb.Cech.bijective_diskLowConnecting
/-- info: 'TopComb.Cech.bijective_diskLowConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_diskLowConnecting

#check TopComb.Cech.segClass
/-- info: 'TopComb.Cech.segClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segClass

#check TopComb.Cech.diskClassIn
/-- info: 'TopComb.Cech.diskClassIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskClassIn

#check TopComb.Cech.diskClass
/-- info: 'TopComb.Cech.diskClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskClass

#check TopComb.Cech.pointMap
/-- info: 'TopComb.Cech.pointMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pointMap

#check TopComb.Cech.continuous_pointMap
/-- info: 'TopComb.Cech.continuous_pointMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_pointMap

#check TopComb.Cech.diskCircle_subset_preimage
/-- info: 'TopComb.Cech.diskCircle_subset_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCircle_subset_preimage

#check TopComb.Cech.diskThomClass
/-- info: 'TopComb.Cech.diskThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskThomClass

#check TopComb.Cech.cohomologyMap_diskThomClass
/-- info: 'TopComb.Cech.cohomologyMap_diskThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_diskThomClass

#check TopComb.Cech.segClassC
/-- info: 'TopComb.Cech.segClassC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segClassC

#check TopComb.Cech.diskClassInC
/-- info: 'TopComb.Cech.diskClassInC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskClassInC

#check TopComb.Cech.segBotMap_segClassC
/-- info: 'TopComb.Cech.segBotMap_segClassC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBotMap_segClassC

#check TopComb.Cech.segArcMap_diskClassInC
/-- info: 'TopComb.Cech.segArcMap_diskClassInC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segArcMap_diskClassInC

#check TopComb.Cech.diskThomClass_eq
/-- info: 'TopComb.Cech.diskThomClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskThomClass_eq

#check TopComb.Cech.bijective_cohomologyMapOfSubset_of_eq
/-- info: 'TopComb.Cech.bijective_cohomologyMapOfSubset_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMapOfSubset_of_eq

#check TopComb.Cech.cohomologyMap_cohomologyMap_apply
/-- info: 'TopComb.Cech.cohomologyMap_cohomologyMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cohomologyMap_apply

#check TopComb.Cech.fstMap
/-- info: 'TopComb.Cech.fstMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fstMap

#check TopComb.Cech.segThomIn
/-- info: 'TopComb.Cech.segThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segThomIn

#check TopComb.Cech.diskThomIn
/-- info: 'TopComb.Cech.diskThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskThomIn

#check TopComb.Cech.fst_preimage_subset_segArc
/-- info: 'TopComb.Cech.fst_preimage_subset_segArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fst_preimage_subset_segArc

#check TopComb.Cech.segBotMap_segThomIn
/-- info: 'TopComb.Cech.segBotMap_segThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segBotMap_segThomIn

#check TopComb.Cech.segArcMap_diskThomIn
/-- info: 'TopComb.Cech.segArcMap_diskThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.segArcMap_diskThomIn

#check TopComb.Cech.cohomologyMapOfSubset_thomMap
/-- info: 'TopComb.Cech.cohomologyMapOfSubset_thomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset_thomMap

#check TopComb.Cech.diskCircle_union_empty
/-- info: 'TopComb.Cech.diskCircle_union_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCircle_union_empty

#check TopComb.Cech.bijective_segThomIn
/-- info: 'TopComb.Cech.bijective_segThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_segThomIn

#check TopComb.Cech.bijective_diskThomIn
/-- info: 'TopComb.Cech.bijective_diskThomIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_diskThomIn

#check TopComb.Cech.bijective_thomMap_diskThomClass
/-- info: 'TopComb.Cech.bijective_thomMap_diskThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_thomMap_diskThomClass

#check TopComb.Cech.isThom_diskThomClass_empty
/-- info: 'TopComb.Cech.isThom_diskThomClass_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThom_diskThomClass_empty

#check TopComb.Cech.isThom_diskThomClass
/-- info: 'TopComb.Cech.isThom_diskThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThom_diskThomClass

#check TopComb.Cech.ostrandSet
/-- info: 'TopComb.Cech.ostrandSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ostrandSet

#check TopComb.Cech.isOpen_ostrandSet
/-- info: 'TopComb.Cech.isOpen_ostrandSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOpen_ostrandSet

#check TopComb.Cech.disjoint_ostrandSet
/-- info: 'TopComb.Cech.disjoint_ostrandSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.disjoint_ostrandSet

#check TopComb.Cech.ostrandSet_subset
/-- info: 'TopComb.Cech.ostrandSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ostrandSet_subset

#check TopComb.Cech.posFinset
/-- info: 'TopComb.Cech.posFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.posFinset

#check TopComb.Cech.mem_posFinset
/-- info: 'TopComb.Cech.mem_posFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_posFinset

#check TopComb.Cech.mem_ostrandSet_posFinset
/-- info: 'TopComb.Cech.mem_ostrandSet_posFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_ostrandSet_posFinset

#check TopComb.Cech.posFinset_nonempty
/-- info: 'TopComb.Cech.posFinset_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.posFinset_nonempty

#check TopComb.Cech.Finitistic.exists_closed_cover
/-- info: 'TopComb.Cech.Finitistic.exists_closed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic.exists_closed_cover

#check TopComb.Cech.diskDir
/-- info: 'TopComb.Cech.diskDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskDir

#check TopComb.Cech.norm_mul_diskDir
/-- info: 'TopComb.Cech.norm_mul_diskDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_mul_diskDir

#check TopComb.Cech.coe_diskDir
/-- info: 'TopComb.Cech.coe_diskDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_diskDir

#check TopComb.Cech.diskDir_of_norm_eq_one
/-- info: 'TopComb.Cech.diskDir_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskDir_of_norm_eq_one

#check TopComb.Cech.continuousAt_diskDir
/-- info: 'TopComb.Cech.continuousAt_diskDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousAt_diskDir

#check TopComb.Cech.diskDir_mul
/-- info: 'TopComb.Cech.diskDir_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskDir_mul

#check TopComb.Cech.circleProj
/-- info: 'TopComb.Cech.circleProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleProj

#check TopComb.Cech.CircleCyl
/-- info: 'TopComb.Cech.CircleCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleCyl

#check TopComb.Cech.circleProj_apply
/-- info: 'TopComb.Cech.circleProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleProj_apply

#check TopComb.Cech.circleProj_smul
/-- info: 'TopComb.Cech.circleProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleProj_smul

#check TopComb.Cech.exists_smul_eq_of_circleProj_eq
/-- info: 'TopComb.Cech.exists_smul_eq_of_circleProj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_smul_eq_of_circleProj_eq

#check TopComb.Cech.diskHeight
/-- info: 'TopComb.Cech.diskHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHeight

#check TopComb.Cech.continuous_diskHeight
/-- info: 'TopComb.Cech.continuous_diskHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_diskHeight

#check TopComb.Cech.diskHeight_lt_one
/-- info: 'TopComb.Cech.diskHeight_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHeight_lt_one

#check TopComb.Cech.diskHeight_eq_one
/-- info: 'TopComb.Cech.diskHeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskHeight_eq_one

#check TopComb.Cech.diskChart
/-- info: 'TopComb.Cech.diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart

#check TopComb.Cech.diskChart_of_eq_zero
/-- info: 'TopComb.Cech.diskChart_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart_of_eq_zero

#check TopComb.Cech.proj_diskChart
/-- info: 'TopComb.Cech.proj_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_diskChart

#check TopComb.Cech.diskChart_comp
/-- info: 'TopComb.Cech.diskChart_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart_comp

#check TopComb.Cech.diskChart_preimage_range_incl
/-- info: 'TopComb.Cech.diskChart_preimage_range_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart_preimage_range_incl

#check TopComb.Cech.diskRot
/-- info: 'TopComb.Cech.diskRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRot

#check TopComb.Cech.diskRot_preimage_diskCircle
/-- info: 'TopComb.Cech.diskRot_preimage_diskCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRot_preimage_diskCircle

#check TopComb.Cech.diskChart_smul
/-- info: 'TopComb.Cech.diskChart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart_smul

#check TopComb.Cech.continuous_diskRot
/-- info: 'TopComb.Cech.continuous_diskRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_diskRot

#check TopComb.Cech.continuous_diskChart
/-- info: 'TopComb.Cech.continuous_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_diskChart

#check TopComb.Cech.range_diskChart
/-- info: 'TopComb.Cech.range_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_diskChart

#check TopComb.Cech.injective_diskChart
/-- info: 'TopComb.Cech.injective_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_diskChart

#check TopComb.Cech.isClosedEmbedding_diskChart
/-- info: 'TopComb.Cech.isClosedEmbedding_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_diskChart

#check TopComb.Cech.exists_diskRot
/-- info: 'TopComb.Cech.exists_diskRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_diskRot

#check TopComb.Cech.HasCircleSection
/-- info: 'TopComb.Cech.HasCircleSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasCircleSection

#check TopComb.Cech.HasCircleSection.mono
/-- info: 'TopComb.Cech.HasCircleSection.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasCircleSection.mono

#check TopComb.Cech.hasCircleSection_sUnion
/-- info: 'TopComb.Cech.hasCircleSection_sUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasCircleSection_sUnion

#check TopComb.Cech.exists_local_section
/-- info: 'TopComb.Cech.exists_local_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_local_section

#check TopComb.Cech.exists_closed_cover_sections
/-- info: 'TopComb.Cech.exists_closed_cover_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_closed_cover_sections

#check TopComb.Cech.cohomologyInMap_cohomologyInMap_apply
/-- info: 'TopComb.Cech.cohomologyInMap_cohomologyInMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_cohomologyInMap_apply

#check TopComb.Cech.bijective_cohomologyInMap_id
/-- info: 'TopComb.Cech.bijective_cohomologyInMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyInMap_id

#check TopComb.Cech.bijective_cohomologyToIn_univ
/-- info: 'TopComb.Cech.bijective_cohomologyToIn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyToIn_univ

#check TopComb.Cech.diskCircle_preimage_prodMap
/-- info: 'TopComb.Cech.diskCircle_preimage_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskCircle_preimage_prodMap

#check TopComb.Cech.range_prodMap_subtypeVal
/-- info: 'TopComb.Cech.range_prodMap_subtypeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.range_prodMap_subtypeVal

#check TopComb.Cech.isClosedEmbedding_prodMap_subtypeVal
/-- info: 'TopComb.Cech.isClosedEmbedding_prodMap_subtypeVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedEmbedding_prodMap_subtypeVal

#check TopComb.Cech.diskRestrict
/-- info: 'TopComb.Cech.diskRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRestrict

#check TopComb.Cech.eq_of_diskRestrict_eq
/-- info: 'TopComb.Cech.eq_of_diskRestrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_diskRestrict_eq

#check TopComb.Cech.circleSmulDisk
/-- info: 'TopComb.Cech.circleSmulDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleSmulDisk

#check TopComb.Cech.continuous_circleSmulDisk
/-- info: 'TopComb.Cech.continuous_circleSmulDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_circleSmulDisk

#check TopComb.Cech.mem_slitPlane_of_re_nonneg
/-- info: 'TopComb.Cech.mem_slitPlane_of_re_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_slitPlane_of_re_nonneg

#check TopComb.Cech.diskRestrict_diskRot
/-- info: 'TopComb.Cech.diskRestrict_diskRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRestrict_diskRot

#check TopComb.Cech.cohomologyMap_diskRot_diskThomClass
/-- info: 'TopComb.Cech.cohomologyMap_diskRot_diskThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_diskRot_diskThomClass

#check TopComb.Cech.subsingleton_cohomologyIn_self
/-- info: 'TopComb.Cech.subsingleton_cohomologyIn_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomologyIn_self

#check TopComb.Cech.subsingleton_cohomologyIn_of_subset
/-- info: 'TopComb.Cech.subsingleton_cohomologyIn_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomologyIn_of_subset

#check TopComb.Cech.circleFace
/-- info: 'TopComb.Cech.circleFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleFace

#check TopComb.Cech.circleCylProj
/-- info: 'TopComb.Cech.circleCylProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleCylProj

#check TopComb.Cech.cylOver
/-- info: 'TopComb.Cech.cylOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylOver

#check TopComb.Cech.IsThomClass
/-- info: 'TopComb.Cech.IsThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass

#check TopComb.Cech.diskChart_mem_cylOver
/-- info: 'TopComb.Cech.diskChart_mem_cylOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskChart_mem_cylOver

#check TopComb.Cech.thomChartMap
/-- info: 'TopComb.Cech.thomChartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap

#check TopComb.Cech.IsThomClassOver
/-- info: 'TopComb.Cech.IsThomClassOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClassOver

#check TopComb.Cech.thomChartMap_congr
/-- info: 'TopComb.Cech.thomChartMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap_congr

#check TopComb.Cech.thomChartMap_comp
/-- info: 'TopComb.Cech.thomChartMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap_comp

#check TopComb.Cech.thomChartMap_smul
/-- info: 'TopComb.Cech.thomChartMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap_smul

#check TopComb.Cech.thomChartMap_pairRestrict
/-- info: 'TopComb.Cech.thomChartMap_pairRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap_pairRestrict

#check TopComb.Cech.IsThomClassOver.pairRestrict
/-- info: 'TopComb.Cech.IsThomClassOver.pairRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClassOver.pairRestrict

#check TopComb.Cech.section_mem
/-- info: 'TopComb.Cech.section_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.section_mem

#check TopComb.Cech.bijective_thomChartMap
/-- info: 'TopComb.Cech.bijective_thomChartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_thomChartMap

#check TopComb.Cech.subsingleton_cohomologyIn_cylOver_one
/-- info: 'TopComb.Cech.subsingleton_cohomologyIn_cylOver_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomologyIn_cylOver_one

#check TopComb.Cech.IsThomClassOver.eq_of_section
/-- info: 'TopComb.Cech.IsThomClassOver.eq_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClassOver.eq_of_section

#check TopComb.Cech.exists_isThomClassOver_of_section
/-- info: 'TopComb.Cech.exists_isThomClassOver_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isThomClassOver_of_section

#check TopComb.Cech.isClosed_cylOver
/-- info: 'TopComb.Cech.isClosed_cylOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_cylOver

#check TopComb.Cech.isClosed_circleFace
/-- info: 'TopComb.Cech.isClosed_circleFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_circleFace

#check TopComb.Cech.isThomClassOver_empty
/-- info: 'TopComb.Cech.isThomClassOver_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThomClassOver_empty

#check TopComb.Cech.diskRestrict_eq_of_isThomClassOver
/-- info: 'TopComb.Cech.diskRestrict_eq_of_isThomClassOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.diskRestrict_eq_of_isThomClassOver

#check TopComb.Cech.IsThomClassOver.exists_union
/-- info: 'TopComb.Cech.IsThomClassOver.exists_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClassOver.exists_union

#check TopComb.Cech.globalMap
/-- info: 'TopComb.Cech.globalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.globalMap

#check TopComb.Cech.bijective_globalMap
/-- info: 'TopComb.Cech.bijective_globalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_globalMap

#check TopComb.Cech.thomChartMap_globalMap
/-- info: 'TopComb.Cech.thomChartMap_globalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomChartMap_globalMap

#check TopComb.Cech.isThomClass_iff
/-- info: 'TopComb.Cech.isThomClass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThomClass_iff

#check TopComb.Cech.exists_isThomClassOver_biUnion
/-- info: 'TopComb.Cech.exists_isThomClassOver_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isThomClassOver_biUnion

#check TopComb.Cech.IsThomClassOver.eq_biUnion
/-- info: 'TopComb.Cech.IsThomClassOver.eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClassOver.eq_biUnion

#check TopComb.Cech.exists_isThomClass
/-- info: 'TopComb.Cech.exists_isThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isThomClass

#check TopComb.Cech.IsThomClass.unique
/-- info: 'TopComb.Cech.IsThomClass.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.unique

#check TopComb.Cech.thomClass
/-- info: 'TopComb.Cech.thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomClass

#check TopComb.Cech.isThomClass_thomClass
/-- info: 'TopComb.Cech.isThomClass_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThomClass_thomClass

#check TopComb.Cech.circleQuotientMap
/-- info: 'TopComb.Cech.circleQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleQuotientMap

#check TopComb.Cech.circleQuotientMap_circleProj
/-- info: 'TopComb.Cech.circleQuotientMap_circleProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleQuotientMap_circleProj

#check TopComb.Cech.cylMap
/-- info: 'TopComb.Cech.cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylMap

#check TopComb.Cech.cylMap_mkCyl
/-- info: 'TopComb.Cech.cylMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylMap_mkCyl

#check TopComb.Cech.cylMap_diskChart
/-- info: 'TopComb.Cech.cylMap_diskChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylMap_diskChart

#check TopComb.Cech.circleFace_subset_preimage_cylMap
/-- info: 'TopComb.Cech.circleFace_subset_preimage_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleFace_subset_preimage_cylMap

#check TopComb.Cech.IsThomClass.cohomologyMap
/-- info: 'TopComb.Cech.IsThomClass.cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.cohomologyMap

#check TopComb.Cech.isThom_univ
/-- info: 'TopComb.Cech.isThom_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThom_univ

#check TopComb.Cech.IsThomClass.isThom_of_union
/-- info: 'TopComb.Cech.IsThomClass.isThom_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.isThom_of_union

#check TopComb.Cech.IsThomClass.isThom
/-- info: 'TopComb.Cech.IsThomClass.isThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.isThom

#check TopComb.Cech.bijective_thomMap_thomClass
/-- info: 'TopComb.Cech.bijective_thomMap_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_thomMap_thomClass

#check TopComb.Cech.subsingleton_cohomology_cylOver_zero
/-- info: 'TopComb.Cech.subsingleton_cohomology_cylOver_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_cylOver_zero

#check TopComb.Cech.subsingleton_cohomology_cylOver_one
/-- info: 'TopComb.Cech.subsingleton_cohomology_cylOver_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_cylOver_one

#check TopComb.Cech.eulerClass
/-- info: 'TopComb.Cech.eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerClass

#check TopComb.Cech.cylMap_mkBase
/-- info: 'TopComb.Cech.cylMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylMap_mkBase

#check TopComb.Cech.cohomologyMap_eulerClass
/-- info: 'TopComb.Cech.cohomologyMap_eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eulerClass

#check TopComb.Cech.cohomologyMap_thomClass
/-- info: 'TopComb.Cech.cohomologyMap_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_thomClass

#check TopComb.Cech.cohomologyMap_eulerClass_thomClass
/-- info: 'TopComb.Cech.cohomologyMap_eulerClass_thomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eulerClass_thomClass

#check TopComb.Cech.exact_of_ladder
/-- info: 'TopComb.Cech.exact_of_ladder' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_of_ladder

#check TopComb.Cech.gysinCup
/-- info: 'TopComb.Cech.gysinCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gysinCup

#check TopComb.Cech.cohomologyMap_id_eq_cohomologyMapOfSubset
/-- info: 'TopComb.Cech.cohomologyMap_id_eq_cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_id_eq_cohomologyMapOfSubset

#check TopComb.Cech.proj_slide
/-- info: 'TopComb.Cech.proj_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.proj_slide

#check TopComb.Cech.bijective_cohomologyMap_proj
/-- info: 'TopComb.Cech.bijective_cohomologyMap_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cohomologyMap_proj

#check TopComb.Cech.circlePullback
/-- info: 'TopComb.Cech.circlePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circlePullback

#check TopComb.Cech.cylPullback
/-- info: 'TopComb.Cech.cylPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylPullback

#check TopComb.Cech.preimage_incl_cylOver
/-- info: 'TopComb.Cech.preimage_incl_cylOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.preimage_incl_cylOver

#check TopComb.Cech.faceRestrict
/-- info: 'TopComb.Cech.faceRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.faceRestrict

#check TopComb.Cech.bijective_faceRestrict
/-- info: 'TopComb.Cech.bijective_faceRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_faceRestrict

#check TopComb.Cech.faceEquiv
/-- info: 'TopComb.Cech.faceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.faceEquiv

#check TopComb.Cech.faceRestrict_faceEquiv
/-- info: 'TopComb.Cech.faceRestrict_faceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.faceRestrict_faceEquiv

#check TopComb.Cech.faceEquiv_circlePullback
/-- info: 'TopComb.Cech.faceEquiv_circlePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.faceEquiv_circlePullback

#check TopComb.Cech.thomEquiv
/-- info: 'TopComb.Cech.thomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomEquiv

#check TopComb.Cech.thomEquiv_apply
/-- info: 'TopComb.Cech.thomEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomEquiv_apply

#check TopComb.Cech.gysinConnecting
/-- info: 'TopComb.Cech.gysinConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gysinConnecting

#check TopComb.Cech.thomEquiv_gysinConnecting
/-- info: 'TopComb.Cech.thomEquiv_gysinConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.thomEquiv_gysinConnecting

#check TopComb.Cech.cylPullback_eulerClass
/-- info: 'TopComb.Cech.cylPullback_eulerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylPullback_eulerClass

#check TopComb.Cech.cylPullback_gysinCup
/-- info: 'TopComb.Cech.cylPullback_gysinCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cylPullback_gysinCup

#check TopComb.Cech.bijective_cylPullback
/-- info: 'TopComb.Cech.bijective_cylPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_cylPullback

#check TopComb.Cech.exact_gysinCup_pullback
/-- info: 'TopComb.Cech.exact_gysinCup_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_gysinCup_pullback

#check TopComb.Cech.exact_pullback_gysinConnecting
/-- info: 'TopComb.Cech.exact_pullback_gysinConnecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pullback_gysinConnecting

#check TopComb.Cech.exact_gysinConnecting_gysinCup
/-- info: 'TopComb.Cech.exact_gysinConnecting_gysinCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_gysinConnecting_gysinCup

#check TopComb.Cech.bijective_circlePullback_zero
/-- info: 'TopComb.Cech.bijective_circlePullback_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_circlePullback_zero

#check TopComb.Cech.injective_circlePullback_one
/-- info: 'TopComb.Cech.injective_circlePullback_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_circlePullback_one

#check TopComb.Cech.cohomologyMap_thomClass_subMulAction
/-- info: 'TopComb.Cech.cohomologyMap_thomClass_subMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_thomClass_subMulAction

#check TopComb.Cech.cohomologyMap_eulerClass_subMulAction
/-- info: 'TopComb.Cech.cohomologyMap_eulerClass_subMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eulerClass_subMulAction
