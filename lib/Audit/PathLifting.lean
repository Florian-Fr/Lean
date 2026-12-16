module

import TopComb.TransformationGroups.PathLifting
import TopComb.TransformationGroups.OrbitFundamentalGroup

/-! # Axiom audit of the library: path lifting and fundamental groups of orbit spaces

Prints the results on sections over arcs, path lifting and fundamental groups and first homology of
orbit spaces (Section II.6 of Bredon's *Introduction to Compact Transformation Groups*) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/PathLifting.lean`. -/

#check TopComb.IsSectionOn
/-- info: 'TopComb.IsSectionOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn

#check TopComb.IsSectionOn.mono
/-- info: 'TopComb.IsSectionOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn.mono

#check TopComb.IsSectionOn.congr
/-- info: 'TopComb.IsSectionOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn.congr

#check TopComb.IsSectionOn.smul
/-- info: 'TopComb.IsSectionOn.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn.smul

#check TopComb.isSectionOn_piecewise
/-- info: 'TopComb.isSectionOn_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSectionOn_piecewise

#check TopComb.IsSectionOn.glue_right
/-- info: 'TopComb.IsSectionOn.glue_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn.glue_right

#check TopComb.IsSectionOn.glue_left
/-- info: 'TopComb.IsSectionOn.glue_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSectionOn.glue_left

#check TopComb.real_induction_Icc
/-- info: 'TopComb.real_induction_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.real_induction_Icc

#check TopComb.exists_extend_right
/-- info: 'TopComb.exists_extend_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend_right

#check TopComb.exists_isSectionOn_Icc
/-- info: 'TopComb.exists_isSectionOn_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSectionOn_Icc

#check TopComb.exists_extend
/-- info: 'TopComb.exists_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend

#check TopComb.exists_Icc_exhaustion
/-- info: 'TopComb.exists_Icc_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_Icc_exhaustion

#check TopComb.exists_isSectionOn_of_ordConnected
/-- info: 'TopComb.exists_isSectionOn_of_ordConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSectionOn_of_ordConnected

#check TopComb.exists_isSectionOn_of_isOpen_inter
/-- info: 'TopComb.exists_isSectionOn_of_isOpen_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSectionOn_of_isOpen_inter

#check TopComb.exists_section_of_isEmbedding
/-- info: 'TopComb.exists_section_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_isEmbedding

#check TopComb.exists_section_of_homeomorph
/-- info: 'TopComb.exists_section_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_homeomorph

#check TopComb.exists_section_of_homeomorph_unitInterval
/-- info: 'TopComb.exists_section_of_homeomorph_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_homeomorph_unitInterval

#check TopComb.exists_lift_path
/-- info: 'TopComb.exists_lift_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_path

#check TopComb.exists_lift_path_of_mk_eq
/-- info: 'TopComb.exists_lift_path_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_path_of_mk_eq

#check TopComb.orbitMap
/-- info: 'TopComb.orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMap

#check TopComb.orbitMap_apply
/-- info: 'TopComb.orbitMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMap_apply

#check TopComb.locallyPathConnectedSpace_of_isFiniteDimRealLieGroup
/-- info: 'TopComb.locallyPathConnectedSpace_of_isFiniteDimRealLieGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_of_isFiniteDimRealLieGroup

#check TopComb.isPathConnected_orbit
/-- info: 'TopComb.isPathConnected_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPathConnected_orbit

#check TopComb.fundamentalGroup_map_orbitMap_surjective_of_isPathConnected
/-- info: 'TopComb.fundamentalGroup_map_orbitMap_surjective_of_isPathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalGroup_map_orbitMap_surjective_of_isPathConnected

#check TopComb.fundamentalGroup_map_orbitMap_surjective
/-- info: 'TopComb.fundamentalGroup_map_orbitMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fundamentalGroup_map_orbitMap_surjective

#check TopComb.simplyConnectedSpace_orbitRel_quotient
/-- info: 'TopComb.simplyConnectedSpace_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_orbitRel_quotient

#check TopComb.IsLocallySimplyConnected
/-- info: 'TopComb.IsLocallySimplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySimplyConnected

#check TopComb.isLocallySimplyConnected_orbitRel_quotient
/-- info: 'TopComb.isLocallySimplyConnected_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySimplyConnected_orbitRel_quotient

#check TopComb.exists_pow_mem_connectedComponent_one
/-- info: 'TopComb.exists_pow_mem_connectedComponent_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_mem_connectedComponent_one

#check TopComb.exists_pow_mem_range_fundamentalGroup_map
/-- info: 'TopComb.exists_pow_mem_range_fundamentalGroup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pow_mem_range_fundamentalGroup_map

#check TopComb.exists_nsmul_mem_range_singularHomologyMap
/-- info: 'TopComb.exists_nsmul_mem_range_singularHomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nsmul_mem_range_singularHomologyMap

#check TopComb.additive_extendScalars_int_rat
/-- info: 'TopComb.additive_extendScalars_int_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.additive_extendScalars_int_rat

#check TopComb.extendScalars_map_surjective
/-- info: 'TopComb.extendScalars_map_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendScalars_map_surjective

#check TopComb.extendScalarsIntRatIso
/-- info: 'TopComb.extendScalarsIntRatIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendScalarsIntRatIso

#check TopComb.singularHomologyMap_orbitMap_surjective_rat
/-- info: 'TopComb.singularHomologyMap_orbitMap_surjective_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyMap_orbitMap_surjective_rat
