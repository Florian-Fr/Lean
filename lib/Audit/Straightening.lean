module

import TopComb.TransformationGroups.StraighteningGeneral

/-! # Axiom audit of the library: the Straightening Lemma

Prints the statements of the modules `TopComb.TransformationGroups.EquivariantHomeomorphGroup`
and `TopComb.TransformationGroups.Straightening*` (the topological group `Homeo_I^G(M_π)`, the
cross-section model, Lemma V.4.1 of Bredon's *Introduction to Compact Transformation Groups* and
the group `S(π)`) and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/Straightening.lean`. -/

open scoped TopComb.CompactOpenHomeomorph

#check TopComb.homeomorphCompactOpen
/-- info: 'TopComb.homeomorphCompactOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphCompactOpen

#check TopComb.isInducing_homeomorph_toContinuousMap
/-- info: 'TopComb.isInducing_homeomorph_toContinuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInducing_homeomorph_toContinuousMap

#check TopComb.continuous_homeomorph_toContinuousMap
/-- info: 'TopComb.continuous_homeomorph_toContinuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_homeomorph_toContinuousMap

#check TopComb.isEmbedding_homeomorph_toContinuousMap
/-- info: 'TopComb.isEmbedding_homeomorph_toContinuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_homeomorph_toContinuousMap

#check TopComb.t2Space_homeomorph
/-- info: 'TopComb.t2Space_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_homeomorph

#check TopComb.continuous_homeomorph_iff
/-- info: 'TopComb.continuous_homeomorph_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_homeomorph_iff

#check TopComb.continuous_homeomorph_mul
/-- info: 'TopComb.continuous_homeomorph_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_homeomorph_mul

#check TopComb.continuous_homeomorph_inv
/-- info: 'TopComb.continuous_homeomorph_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_homeomorph_inv

#check TopComb.isTopologicalGroup_homeomorph
/-- info: 'TopComb.isTopologicalGroup_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicalGroup_homeomorph

#check TopComb.homeomorphConjEquiv
/-- info: 'TopComb.homeomorphConjEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphConjEquiv

#check TopComb.homeomorphConjEquiv_apply
/-- info: 'TopComb.homeomorphConjEquiv_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphConjEquiv_apply

#check TopComb.homeomorphConj
/-- info: 'TopComb.homeomorphConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphConj

#check TopComb.homeomorphConj_apply
/-- info: 'TopComb.homeomorphConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphConj_apply

#check TopComb.homeomorphOverSubgroup
/-- info: 'TopComb.homeomorphOverSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOverSubgroup

#check TopComb.mem_homeomorphOverSubgroup
/-- info: 'TopComb.mem_homeomorphOverSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_homeomorphOverSubgroup

#check TopComb.equivariantHomeomorphOver
/-- info: 'TopComb.equivariantHomeomorphOver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomeomorphOver

#check TopComb.mem_equivariantHomeomorphOver
/-- info: 'TopComb.mem_equivariantHomeomorphOver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_equivariantHomeomorphOver

#check TopComb.MappingCylinder.raiseAt
/-- info: 'TopComb.MappingCylinder.raiseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raiseAt

#check TopComb.MappingCylinder.raiseAt_mkCyl
/-- info: 'TopComb.MappingCylinder.raiseAt_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raiseAt_mkCyl

#check TopComb.MappingCylinder.raiseAt_mkBase
/-- info: 'TopComb.MappingCylinder.raiseAt_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raiseAt_mkBase

#check TopComb.MappingCylinder.raise
/-- info: 'TopComb.MappingCylinder.raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raise

#check TopComb.MappingCylinder.raise_mkCyl
/-- info: 'TopComb.MappingCylinder.raise_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raise_mkCyl

#check TopComb.MappingCylinder.raise_mkBase
/-- info: 'TopComb.MappingCylinder.raise_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raise_mkBase

#check TopComb.MappingCylinder.height_raise
/-- info: 'TopComb.MappingCylinder.height_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.height_raise

#check TopComb.MappingCylinder.proj_raise
/-- info: 'TopComb.MappingCylinder.proj_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_raise

#check TopComb.MappingCylinder.raise_of_le
/-- info: 'TopComb.MappingCylinder.raise_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.raise_of_le

#check TopComb.MappingCylinder.isOpen_height_lt_one
/-- info: 'TopComb.MappingCylinder.isOpen_height_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.isOpen_height_lt_one

#check TopComb.MappingCylinder.height_lt_one_of_mkCyl
/-- info: 'TopComb.MappingCylinder.height_lt_one_of_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.height_lt_one_of_mkCyl

#check TopComb.MappingCylinder.cylCoord
/-- info: 'TopComb.MappingCylinder.cylCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylCoord

#check TopComb.MappingCylinder.cylCoord_mkCyl
/-- info: 'TopComb.MappingCylinder.cylCoord_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.cylCoord_mkCyl

#check TopComb.MappingCylinder.mkCyl_height_cylCoord
/-- info: 'TopComb.MappingCylinder.mkCyl_height_cylCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mkCyl_height_cylCoord

#check TopComb.MappingCylinder.proj_eq_cylCoord
/-- info: 'TopComb.MappingCylinder.proj_eq_cylCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.proj_eq_cylCoord

#check TopComb.MappingCylinder.continuousOn_cylCoord
/-- info: 'TopComb.MappingCylinder.continuousOn_cylCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.continuousOn_cylCoord

#check TopComb.MappingCylinder.nhds_mkBase
/-- info: 'TopComb.MappingCylinder.nhds_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.nhds_mkBase

#check TopComb.fixedCosets
/-- info: 'TopComb.fixedCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCosets

#check TopComb.mk_mem_fixedCosets_iff_conj
/-- info: 'TopComb.mk_mem_fixedCosets_iff_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_fixedCosets_iff_conj

#check TopComb.stabilizer_mk_eq_iff
/-- info: 'TopComb.stabilizer_mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mk_eq_iff

#check TopComb.mk_mem_fixedCosets_iff
/-- info: 'TopComb.mk_mem_fixedCosets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_fixedCosets_iff

#check TopComb.stabilizer_eq_of_mem_fixedCosets
/-- info: 'TopComb.stabilizer_eq_of_mem_fixedCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_mem_fixedCosets

#check TopComb.mem_fixedCosets_of_stabilizer_eq
/-- info: 'TopComb.mem_fixedCosets_of_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedCosets_of_stabilizer_eq

#check TopComb.isClosed_fixedCosets
/-- info: 'TopComb.isClosed_fixedCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedCosets

#check TopComb.straighteningGroup
/-- info: 'TopComb.straighteningGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningGroup

#check TopComb.stabilizer_mkCyl
/-- info: 'TopComb.stabilizer_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mkCyl

#check TopComb.stabilizer_mkBase
/-- info: 'TopComb.stabilizer_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mkBase

#check TopComb.height_smul
/-- info: 'TopComb.height_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_smul

#check TopComb.exists_smul_eq_of_height_eq
/-- info: 'TopComb.exists_smul_eq_of_height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_height_eq

#check TopComb.cylinderTranslate
/-- info: 'TopComb.cylinderTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslate

#check TopComb.cylinderTranslate_mkCyl
/-- info: 'TopComb.cylinderTranslate_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslate_mkCyl

#check TopComb.cylinderTranslate_mkBase
/-- info: 'TopComb.cylinderTranslate_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslate_mkBase

#check TopComb.cylinderTranslate_mul
/-- info: 'TopComb.cylinderTranslate_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslate_mul

#check TopComb.cylinderTranslate_one
/-- info: 'TopComb.cylinderTranslate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslate_one

#check TopComb.cylinderTranslateHomeomorph
/-- info: 'TopComb.cylinderTranslateHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslateHomeomorph

#check TopComb.cylinderTranslateHomeomorph_apply
/-- info: 'TopComb.cylinderTranslateHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslateHomeomorph_apply

#check TopComb.cylinderTranslateHomeomorph_mem
/-- info: 'TopComb.cylinderTranslateHomeomorph_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderTranslateHomeomorph_mem

#check TopComb.straighteningHom
/-- info: 'TopComb.straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHom

#check TopComb.straighteningHom_apply_mkCyl
/-- info: 'TopComb.straighteningHom_apply_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHom_apply_mkCyl

#check TopComb.straighteningHom_apply_mkBase
/-- info: 'TopComb.straighteningHom_apply_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHom_apply_mkBase

#check TopComb.straighteningHom_ker
/-- info: 'TopComb.straighteningHom_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHom_ker

#check TopComb.straightPoints
/-- info: 'TopComb.straightPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straightPoints

#check TopComb.straightSections
/-- info: 'TopComb.straightSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straightSections

#check TopComb.mem_straightSections
/-- info: 'TopComb.mem_straightSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_straightSections

#check TopComb.identitySection
/-- info: 'TopComb.identitySection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.identitySection

#check TopComb.identitySection_apply
/-- info: 'TopComb.identitySection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.identitySection_apply

#check TopComb.stabilizer_identitySection_one
/-- info: 'TopComb.stabilizer_identitySection_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_identitySection_one

#check TopComb.identitySection_mem
/-- info: 'TopComb.identitySection_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.identitySection_mem

#check TopComb.stabilizer_apply_of_mem
/-- info: 'TopComb.stabilizer_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_apply_of_mem

#check TopComb.comp_identitySection_mem
/-- info: 'TopComb.comp_identitySection_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_identitySection_mem

#check TopComb.le_stabilizer_of_mem_straightSections
/-- info: 'TopComb.le_stabilizer_of_mem_straightSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_stabilizer_of_mem_straightSections

#check TopComb.stabilizer_one_of_mem_straightSections
/-- info: 'TopComb.stabilizer_one_of_mem_straightSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_one_of_mem_straightSections

#check TopComb.stabilizer_of_mem_straightSections
/-- info: 'TopComb.stabilizer_of_mem_straightSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_of_mem_straightSections

#check TopComb.sectionMap
/-- info: 'TopComb.sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMap

#check TopComb.sectionMap_mkCyl
/-- info: 'TopComb.sectionMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMap_mkCyl

#check TopComb.sectionMap_smul
/-- info: 'TopComb.sectionMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionMap_smul

#check TopComb.height_sectionMap
/-- info: 'TopComb.height_sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_sectionMap

#check TopComb.bijective_sectionMap
/-- info: 'TopComb.bijective_sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sectionMap

#check TopComb.t2Space_cylinder
/-- info: 'TopComb.t2Space_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_cylinder

#check TopComb.sectionToHomeomorph
/-- info: 'TopComb.sectionToHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionToHomeomorph

#check TopComb.sectionToHomeomorph_apply
/-- info: 'TopComb.sectionToHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionToHomeomorph_apply

#check TopComb.sectionToHomeomorph_mem
/-- info: 'TopComb.sectionToHomeomorph_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionToHomeomorph_mem

#check TopComb.toStraightSection
/-- info: 'TopComb.toStraightSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toStraightSection

#check TopComb.continuous_toStraightSection
/-- info: 'TopComb.continuous_toStraightSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_toStraightSection

#check TopComb.ofStraightSection
/-- info: 'TopComb.ofStraightSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofStraightSection

#check TopComb.cylinderQuotientMap
/-- info: 'TopComb.cylinderQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderQuotientMap

#check TopComb.surjective_cylinderQuotientMap
/-- info: 'TopComb.surjective_cylinderQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cylinderQuotientMap

#check TopComb.continuous_ofStraightSection
/-- info: 'TopComb.continuous_ofStraightSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ofStraightSection

#check TopComb.sectionHomeomorph
/-- info: 'TopComb.sectionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph

#check TopComb.sectionHomeomorph_apply_apply
/-- info: 'TopComb.sectionHomeomorph_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph_apply_apply

#check TopComb.sectionHomeomorph_symm_apply_mkCyl
/-- info: 'TopComb.sectionHomeomorph_symm_apply_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph_symm_apply_mkCyl

#check TopComb.exists_nhds_forall_mem_of_isCompact
/-- info: 'TopComb.exists_nhds_forall_mem_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_forall_mem_of_isCompact

#check TopComb.straightCore
/-- info: 'TopComb.straightCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straightCore

#check TopComb.mk_mem_straightCore_iff
/-- info: 'TopComb.mk_mem_straightCore_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_straightCore_iff

#check TopComb.mem_straightCore_iff
/-- info: 'TopComb.mem_straightCore_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_straightCore_iff

#check TopComb.isClosed_straightCore
/-- info: 'TopComb.isClosed_straightCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_straightCore

#check TopComb.exists_straighteningDeformation
/-- info: 'TopComb.exists_straighteningDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_straighteningDeformation

#check TopComb.mkCyl_mem_straightPoints_iff
/-- info: 'TopComb.mkCyl_mem_straightPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkCyl_mem_straightPoints_iff

#check TopComb.mkBase_mem_straightPoints_iff
/-- info: 'TopComb.mkBase_mem_straightPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkBase_mem_straightPoints_iff

#check TopComb.cylCoord_mem_fixedCosets
/-- info: 'TopComb.cylCoord_mem_fixedCosets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylCoord_mem_fixedCosets

#check TopComb.mkCyl_mem_straightPoints_of_mem
/-- info: 'TopComb.mkCyl_mem_straightPoints_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkCyl_mem_straightPoints_of_mem

#check TopComb.eventually_mkBase
/-- info: 'TopComb.eventually_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_mkBase

#check TopComb.pushMap
/-- info: 'TopComb.pushMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap

#check TopComb.pushMap_of_lt
/-- info: 'TopComb.pushMap_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_of_lt

#check TopComb.pushMap_of_not_lt
/-- info: 'TopComb.pushMap_of_not_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_of_not_lt

#check TopComb.pushMap_mkCyl
/-- info: 'TopComb.pushMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_mkCyl

#check TopComb.height_pushMap
/-- info: 'TopComb.height_pushMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_pushMap

#check TopComb.continuousOn_pushMap
/-- info: 'TopComb.continuousOn_pushMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_pushMap

#check TopComb.pushMap_mem_straightPoints
/-- info: 'TopComb.pushMap_mem_straightPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_mem_straightPoints

#check TopComb.coordDist
/-- info: 'TopComb.coordDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordDist

#check TopComb.continuousOn_coordDist
/-- info: 'TopComb.continuousOn_coordDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_coordDist

#check TopComb.StraighteningData
/-- info: 'TopComb.StraighteningData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StraighteningData

#check TopComb.nonempty_straighteningData
/-- info: 'TopComb.nonempty_straighteningData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_straighteningData

#check TopComb.constSection
/-- info: 'TopComb.constSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSection

#check TopComb.constSection_apply
/-- info: 'TopComb.constSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSection_apply

#check TopComb.constSections
/-- info: 'TopComb.constSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.constSections

#check TopComb.toSections
/-- info: 'TopComb.toSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSections

#check TopComb.toSections_apply
/-- info: 'TopComb.toSections_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSections_apply

#check TopComb.continuous_sectionEval
/-- info: 'TopComb.continuous_sectionEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectionEval

#check TopComb.homotopyRelOfFix
/-- info: 'TopComb.homotopyRelOfFix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyRelOfFix

#check TopComb.homotopyEnd
/-- info: 'TopComb.homotopyEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyEnd

#check TopComb.pushMap_zero
/-- info: 'TopComb.pushMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_zero

#check TopComb.pushMap_mkCyl_of_mem
/-- info: 'TopComb.pushMap_mkCyl_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushMap_mkCyl_of_mem

#check TopComb.pushSections
/-- info: 'TopComb.pushSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSections

#check TopComb.pushSections_apply
/-- info: 'TopComb.pushSections_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSections_apply

#check TopComb.pushSections_zero
/-- info: 'TopComb.pushSections_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSections_zero

#check TopComb.pushSections_fix
/-- info: 'TopComb.pushSections_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pushSections_fix

#check TopComb.boundFunction
/-- info: 'TopComb.boundFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundFunction

#check TopComb.continuous_boundFunction
/-- info: 'TopComb.continuous_boundFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_boundFunction

#check TopComb.sectionBound
/-- info: 'TopComb.sectionBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionBound

#check TopComb.continuous_sectionBound
/-- info: 'TopComb.continuous_sectionBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sectionBound

#check TopComb.coordDist_one
/-- info: 'TopComb.coordDist_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordDist_one

#check TopComb.sectionBound_pos
/-- info: 'TopComb.sectionBound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionBound_pos

#check TopComb.sectionBound_le
/-- info: 'TopComb.sectionBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionBound_le

#check TopComb.coordDist_lt
/-- info: 'TopComb.coordDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordDist_lt

#check TopComb.exists_pushSections_one
/-- info: 'TopComb.exists_pushSections_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pushSections_one

#check TopComb.cutLevel
/-- info: 'TopComb.cutLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cutLevel

#check TopComb.coe_cutLevel
/-- info: 'TopComb.coe_cutLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_cutLevel

#check TopComb.continuous_cutLevel
/-- info: 'TopComb.continuous_cutLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cutLevel

#check TopComb.flattenSections
/-- info: 'TopComb.flattenSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flattenSections

#check TopComb.flattenSections_apply
/-- info: 'TopComb.flattenSections_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flattenSections_apply

#check TopComb.flattenSections_zero
/-- info: 'TopComb.flattenSections_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flattenSections_zero

#check TopComb.flattenSections_fix
/-- info: 'TopComb.flattenSections_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flattenSections_fix

#check TopComb.sweepLevel
/-- info: 'TopComb.sweepLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepLevel

#check TopComb.coe_sweepLevel
/-- info: 'TopComb.coe_sweepLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_sweepLevel

#check TopComb.sweepLevel_lt_one
/-- info: 'TopComb.sweepLevel_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepLevel_lt_one

#check TopComb.continuous_sweepLevel
/-- info: 'TopComb.continuous_sweepLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sweepLevel

#check TopComb.flatSection
/-- info: 'TopComb.flatSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flatSection

#check TopComb.continuous_flatSection
/-- info: 'TopComb.continuous_flatSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_flatSection

#check TopComb.sweepValue
/-- info: 'TopComb.sweepValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepValue

#check TopComb.continuous_sweepValue
/-- info: 'TopComb.continuous_sweepValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sweepValue

#check TopComb.sweepValue_mem
/-- info: 'TopComb.sweepValue_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepValue_mem

#check TopComb.sweepSections
/-- info: 'TopComb.sweepSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepSections

#check TopComb.sweepSections_zero
/-- info: 'TopComb.sweepSections_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepSections_zero

#check TopComb.sweepSections_fix
/-- info: 'TopComb.sweepSections_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepSections_fix

#check TopComb.sweepSections_one_mem
/-- info: 'TopComb.sweepSections_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sweepSections_one_mem

#check TopComb.sectionDeformation
/-- info: 'TopComb.sectionDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionDeformation

#check TopComb.normal_subgroupOf_normalizer_inf
/-- info: 'TopComb.normal_subgroupOf_normalizer_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normal_subgroupOf_normalizer_inf

#check TopComb.straighteningQuotientEquiv
/-- info: 'TopComb.straighteningQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningQuotientEquiv

#check TopComb.straighteningQuotientEquiv_mk
/-- info: 'TopComb.straighteningQuotientEquiv_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningQuotientEquiv_mk

#check TopComb.isTopologicalGroup_straighteningGroup
/-- info: 'TopComb.isTopologicalGroup_straighteningGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicalGroup_straighteningGroup

#check TopComb.continuous_straighteningHom
/-- info: 'TopComb.continuous_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_straighteningHom

#check TopComb.isClosedEmbedding_straighteningQuotient
/-- info: 'TopComb.isClosedEmbedding_straighteningQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_straighteningQuotient

#check TopComb.sectionHomeomorph_straighteningHom
/-- info: 'TopComb.sectionHomeomorph_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph_straighteningHom

#check TopComb.sectionHomeomorph_mem_constSections_iff
/-- info: 'TopComb.sectionHomeomorph_mem_constSections_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sectionHomeomorph_mem_constSections_iff

#check TopComb.exists_strongDeformationRetraction_straighteningGroup
/-- info: 'TopComb.exists_strongDeformationRetraction_straighteningGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strongDeformationRetraction_straighteningGroup

#check TopComb.conjSubgroup
/-- info: 'TopComb.conjSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjSubgroup

#check TopComb.mem_conjSubgroup
/-- info: 'TopComb.mem_conjSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conjSubgroup

#check TopComb.isClosed_conjSubgroup
/-- info: 'TopComb.isClosed_conjSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_conjSubgroup

#check TopComb.mem_normalizer_conjSubgroup_iff
/-- info: 'TopComb.mem_normalizer_conjSubgroup_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_conjSubgroup_iff

#check TopComb.le_conjSubgroup
/-- info: 'TopComb.le_conjSubgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_conjSubgroup

#check TopComb.conjQuotientMap
/-- info: 'TopComb.conjQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjQuotientMap

#check TopComb.conjQuotientMapInv
/-- info: 'TopComb.conjQuotientMapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjQuotientMapInv

#check TopComb.conjQuotientMapInv_apply
/-- info: 'TopComb.conjQuotientMapInv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjQuotientMapInv_apply

#check TopComb.conjQuotientMap_apply_inv
/-- info: 'TopComb.conjQuotientMap_apply_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjQuotientMap_apply_inv

#check TopComb.conjQuotientMap_cosetProjection
/-- info: 'TopComb.conjQuotientMap_cosetProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjQuotientMap_cosetProjection

#check TopComb.cylinderConjMap
/-- info: 'TopComb.cylinderConjMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMap

#check TopComb.cylinderConjMapInv
/-- info: 'TopComb.cylinderConjMapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMapInv

#check TopComb.cylinderConjMap_mkCyl
/-- info: 'TopComb.cylinderConjMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMap_mkCyl

#check TopComb.cylinderConjMap_mkBase
/-- info: 'TopComb.cylinderConjMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMap_mkBase

#check TopComb.cylinderConjMapInv_mkCyl
/-- info: 'TopComb.cylinderConjMapInv_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMapInv_mkCyl

#check TopComb.cylinderConjMapInv_mkBase
/-- info: 'TopComb.cylinderConjMapInv_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjMapInv_mkBase

#check TopComb.cylinderConjHomeomorph
/-- info: 'TopComb.cylinderConjHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjHomeomorph

#check TopComb.cylinderConjHomeomorph_smul
/-- info: 'TopComb.cylinderConjHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderConjHomeomorph_smul

#check TopComb.height_cylinderConjHomeomorph
/-- info: 'TopComb.height_cylinderConjHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.height_cylinderConjHomeomorph

#check TopComb.homeomorphConj_mem_iff
/-- info: 'TopComb.homeomorphConj_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphConj_mem_iff

#check TopComb.straighteningGroupHomeomorph
/-- info: 'TopComb.straighteningGroupHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningGroupHomeomorph

#check TopComb.straighteningHomOf
/-- info: 'TopComb.straighteningHomOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHomOf

#check TopComb.straighteningHomOf_apply
/-- info: 'TopComb.straighteningHomOf_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHomOf_apply

#check TopComb.straighteningHomOf_apply_mkCyl
/-- info: 'TopComb.straighteningHomOf_apply_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHomOf_apply_mkCyl

#check TopComb.straighteningHomOf_apply_mkBase
/-- info: 'TopComb.straighteningHomOf_apply_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHomOf_apply_mkBase

#check TopComb.straighteningHomOf_ker
/-- info: 'TopComb.straighteningHomOf_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningHomOf_ker

#check TopComb.straighteningSubgroup
/-- info: 'TopComb.straighteningSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningSubgroup

#check TopComb.exists_strongDeformationRetraction_straighteningSubgroup
/-- info: 'TopComb.exists_strongDeformationRetraction_straighteningSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strongDeformationRetraction_straighteningSubgroup
