module

import TopComb.TransformationGroups.FirstClassification

/-! # Axiom audit of the library: the First Classification Theorem

Prints the statements of the modules `TopComb.TransformationGroups.SpaceOverParts*` (the parts of a
`G`-space over `X` over subsets of `X`, pastings over closed covers, and the functoriality of the
spaces `W(ρ, σ, ψ)` in the pieces) and `TopComb.TransformationGroups.FirstClassification*` (the
First Classification Theorem V.5.1 of Bredon's *Introduction to Compact Transformation Groups*)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FirstClassification.lean`. -/


#check TopComb.continuousSMul_subMulAction
/-- info: 'TopComb.continuousSMul_subMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_subMulAction

#check TopComb.HereditarilyParacompact.of_isClosedEmbedding
/-- info: 'TopComb.HereditarilyParacompact.of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HereditarilyParacompact.of_isClosedEmbedding

#check TopComb.SpaceOver.part
/-- info: 'TopComb.SpaceOver.part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.part

#check TopComb.SpaceOver.mem_part
/-- info: 'TopComb.SpaceOver.mem_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.mem_part

#check TopComb.SpaceOver.coe_part
/-- info: 'TopComb.SpaceOver.coe_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.coe_part

#check TopComb.SpaceOver.isClosed_part
/-- info: 'TopComb.SpaceOver.isClosed_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.isClosed_part

#check TopComb.SpaceOver.isOpen_part
/-- info: 'TopComb.SpaceOver.isOpen_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.isOpen_part

#check TopComb.SpaceOver.range_orbitSpaceMap_part
/-- info: 'TopComb.SpaceOver.range_orbitSpaceMap_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.range_orbitSpaceMap_part

#check TopComb.SpaceOver.restrict
/-- info: 'TopComb.SpaceOver.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.restrict

#check TopComb.SpaceOver.restrict_proj
/-- info: 'TopComb.SpaceOver.restrict_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.restrict_proj

#check TopComb.SpaceOver.restrictAlong
/-- info: 'TopComb.SpaceOver.restrictAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.restrictAlong

#check TopComb.SpaceOver.apply_restrictAlong_proj
/-- info: 'TopComb.SpaceOver.apply_restrictAlong_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.apply_restrictAlong_proj

#check TopComb.SpaceOver.restrictAlong_proj_eq
/-- info: 'TopComb.SpaceOver.restrictAlong_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.restrictAlong_proj_eq

#check TopComb.SpaceOver.Equivalent.restrict
/-- info: 'TopComb.SpaceOver.Equivalent.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.restrict

#check TopComb.SpaceOver.Equivalent.restrictAlong
/-- info: 'TopComb.SpaceOver.Equivalent.restrictAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.restrictAlong

#check TopComb.SpaceOver.exists_equivariantHomeomorph_of_map
/-- info: 'TopComb.SpaceOver.exists_equivariantHomeomorph_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.exists_equivariantHomeomorph_of_map

#check TopComb.SpaceOver.equivalent_of_closed_cover
/-- info: 'TopComb.SpaceOver.equivalent_of_closed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivalent_of_closed_cover

#check TopComb.BoundaryCollar.isClosedEmbedding_onI
/-- info: 'TopComb.BoundaryCollar.isClosedEmbedding_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosedEmbedding_onI

#check TopComb.BoundaryCollar.bottom
/-- info: 'TopComb.BoundaryCollar.bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottom

#check TopComb.BoundaryCollar.bottom_apply
/-- info: 'TopComb.BoundaryCollar.bottom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.bottom_apply

#check TopComb.BoundaryCollar.isClosedEmbedding_bottom
/-- info: 'TopComb.BoundaryCollar.isClosedEmbedding_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosedEmbedding_bottom

#check TopComb.BoundaryCollar.collarMap
/-- info: 'TopComb.BoundaryCollar.collarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.collarMap

#check TopComb.BoundaryCollar.collarMap_apply
/-- info: 'TopComb.BoundaryCollar.collarMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.collarMap_apply

#check TopComb.BoundaryCollar.isClosedEmbedding_collarMap
/-- info: 'TopComb.BoundaryCollar.isClosedEmbedding_collarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosedEmbedding_collarMap

#check TopComb.BoundaryCollar.range_collarMap
/-- info: 'TopComb.BoundaryCollar.range_collarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.range_collarMap

#check TopComb.BoundaryCollar.collarMapOn
/-- info: 'TopComb.BoundaryCollar.collarMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.collarMapOn

#check TopComb.BoundaryCollar.collarMapOn_apply
/-- info: 'TopComb.BoundaryCollar.collarMapOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.collarMapOn_apply

#check TopComb.BoundaryCollar.isEmbedding_collarMapOn
/-- info: 'TopComb.BoundaryCollar.isEmbedding_collarMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isEmbedding_collarMapOn

#check TopComb.BoundaryCollar.isClosedEmbedding_collarMapOn
/-- info: 'TopComb.BoundaryCollar.isClosedEmbedding_collarMapOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosedEmbedding_collarMapOn

#check TopComb.SpaceOver.singularPart
/-- info: 'TopComb.SpaceOver.singularPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.singularPart

#check TopComb.SpaceOver.onI_singularPart_proj
/-- info: 'TopComb.SpaceOver.onI_singularPart_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.onI_singularPart_proj

#check TopComb.SpaceOver.singularPart_proj_eq
/-- info: 'TopComb.SpaceOver.singularPart_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.singularPart_proj_eq

#check TopComb.SpaceOver.collarPart
/-- info: 'TopComb.SpaceOver.collarPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collarPart

#check TopComb.SpaceOver.onI_collarPart_proj
/-- info: 'TopComb.SpaceOver.onI_collarPart_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.onI_collarPart_proj

#check TopComb.SpaceOver.collarPartOn
/-- info: 'TopComb.SpaceOver.collarPartOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.collarPartOn

#check TopComb.SpaceOver.onI_collarPartOn_proj
/-- info: 'TopComb.SpaceOver.onI_collarPartOn_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.onI_collarPartOn_proj

#check TopComb.MappingCylinder.map
/-- info: 'TopComb.MappingCylinder.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.map

#check TopComb.MappingCylinder.map_mkCyl
/-- info: 'TopComb.MappingCylinder.map_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.map_mkCyl

#check TopComb.MappingCylinder.map_mkBase
/-- info: 'TopComb.MappingCylinder.map_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.map_mkBase

#check TopComb.MappingCylinder.map_incl
/-- info: 'TopComb.MappingCylinder.map_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.map_incl

#check TopComb.MappingCylinder.mem_range_incl_of_height_eq_zero
/-- info: 'TopComb.MappingCylinder.mem_range_incl_of_height_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.mem_range_incl_of_height_eq_zero

#check TopComb.MappingCylinder.eq_mkBase_of_height_eq_one
/-- info: 'TopComb.MappingCylinder.eq_mkBase_of_height_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCylinder.eq_mkBase_of_height_eq_one

#check TopComb.CylinderAttach.isClosed_iff
/-- info: 'TopComb.CylinderAttach.isClosed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isClosed_iff

#check TopComb.CylinderAttach.preimage_cylMap_image_inlMap
/-- info: 'TopComb.CylinderAttach.preimage_cylMap_image_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.preimage_cylMap_image_inlMap

#check TopComb.CylinderAttach.isClosedEmbedding_inlMap
/-- info: 'TopComb.CylinderAttach.isClosedEmbedding_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isClosedEmbedding_inlMap

#check TopComb.CylinderAttach.injective_cylMap
/-- info: 'TopComb.CylinderAttach.injective_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.injective_cylMap

#check TopComb.CylinderAttach.preimage_inlMap_image_cylMap
/-- info: 'TopComb.CylinderAttach.preimage_inlMap_image_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.preimage_inlMap_image_cylMap

#check TopComb.CylinderAttach.isClosedEmbedding_cylMap
/-- info: 'TopComb.CylinderAttach.isClosedEmbedding_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isClosedEmbedding_cylMap

#check TopComb.CylinderAttach.map
/-- info: 'TopComb.CylinderAttach.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.map

#check TopComb.CylinderAttach.map_inlMap
/-- info: 'TopComb.CylinderAttach.map_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.map_inlMap

#check TopComb.CylinderAttach.map_cylMap
/-- info: 'TopComb.CylinderAttach.map_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.map_cylMap

#check TopComb.BoundaryCollar.topMap
/-- info: 'TopComb.BoundaryCollar.topMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.topMap

#check TopComb.BoundaryCollar.topMap_apply
/-- info: 'TopComb.BoundaryCollar.topMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.topMap_apply

#check TopComb.BoundaryCollar.isClosedEmbedding_topMap
/-- info: 'TopComb.BoundaryCollar.isClosedEmbedding_topMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosedEmbedding_topMap

#check TopComb.BoundaryCollar.onI_injective_snd
/-- info: 'TopComb.BoundaryCollar.onI_injective_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.onI_injective_snd

#check TopComb.BoundaryCollar.onI_injective_fst
/-- info: 'TopComb.BoundaryCollar.onI_injective_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.onI_injective_fst

#check TopComb.isClosed_topPart
/-- info: 'TopComb.isClosed_topPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_topPart

#check TopComb.isClosedEmbedding_topIncl
/-- info: 'TopComb.isClosedEmbedding_topIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_topIncl

#check TopComb.topBase
/-- info: 'TopComb.topBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase

#check TopComb.onI_topBase
/-- info: 'TopComb.onI_topBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onI_topBase

#check TopComb.topBase_eq
/-- info: 'TopComb.topBase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase_eq

#check TopComb.topBase_smul
/-- info: 'TopComb.topBase_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase_smul

#check TopComb.proj_apply_eq_topBase
/-- info: 'TopComb.proj_apply_eq_topBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_apply_eq_topBase

#check TopComb.glueProj_cylMap
/-- info: 'TopComb.glueProj_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_cylMap

#check TopComb.mem_range_inlMap_iff
/-- info: 'TopComb.mem_range_inlMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_inlMap_iff

#check TopComb.mem_range_cylMap_iff
/-- info: 'TopComb.mem_range_cylMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_cylMap_iff

#check TopComb.mem_range_cylMap_mkBase_iff
/-- info: 'TopComb.mem_range_cylMap_mkBase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_cylMap_mkBase_iff

#check TopComb.topPartMap
/-- info: 'TopComb.topPartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPartMap

#check TopComb.coe_topPartMap
/-- info: 'TopComb.coe_topPartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_topPartMap

#check TopComb.topBase_topPartMap
/-- info: 'TopComb.topBase_topPartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topBase_topPartMap

#check TopComb.glueMapCont
/-- info: 'TopComb.glueMapCont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMapCont

#check TopComb.glueMapCont_inlMap
/-- info: 'TopComb.glueMapCont_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMapCont_inlMap

#check TopComb.glueMapCont_cylMap
/-- info: 'TopComb.glueMapCont_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMapCont_cylMap

#check TopComb.mapCyl_smul
/-- info: 'TopComb.mapCyl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapCyl_smul

#check TopComb.glueMap
/-- info: 'TopComb.glueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMap

#check TopComb.glueMap_inlMap
/-- info: 'TopComb.glueMap_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMap_inlMap

#check TopComb.glueMap_cylMap
/-- info: 'TopComb.glueMap_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueMap_cylMap

#check TopComb.glueProj_glueMap
/-- info: 'TopComb.glueProj_glueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_glueMap

#check TopComb.continuousSMul_glueSpace
/-- info: 'TopComb.continuousSMul_glueSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_glueSpace

#check TopComb.glueSpaceOver_equivalent_of_maps
/-- info: 'TopComb.glueSpaceOver_equivalent_of_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_equivalent_of_maps

#check TopComb.glueSpaceOver_restrict_regular_equivalent
/-- info: 'TopComb.glueSpaceOver_restrict_regular_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_restrict_regular_equivalent

#check TopComb.glueSpaceOver_singularPart_equivalent
/-- info: 'TopComb.glueSpaceOver_singularPart_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_singularPart_equivalent

#check TopComb.AttachingOrbitRel
/-- info: 'TopComb.AttachingOrbitRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AttachingOrbitRel

#check TopComb.mem_range_cylMap_of_over
/-- info: 'TopComb.mem_range_cylMap_of_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_cylMap_of_over

#check TopComb.mem_range_inlMap_of_over
/-- info: 'TopComb.mem_range_inlMap_of_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_inlMap_of_over

#check TopComb.cylRestrict
/-- info: 'TopComb.cylRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylRestrict

#check TopComb.cylMap_cylRestrict
/-- info: 'TopComb.cylMap_cylRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylMap_cylRestrict

#check TopComb.inlRestrict
/-- info: 'TopComb.inlRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inlRestrict

#check TopComb.inlMap_inlRestrict
/-- info: 'TopComb.inlMap_inlRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inlMap_inlRestrict

#check TopComb.proj_inlRestrict
/-- info: 'TopComb.proj_inlRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_inlRestrict

#check TopComb.baseRestrict
/-- info: 'TopComb.baseRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseRestrict

#check TopComb.proj_cylRestrict
/-- info: 'TopComb.proj_cylRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_cylRestrict

#check TopComb.proj_baseRestrict
/-- info: 'TopComb.proj_baseRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_baseRestrict

#check TopComb.attachingOrbitRel_of_equivalent
/-- info: 'TopComb.attachingOrbitRel_of_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.attachingOrbitRel_of_equivalent

#check TopComb.equivalent_of_attachingOrbitRel
/-- info: 'TopComb.equivalent_of_attachingOrbitRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivalent_of_attachingOrbitRel

#check TopComb.glueSpaceOver_equivalent_iff
/-- info: 'TopComb.glueSpaceOver_equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_equivalent_iff

#check TopComb.topPartOn
/-- info: 'TopComb.topPartOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPartOn

#check TopComb.mem_topPartOn
/-- info: 'TopComb.mem_topPartOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_topPartOn

#check TopComb.BoundaryCollar.orbitStructure_collar
/-- info: 'TopComb.BoundaryCollar.orbitStructure_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.orbitStructure_collar

#check TopComb.BoundaryCollar.orbitStructure_collar_eq
/-- info: 'TopComb.BoundaryCollar.orbitStructure_collar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.orbitStructure_collar_eq

#check TopComb.collar_orbitStructure
/-- info: 'TopComb.collar_orbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collar_orbitStructure

#check TopComb.proj_regular_symm
/-- info: 'TopComb.proj_regular_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_regular_symm

#check TopComb.singularPart_proj_symm
/-- info: 'TopComb.singularPart_proj_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularPart_proj_symm

#check TopComb.collarHomotopy_mem_part_bottom
/-- info: 'TopComb.collarHomotopy_mem_part_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarHomotopy_mem_part_bottom

#check TopComb.collarAttaching
/-- info: 'TopComb.collarAttaching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarAttaching

#check TopComb.collarAttaching_over
/-- info: 'TopComb.collarAttaching_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarAttaching_over

#check TopComb.collarGlueMap
/-- info: 'TopComb.collarGlueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarGlueMap

#check TopComb.collarGlueMap_smul
/-- info: 'TopComb.collarGlueMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarGlueMap_smul

#check TopComb.proj_collarGlueMap
/-- info: 'TopComb.proj_collarGlueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.proj_collarGlueMap

#check TopComb.exists_glueSpaceOver_equivalent_of_collarHomotopy
/-- info: 'TopComb.exists_glueSpaceOver_equivalent_of_collarHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glueSpaceOver_equivalent_of_collarHomotopy

#check TopComb.exists_collarHomotopy_of_cylinder
/-- info: 'TopComb.exists_collarHomotopy_of_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collarHomotopy_of_cylinder

#check TopComb.exists_collarHomotopy_of_pieces
/-- info: 'TopComb.exists_collarHomotopy_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collarHomotopy_of_pieces

#check TopComb.exists_collarHomotopy_of_tube
/-- info: 'TopComb.exists_collarHomotopy_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collarHomotopy_of_tube

#check TopComb.exists_glueSpaceOver_equivalent_of_pieces
/-- info: 'TopComb.exists_glueSpaceOver_equivalent_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glueSpaceOver_equivalent_of_pieces

#check TopComb.exists_glueSpaceOver_equivalent
/-- info: 'TopComb.exists_glueSpaceOver_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glueSpaceOver_equivalent
