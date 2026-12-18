module

import TopComb.Cech.Cohomology

/-!
# Axiom audit for the Čech cohomology of `G`-pairs

`Cech/Cohomology.lean` (Bredon, *Introduction to Compact Transformation Groups*, Section III.6,
p. 136, and Section III.7, pp. 141–142): the diagrams of the cohomology and of the Smith special
cohomology of the nerves over the `G`-coverings, their colimits, cofinal systems, the comparison
with open coverings and the naturality in equivariant maps. Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.GCovering.subnerve
/--
info: 'TopComb.Cech.GCovering.subnerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve

#check @TopComb.Cech.GCovering.subnerve_rel
/--
info: 'TopComb.Cech.GCovering.subnerve_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_rel

#check @TopComb.Cech.GCovering.subnerve_full
/--
info: 'TopComb.Cech.GCovering.subnerve_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_full

#check @TopComb.Cech.GCovering.IsProjectionAlong.comp
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.comp

#check @TopComb.Cech.GCovering.subnerve_mono
/--
info: 'TopComb.Cech.GCovering.subnerve_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subnerve_mono

#check @TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_subnerve
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_subnerve

#check @TopComb.Cech.GCovering.IsProjectionAlong.image_mem_subnerve
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.image_mem_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.image_mem_subnerve

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap_comp
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap_comp

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_id
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_id

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp
/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp

#check @TopComb.Cech.GCovering.cohomologyMap_isProjection_id
/--
info: 'TopComb.Cech.GCovering.cohomologyMap_isProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.cohomologyMap_isProjection_id

#check @TopComb.Cech.GCovering.Refines.projection
/--
info: 'TopComb.Cech.GCovering.Refines.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.projection

#check @TopComb.Cech.GCovering.Refines.isProjection_projection
/--
info: 'TopComb.Cech.GCovering.Refines.isProjection_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.isProjection_projection

#check @TopComb.Cech.GCovering.Refines.projection_smul
/--
info: 'TopComb.Cech.GCovering.Refines.projection_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.projection_smul

#check @TopComb.Cech.cohomologyDiagram
/--
info: 'TopComb.Cech.cohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagram

#check @TopComb.Cech.cohomologyDiagram_obj
/--
info: 'TopComb.Cech.cohomologyDiagram_obj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagram_obj

#check @TopComb.Cech.cohomologyDiagram_map
/--
info: 'TopComb.Cech.cohomologyDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagram_map

#check @TopComb.Cech.cohomology
/--
info: 'TopComb.Cech.cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomology

#check @TopComb.Cech.toCohomology
/--
info: 'TopComb.Cech.toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_toCohomology
/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_toCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_toCohomology

#check @TopComb.Cech.cohomology_hom_ext
/--
info: 'TopComb.Cech.cohomology_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomology_hom_ext

#check @TopComb.Cech.final_of_isCofinal
/--
info: 'TopComb.Cech.final_of_isCofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.final_of_isCofinal

#check @TopComb.Cech.cohomologyIsoOfIsCofinal
/--
info: 'TopComb.Cech.cohomologyIsoOfIsCofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfIsCofinal

#check @TopComb.Cech.ι_cohomologyIsoOfIsCofinal_hom
/--
info: 'TopComb.Cech.ι_cohomologyIsoOfIsCofinal_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_cohomologyIsoOfIsCofinal_hom

#check @TopComb.Cech.isCofinal_isRegular
/--
info: 'TopComb.Cech.isCofinal_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCofinal_isRegular

#check @TopComb.Cech.isCofinal_isRegular_dimLE
/--
info: 'TopComb.Cech.isCofinal_isRegular_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCofinal_isRegular_dimLE

#check @TopComb.Cech.GCovering.toCovering_sets
/--
info: 'TopComb.Cech.GCovering.toCovering_sets' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.toCovering_sets

#check @TopComb.Cech.GCovering.toCovering_mono
/--
info: 'TopComb.Cech.GCovering.toCovering_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.toCovering_mono

#check @TopComb.Cech.GCovering.toCoveringVertex
/--
info: 'TopComb.Cech.GCovering.toCoveringVertex' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.toCoveringVertex

#check @TopComb.Cech.GCovering.ofToCoveringVertex
/--
info: 'TopComb.Cech.GCovering.ofToCoveringVertex' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.ofToCoveringVertex

#check @TopComb.Cech.GCovering.isProjection_toCoveringVertex
/--
info: 'TopComb.Cech.GCovering.isProjection_toCoveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_toCoveringVertex

#check @TopComb.Cech.GCovering.isProjection_ofToCoveringVertex
/--
info: 'TopComb.Cech.GCovering.isProjection_ofToCoveringVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_ofToCoveringVertex

#check @TopComb.Cech.toCoveringFunctor
/--
info: 'TopComb.Cech.toCoveringFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCoveringFunctor

#check @TopComb.Cech.cohomologyIsoToCovering
/--
info: 'TopComb.Cech.cohomologyIsoToCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoToCovering

#check @TopComb.Cech.cohomologyDiagramIsoToCovering
/--
info: 'TopComb.Cech.cohomologyDiagramIsoToCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagramIsoToCovering

#check @TopComb.Cech.final_toCoveringFunctor
/--
info: 'TopComb.Cech.final_toCoveringFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.final_toCoveringFunctor

#check @TopComb.Cech.cohomologyIsoCovering
/--
info: 'TopComb.Cech.cohomologyIsoCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoCovering

#check @TopComb.Cech.toCohomology_cohomologyIsoCovering_hom
/--
info: 'TopComb.Cech.toCohomology_cohomologyIsoCovering_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyIsoCovering_hom

#check @TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_toCohomology_eq
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_toCohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.cohomologyMap_comp_toCohomology_eq

#check @TopComb.Cech.GCovering.comapProjection
/--
info: 'TopComb.Cech.GCovering.comapProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapProjection

#check @TopComb.Cech.GCovering.isProjectionAlong_comapProjection
/--
info: 'TopComb.Cech.GCovering.isProjectionAlong_comapProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjectionAlong_comapProjection

#check @TopComb.Cech.GCovering.comapProjection_smul
/--
info: 'TopComb.Cech.GCovering.comapProjection_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comapProjection_smul

#check @TopComb.Cech.cohomologyMap
/--
info: 'TopComb.Cech.cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap

#check @TopComb.Cech.toCohomology_comp_cohomologyMap
/--
info: 'TopComb.Cech.toCohomology_comp_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_comp_cohomologyMap

#check @TopComb.Cech.cohomologyMap_id
/--
info: 'TopComb.Cech.cohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_id

#check @TopComb.Cech.cohomologyMap_comp
/--
info: 'TopComb.Cech.cohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp

#check @TopComb.Cech.GCovering.smulStrictMonoOnFaces_nerve
/--
info: 'TopComb.Cech.GCovering.smulStrictMonoOnFaces_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smulStrictMonoOnFaces_nerve

#check @TopComb.Cech.GCovering.isInvariant_subnerve
/--
info: 'TopComb.Cech.GCovering.isInvariant_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isInvariant_subnerve

#check @TopComb.Cech.GCovering.smithCohomology
/--
info: 'TopComb.Cech.GCovering.smithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smithCohomology

#check @TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_eq

#check @TopComb.Cech.GCovering.comp_equivariant
/--
info: 'TopComb.Cech.GCovering.comp_equivariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comp_equivariant

#check @TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp

#check @TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_id
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_id

#check @TopComb.Cech.smithCohomologyDiagram
/--
info: 'TopComb.Cech.smithCohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyDiagram

#check @TopComb.Cech.smithCohomology
/--
info: 'TopComb.Cech.smithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomology

#check @TopComb.Cech.toSmithCohomology
/--
info: 'TopComb.Cech.toSmithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSmithCohomology

#check @TopComb.Cech.GCovering.IsProjection.smithCohomologyMap_comp_toSmithCohomology
/--
info: 'TopComb.Cech.GCovering.IsProjection.smithCohomologyMap_comp_toSmithCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.smithCohomologyMap_comp_toSmithCohomology

#check @TopComb.Cech.smithCohomologyIsoOfIsCofinal
/--
info: 'TopComb.Cech.smithCohomologyIsoOfIsCofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyIsoOfIsCofinal

#check @TopComb.Cech.ι_smithCohomologyIsoOfIsCofinal_hom
/--
info: 'TopComb.Cech.ι_smithCohomologyIsoOfIsCofinal_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_smithCohomologyIsoOfIsCofinal_hom

#check @TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.smithCohomologyMap_comp_toSmithCohomology_eq

#check @TopComb.Cech.smithCohomologyMap
/--
info: 'TopComb.Cech.smithCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyMap

#check @TopComb.Cech.toSmithCohomology_comp_smithCohomologyMap
/--
info: 'TopComb.Cech.toSmithCohomology_comp_smithCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toSmithCohomology_comp_smithCohomologyMap

#check @TopComb.Cech.smithCohomologyMap_id
/--
info: 'TopComb.Cech.smithCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyMap_id

#check @TopComb.Cech.smithCohomologyMap_comp
/--
info: 'TopComb.Cech.smithCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithCohomologyMap_comp
