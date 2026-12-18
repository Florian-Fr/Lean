module

import TopComb.Cech.OrbitCohomology

/-!
# Axiom audit for the Čech cohomology of orbit spaces

`Cech/OrbitCohomology.lean` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition III.6.2, p. 135, and Theorem III.6.7, p. 140): the faces of the orbit complexes, the
coverings `𝒰*` of the orbit space, orbit projections, the diagrams of the cohomology of the orbit
complexes, the comparison `lim→ Hⁿ(K(𝒰)/G, K(𝒰|S)/G) ≅ Ȟⁿ(X*, π(S))`, Theorem III.6.7 and its
naturality in equivariant maps. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.cohomologyMap_relChainComplexMap_comp
/--
info: 'TopComb.Cech.cohomologyMap_relChainComplexMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_relChainComplexMap_comp

#check @TopComb.Cech.cohomologyMap_relChainComplexMap_id
/--
info: 'TopComb.Cech.cohomologyMap_relChainComplexMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_relChainComplexMap_id

#check @TopComb.Cech.GCovering.exists_vertex_of_mem_orbitSet
/--
info: 'TopComb.Cech.GCovering.exists_vertex_of_mem_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_vertex_of_mem_orbitSet

#check @TopComb.Cech.GCovering.mem_preQuotient_nerveRel_iff
/--
info: 'TopComb.Cech.GCovering.mem_preQuotient_nerveRel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_preQuotient_nerveRel_iff

#check @TopComb.Cech.GCovering.mem_quotient_nerve_iff
/--
info: 'TopComb.Cech.GCovering.mem_quotient_nerve_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_quotient_nerve_iff

#check @TopComb.Cech.GCovering.orbitCovering
/--
info: 'TopComb.Cech.GCovering.orbitCovering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitCovering

#check @TopComb.Cech.GCovering.orbitVertex
/--
info: 'TopComb.Cech.GCovering.orbitVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitVertex

#check @TopComb.Cech.GCovering.orbitSection
/--
info: 'TopComb.Cech.GCovering.orbitSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSection

#check @TopComb.Cech.GCovering.orbitVertex_val
/--
info: 'TopComb.Cech.GCovering.orbitVertex_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitVertex_val

#check @TopComb.Cech.GCovering.orbitSet_orbitSection
/--
info: 'TopComb.Cech.GCovering.orbitSet_orbitSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet_orbitSection

#check @TopComb.Cech.GCovering.orbitVertex_orbitSection
/--
info: 'TopComb.Cech.GCovering.orbitVertex_orbitSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitVertex_orbitSection

#check @TopComb.Cech.GCovering.orbitCovering_mono
/--
info: 'TopComb.Cech.GCovering.orbitCovering_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitCovering_mono

#check @TopComb.Cech.GCovering.orbitCovering_orbitComap_refines
/--
info: 'TopComb.Cech.GCovering.orbitCovering_orbitComap_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitCovering_orbitComap_refines

#check @TopComb.Cech.GCovering.IsOrbitProjection
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection

#check @TopComb.Cech.GCovering.isOrbitProjection_orbitVertex
/--
info: 'TopComb.Cech.GCovering.isOrbitProjection_orbitVertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isOrbitProjection_orbitVertex

#check @TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.union_image_mem_nerve

#check @TopComb.Cech.GCovering.IsOrbitProjection.image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsOrbitProjection.simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.simplicialMap

#check @TopComb.Cech.GCovering.IsOrbitProjection.coe_simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.coe_simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.coe_simplicialMap

#check @TopComb.Cech.GCovering.IsOrbitProjection.areContiguous
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.areContiguous

#check @TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap

#check @TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjection.comp_isOrbitProjection
/--
info: 'TopComb.Cech.GCovering.IsProjection.comp_isOrbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.comp_isOrbitProjection

#check @TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_isOrbitProjection
/--
info: 'TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_isOrbitProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.cohomologyMap_comp_isOrbitProjection

#check @TopComb.Cech.GCovering.IsOrbitProjection.comp_quotientOrbitMap
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.comp_quotientOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.comp_quotientOrbitMap

#check @TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp
/--
info: 'TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp

#check @TopComb.Cech.GCovering.quotientCohomologyMap_isProjection_id
/--
info: 'TopComb.Cech.GCovering.quotientCohomologyMap_isProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.quotientCohomologyMap_isProjection_id

#check @TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_comp_quotientCohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_comp_quotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsOrbitProjection.cohomologyMap_comp_quotientCohomologyMap

#check @TopComb.Cech.GCovering.ProjectionCompatible
/--
info: 'TopComb.Cech.GCovering.ProjectionCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.ProjectionCompatible

#check @TopComb.Cech.GCovering.ProjectionCompatible.image_mem
/--
info: 'TopComb.Cech.GCovering.ProjectionCompatible.image_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.ProjectionCompatible.image_mem

#check @TopComb.Cech.GCovering.projectionCompatible_subnerve
/--
info: 'TopComb.Cech.GCovering.projectionCompatible_subnerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.projectionCompatible_subnerve

#check @TopComb.Cech.GCovering.projectionCompatible_fixedSup
/--
info: 'TopComb.Cech.GCovering.projectionCompatible_fixedSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.projectionCompatible_fixedSup

#check @TopComb.Cech.GCovering.nerveRel_union_fixedPoints_le
/--
info: 'TopComb.Cech.GCovering.nerveRel_union_fixedPoints_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_union_fixedPoints_le

#check @TopComb.Cech.GCovering.union_image_mem_preQuotient_nerveRel
/--
info: 'TopComb.Cech.GCovering.union_image_mem_preQuotient_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_mem_preQuotient_nerveRel

#check @TopComb.Cech.GCovering.union_image_mem_quotient_nerve
/--
info: 'TopComb.Cech.GCovering.union_image_mem_quotient_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_mem_quotient_nerve

#check @TopComb.Cech.GCovering.orbitSection_image_mem_preQuotient
/--
info: 'TopComb.Cech.GCovering.orbitSection_image_mem_preQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSection_image_mem_preQuotient

#check @TopComb.Cech.GCovering.orbitSection_image_mem_quotient
/--
info: 'TopComb.Cech.GCovering.orbitSection_image_mem_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSection_image_mem_quotient

#check @TopComb.Cech.GCovering.orbitSectionMap
/--
info: 'TopComb.Cech.GCovering.orbitSectionMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSectionMap

#check @TopComb.Cech.GCovering.coe_orbitSectionMap
/--
info: 'TopComb.Cech.GCovering.coe_orbitSectionMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.coe_orbitSectionMap

#check @TopComb.Cech.GCovering.orbitNerveCohomologyIso
/--
info: 'TopComb.Cech.GCovering.orbitNerveCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitNerveCohomologyIso

#check @TopComb.Cech.GCovering.orbitNerveCohomologyIso_hom
/--
info: 'TopComb.Cech.GCovering.orbitNerveCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitNerveCohomologyIso_hom

#check @TopComb.Cech.quotientDiagram
/--
info: 'TopComb.Cech.quotientDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientDiagram

#check @TopComb.Cech.quotientDiagram_obj
/--
info: 'TopComb.Cech.quotientDiagram_obj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientDiagram_obj

#check @TopComb.Cech.quotientDiagram_map
/--
info: 'TopComb.Cech.quotientDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientDiagram_map

#check @TopComb.Cech.quotientDiagramIsoOfIsCofinal
/--
info: 'TopComb.Cech.quotientDiagramIsoOfIsCofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientDiagramIsoOfIsCofinal

#check @TopComb.Cech.ι_quotientDiagramIsoOfIsCofinal_hom
/--
info: 'TopComb.Cech.ι_quotientDiagramIsoOfIsCofinal_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_quotientDiagramIsoOfIsCofinal_hom

#check @TopComb.Cech.orbitCohomologyDiagram
/--
info: 'TopComb.Cech.orbitCohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCohomologyDiagram

#check @TopComb.Cech.orbitFixedCohomologyDiagram
/--
info: 'TopComb.Cech.orbitFixedCohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyDiagram

#check @TopComb.Cech.orbitCoveringFunctor
/--
info: 'TopComb.Cech.orbitCoveringFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCoveringFunctor

#check @TopComb.Cech.final_orbitCoveringFunctor
/--
info: 'TopComb.Cech.final_orbitCoveringFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.final_orbitCoveringFunctor

#check @TopComb.Cech.orbitCohomologyNatIso
/--
info: 'TopComb.Cech.orbitCohomologyNatIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCohomologyNatIso

#check @TopComb.Cech.orbitCohomologyIso
/--
info: 'TopComb.Cech.orbitCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCohomologyIso

#check @TopComb.Cech.ι_orbitCohomologyIso_hom
/--
info: 'TopComb.Cech.ι_orbitCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitCohomologyIso_hom

#check @TopComb.Cech.toCohomology_orbitCohomologyIso_inv
/--
info: 'TopComb.Cech.toCohomology_orbitCohomologyIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_orbitCohomologyIso_inv

#check @TopComb.Cech.orbitFixedInclusion
/--
info: 'TopComb.Cech.orbitFixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedInclusion

#check @TopComb.Cech.isIso_colimMap_orbitFixedInclusion
/--
info: 'TopComb.Cech.isIso_colimMap_orbitFixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap_orbitFixedInclusion

#check @TopComb.Cech.orbitFixedCohomologyIso
/--
info: 'TopComb.Cech.orbitFixedCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyIso

#check @TopComb.Cech.ι_orbitFixedCohomologyIso_hom
/--
info: 'TopComb.Cech.ι_orbitFixedCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitFixedCohomologyIso_hom

#check @TopComb.Cech.orbitFixedCohomologyIsoOfIsCofinal
/--
info: 'TopComb.Cech.orbitFixedCohomologyIsoOfIsCofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyIsoOfIsCofinal

#check @TopComb.Cech.ι_orbitFixedCohomologyIsoOfIsCofinal_hom
/--
info: 'TopComb.Cech.ι_orbitFixedCohomologyIsoOfIsCofinal_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitFixedCohomologyIsoOfIsCofinal_hom

#check @TopComb.Cech.orbitFixedCohomologyIsoRegular
/--
info: 'TopComb.Cech.orbitFixedCohomologyIsoRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyIsoRegular

#check @TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_eq
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_comp_isProjection
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_comp_isProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.quotientCohomologyMap_comp_isProjection

#check @TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp_isProjectionAlong
/--
info: 'TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp_isProjectionAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.quotientCohomologyMap_comp_isProjectionAlong

#check @TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_fixedSup
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_fixedSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_fixedSup

#check @TopComb.Cech.GCovering.IsProjectionAlong.image_mem_fixedSup
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.image_mem_fixedSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.image_mem_fixedSup

#check @TopComb.Cech.GCovering.orbitMap
/--
info: 'TopComb.Cech.GCovering.orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitMap

#check @TopComb.Cech.GCovering.orbitMap_mk
/--
info: 'TopComb.Cech.GCovering.orbitMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitMap_mk

#check @TopComb.Cech.GCovering.continuous_orbitMap
/--
info: 'TopComb.Cech.GCovering.continuous_orbitMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.continuous_orbitMap

#check @TopComb.Cech.GCovering.image_union_fixedPoints_subset
/--
info: 'TopComb.Cech.GCovering.image_union_fixedPoints_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_union_fixedPoints_subset

#check @TopComb.Cech.GCovering.image_orbitSet_subset
/--
info: 'TopComb.Cech.GCovering.image_orbitSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_orbitSet_subset

#check @TopComb.Cech.GCovering.union_image_mem_preQuotient_of_image_subset
/--
info: 'TopComb.Cech.GCovering.union_image_mem_preQuotient_of_image_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_mem_preQuotient_of_image_subset

#check @TopComb.Cech.GCovering.union_image_mem_quotient_of_image_subset
/--
info: 'TopComb.Cech.GCovering.union_image_mem_quotient_of_image_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.union_image_mem_quotient_of_image_subset

#check @TopComb.Cech.quotientCohomologyMap_comp_ι_eq
/--
info: 'TopComb.Cech.quotientCohomologyMap_comp_ι_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientCohomologyMap_comp_ι_eq

#check @TopComb.Cech.orbitFixedCohomologyMap
/--
info: 'TopComb.Cech.orbitFixedCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyMap

#check @TopComb.Cech.ι_orbitFixedCohomologyMap
/--
info: 'TopComb.Cech.ι_orbitFixedCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_orbitFixedCohomologyMap

#check @TopComb.Cech.union_fixedPoints_subset_preimage
/--
info: 'TopComb.Cech.union_fixedPoints_subset_preimage' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.union_fixedPoints_subset_preimage

#check @TopComb.Cech.quotientCohomologyMap_comp_orbitNerveCohomologyIso_inv
/--
info: 'TopComb.Cech.quotientCohomologyMap_comp_orbitNerveCohomologyIso_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientCohomologyMap_comp_orbitNerveCohomologyIso_inv

#check @TopComb.Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom
/--
info: 'TopComb.Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitFixedCohomologyMap_comp_orbitFixedCohomologyIso_hom
