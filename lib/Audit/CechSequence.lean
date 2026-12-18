module

import TopComb.Cech.FullRel

/-!
# Axiom audit for the exact sequences of Čech triples and pairs

`Cech/ExactColimit.lean`, `Smith/TripleContiguity.lean`, `Cech/Sequence.lean` and
`Cech/FullRel.lean`: filtered colimits of exact sequences of modules, contiguity for the chains of
triples of pre-complexes, the exact sequences of Čech triples and pairs in colimit form with their
naturality, and the agreement of the limits built on `K(𝒰|A)` and `K̄(𝒰|A)` (Bredon,
*Introduction to Compact Transformation Groups*, p. 139). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.cohomologyMap_comm

/--
info: 'TopComb.Smith.cohomologyMap_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_comm

#check @TopComb.Smith.tripleChainMap_f

/--
info: 'TopComb.Smith.tripleChainMap_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_f

#check @TopComb.Smith.tripleChainMap_comp

/--
info: 'TopComb.Smith.tripleChainMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_comp

#check @TopComb.Smith.tripleChainMap_id

/--
info: 'TopComb.Smith.tripleChainMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_id

#check @TopComb.Smith.tripleChainMap_comp_eq

/--
info: 'TopComb.Smith.tripleChainMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainMap_comp_eq

#check @TopComb.Smith.relChainComplexMap_comp_eq

/--
info: 'TopComb.Smith.relChainComplexMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.relChainComplexMap_comp_eq

#check @TopComb.Smith.RelChain.prism_comp_proj_incl

/--
info: 'TopComb.Smith.RelChain.prism_comp_proj_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.RelChain.prism_comp_proj_incl

#check @TopComb.Smith.prism_mem_tripleChains

/--
info: 'TopComb.Smith.prism_mem_tripleChains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.prism_mem_tripleChains

#check @TopComb.Smith.tripleChainHomotopy

/--
info: 'TopComb.Smith.tripleChainHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleChainHomotopy

#check @TopComb.Smith.tripleCohomologyMap_eq_of_areContiguous

/--
info: 'TopComb.Smith.tripleCohomologyMap_eq_of_areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleCohomologyMap_eq_of_areContiguous

#check @TopComb.Smith.mem_tripleChains_of_forall_mem

/--
info: 'TopComb.Smith.mem_tripleChains_of_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.mem_tripleChains_of_forall_mem

#check @TopComb.Smith.isIso_tripleInclusion_f

/--
info: 'TopComb.Smith.isIso_tripleInclusion_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.isIso_tripleInclusion_f

#check @TopComb.Smith.tripleTopIso

/--
info: 'TopComb.Smith.tripleTopIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleTopIso

#check @TopComb.Smith.tripleTopIso_hom

/--
info: 'TopComb.Smith.tripleTopIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tripleTopIso_hom

#check @TopComb.Cech.exact_colimMap

/--
info: 'TopComb.Cech.exact_colimMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_colimMap

#check @TopComb.Cech.GCovering.tripleCohomology

/--
info: 'TopComb.Cech.GCovering.tripleCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.tripleCohomology

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_eq

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_id

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_id

#check @TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_eq

/--
info: 'TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp

/--
info: 'TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp

#check @TopComb.Cech.GCovering.tripleCohomologyMap_isProjection_id

/--
info: 'TopComb.Cech.GCovering.tripleCohomologyMap_isProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.tripleCohomologyMap_isProjection_id

#check @TopComb.Cech.cohomologyInDiagram

/--
info: 'TopComb.Cech.cohomologyInDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInDiagram

#check @TopComb.Cech.cohomologyInDiagram_map

/--
info: 'TopComb.Cech.cohomologyInDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInDiagram_map

#check @TopComb.Cech.cohomologyIn

/--
info: 'TopComb.Cech.cohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIn

#check @TopComb.Cech.toCohomologyIn

/--
info: 'TopComb.Cech.toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn

#check @TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_toCohomologyIn

/--
info: 'TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_toCohomologyIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.tripleCohomologyMap_comp_toCohomologyIn

#check @TopComb.Cech.cohomologyDiagramMapOfSubset

/--
info: 'TopComb.Cech.cohomologyDiagramMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagramMapOfSubset

#check @TopComb.Cech.cohomologyDiagramToIn

/--
info: 'TopComb.Cech.cohomologyDiagramToIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagramToIn

#check @TopComb.Cech.cohomologyInDiagramConnecting

/--
info: 'TopComb.Cech.cohomologyInDiagramConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInDiagramConnecting

#check @TopComb.Cech.cohomologyMapOfSubset

/--
info: 'TopComb.Cech.cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMapOfSubset

#check @TopComb.Cech.cohomologyToIn

/--
info: 'TopComb.Cech.cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyToIn

#check @TopComb.Cech.cohomologyInConnecting

/--
info: 'TopComb.Cech.cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInConnecting

#check @TopComb.Cech.toCohomology_cohomologyMapOfSubset

/--
info: 'TopComb.Cech.toCohomology_cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyMapOfSubset

#check @TopComb.Cech.toCohomology_cohomologyToIn

/--
info: 'TopComb.Cech.toCohomology_cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyToIn

#check @TopComb.Cech.toCohomologyIn_cohomologyInConnecting

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInConnecting

#check @TopComb.Cech.exact_cohomologyMapOfSubset_cohomologyToIn

/--
info: 'TopComb.Cech.exact_cohomologyMapOfSubset_cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_cohomologyMapOfSubset_cohomologyToIn

#check @TopComb.Cech.exact_cohomologyToIn_connecting

/--
info: 'TopComb.Cech.exact_cohomologyToIn_connecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_cohomologyToIn_connecting

#check @TopComb.Cech.exact_connecting_cohomologyMapOfSubset

/--
info: 'TopComb.Cech.exact_connecting_cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_connecting_cohomologyMapOfSubset

#check @TopComb.Cech.exact_pair₁

/--
info: 'TopComb.Cech.exact_pair₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pair₁

#check @TopComb.Cech.exact_pair₂

/--
info: 'TopComb.Cech.exact_pair₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pair₂

#check @TopComb.Cech.exact_pair₃

/--
info: 'TopComb.Cech.exact_pair₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exact_pair₃

#check @TopComb.Cech.GCovering.mem_subnerve_univ

/--
info: 'TopComb.Cech.GCovering.mem_subnerve_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_subnerve_univ

#check @TopComb.Cech.isIso_cohomologyToIn_univ

/--
info: 'TopComb.Cech.isIso_cohomologyToIn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_cohomologyToIn_univ

#check @TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.tripleCohomologyMap_comp_toCohomologyIn_eq

#check @TopComb.Cech.cohomologyInMap

/--
info: 'TopComb.Cech.cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap

#check @TopComb.Cech.toCohomologyIn_comp_cohomologyInMap

/--
info: 'TopComb.Cech.toCohomologyIn_comp_cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_comp_cohomologyInMap

#check @TopComb.Cech.cohomologyInMap_id

/--
info: 'TopComb.Cech.cohomologyInMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_id

#check @TopComb.Cech.cohomologyInMap_comp

/--
info: 'TopComb.Cech.cohomologyInMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_comp

#check @TopComb.Cech.cohomologyMap_comp_cohomologyMapOfSubset

/--
info: 'TopComb.Cech.cohomologyMap_comp_cohomologyMapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_cohomologyMapOfSubset

#check @TopComb.Cech.cohomologyMap_comp_cohomologyToIn

/--
info: 'TopComb.Cech.cohomologyMap_comp_cohomologyToIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_comp_cohomologyToIn

#check @TopComb.Cech.cohomologyInMap_comp_cohomologyInConnecting

/--
info: 'TopComb.Cech.cohomologyInMap_comp_cohomologyInConnecting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInMap_comp_cohomologyInConnecting

#check @TopComb.Cech.continuousConstSMul_punit

/--
info: 'TopComb.Cech.continuousConstSMul_punit' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousConstSMul_punit

#check @TopComb.Cech.cohomologyDiagramFullToRel

/--
info: 'TopComb.Cech.cohomologyDiagramFullToRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyDiagramFullToRel

#check @TopComb.Cech.cohomologyInDiagramFullToRel

/--
info: 'TopComb.Cech.cohomologyInDiagramFullToRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInDiagramFullToRel

#check @TopComb.Cech.isIso_colimMap_cohomologyDiagramFullToRel

/--
info: 'TopComb.Cech.isIso_colimMap_cohomologyDiagramFullToRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap_cohomologyDiagramFullToRel

#check @TopComb.Cech.cohomologyFullIsoRel

/--
info: 'TopComb.Cech.cohomologyFullIsoRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFullIsoRel

#check @TopComb.Cech.toCohomology_cohomologyFullIsoRel_hom

/--
info: 'TopComb.Cech.toCohomology_cohomologyFullIsoRel_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomology_cohomologyFullIsoRel_hom

#check @TopComb.Cech.isIso_colimMap_cohomologyInDiagramFullToRel

/--
info: 'TopComb.Cech.isIso_colimMap_cohomologyInDiagramFullToRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap_cohomologyInDiagramFullToRel

#check @TopComb.Cech.cohomologyInFullIsoRel

/--
info: 'TopComb.Cech.cohomologyInFullIsoRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyInFullIsoRel

#check @TopComb.Cech.toCohomologyIn_cohomologyInFullIsoRel_hom

/--
info: 'TopComb.Cech.toCohomologyIn_cohomologyInFullIsoRel_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.toCohomologyIn_cohomologyInFullIsoRel_hom
