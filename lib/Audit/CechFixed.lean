module

import TopComb.Cech.FixedCohomology

/-!
# Axiom audit for traces of `G`-coverings and the Čech cohomology of the fixed point set

`Cech/Trace.lean` and `Cech/FixedCohomology.lean` (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.6.6, p. 140): traces of `G`-coverings on a subspace and their
finality for closed subspaces, the diagram of the cohomology of the fixed complexes of the nerves,
the comparison `θ = s^*` and the isomorphism of Theorem III.6.6. Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.GCovering.trace

/--
info: 'TopComb.Cech.GCovering.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.trace

#check @TopComb.Cech.GCovering.mem_trace_sets

/--
info: 'TopComb.Cech.GCovering.mem_trace_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_trace_sets

#check @TopComb.Cech.GCovering.trace_mono

/--
info: 'TopComb.Cech.GCovering.trace_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.trace_mono

#check @TopComb.Cech.GCovering.exists_vertex_of_trace

/--
info: 'TopComb.Cech.GCovering.exists_vertex_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_vertex_of_trace

#check @TopComb.Cech.GCovering.traceProjection

/--
info: 'TopComb.Cech.GCovering.traceProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.traceProjection

#check @TopComb.Cech.GCovering.preimage_traceProjection

/--
info: 'TopComb.Cech.GCovering.preimage_traceProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.preimage_traceProjection

#check @TopComb.Cech.GCovering.isProjectionAlong_traceProjection

/--
info: 'TopComb.Cech.GCovering.isProjectionAlong_traceProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjectionAlong_traceProjection

#check @TopComb.Cech.GCovering.exists_trace_refines

/--
info: 'TopComb.Cech.GCovering.exists_trace_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_trace_refines

#check @TopComb.Cech.traceFunctor

/--
info: 'TopComb.Cech.traceFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceFunctor

#check @TopComb.Cech.traceFunctor_obj

/--
info: 'TopComb.Cech.traceFunctor_obj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceFunctor_obj

#check @TopComb.Cech.final_traceFunctor

/--
info: 'TopComb.Cech.final_traceFunctor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.final_traceFunctor

#check @TopComb.Cech.traceCohomologyIso

/--
info: 'TopComb.Cech.traceCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.traceCohomologyIso

#check @TopComb.Cech.ι_traceCohomologyIso_hom

/--
info: 'TopComb.Cech.ι_traceCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_traceCohomologyIso_hom

#check @TopComb.Cech.ι_traceCohomologyIso_hom_assoc

/--
info: 'TopComb.Cech.ι_traceCohomologyIso_hom_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_traceCohomologyIso_hom_assoc

#check @TopComb.Cech.cohomologyMap_relChainComplexMap_comp

/--
info: 'TopComb.Cech.cohomologyMap_relChainComplexMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_relChainComplexMap_comp

#check @TopComb.Cech.GCovering.mem_fixedPoints_of_equivariant

/--
info: 'TopComb.Cech.GCovering.mem_fixedPoints_of_equivariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_fixedPoints_of_equivariant

#check @TopComb.Cech.GCovering.mem_fixedComplex_of_forall

/--
info: 'TopComb.Cech.GCovering.mem_fixedComplex_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_fixedComplex_of_forall

#check @TopComb.Cech.GCovering.mem_preFixedComplex_of_forall

/--
info: 'TopComb.Cech.GCovering.mem_preFixedComplex_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_preFixedComplex_of_forall

#check @TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_eq

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp

#check @TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_id

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_id

#check @TopComb.Cech.fixedCohomologyDiagram

/--
info: 'TopComb.Cech.fixedCohomologyDiagram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedCohomologyDiagram

#check @TopComb.Cech.fixedCohomologyDiagram_map

/--
info: 'TopComb.Cech.fixedCohomologyDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedCohomologyDiagram_map

#check @TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.mem_fixedPoints

#check @TopComb.Cech.GCovering.IsProjectionAlong.toFixed

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.toFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.toFixed

#check @TopComb.Cech.GCovering.IsProjectionAlong.map_image_toFixed

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.map_image_toFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.map_image_toFixed

#check @TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_toFixed

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_toFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.map_union_image_toFixed

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedMap

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_apply

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_apply

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_mapsTo

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedMap_mapsTo

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_eq

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_eq

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_cohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_cohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp_fixedPointsCohomologyMap

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp_fixedPointsCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedCohomologyMap_comp_fixedPointsCohomologyMap

#check @TopComb.Cech.GCovering.IsProjection.preimage_nonempty

/--
info: 'TopComb.Cech.GCovering.IsProjection.preimage_nonempty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.preimage_nonempty

#check @TopComb.Cech.GCovering.IsProjection.fixedToTrace

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedToTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedToTrace

#check @TopComb.Cech.GCovering.IsProjection.fixedToTrace_val

/--
info: 'TopComb.Cech.GCovering.IsProjection.fixedToTrace_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fixedToTrace_val

#check @TopComb.Cech.GCovering.IsStarProjection.exists_mem_of_map_mem_nerveFull

/--
info: 'TopComb.Cech.GCovering.IsStarProjection.exists_mem_of_map_mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.exists_mem_of_map_mem_nerveFull

#check @TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_fixedComplex

/--
info: 'TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_fixedComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_fixedComplex

#check @TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_preFixedComplex

/--
info: 'TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_preFixedComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.map_mem_nerveFull_of_mem_preFixedComplex

#check @TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap

/--
info: 'TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap

#check @TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_apply

/--
info: 'TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_apply

#check @TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_mapsTo

/--
info: 'TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.fixedToTraceMap_mapsTo

#check @TopComb.Cech.fixedPointsComparison

/--
info: 'TopComb.Cech.fixedPointsComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsComparison

#check @TopComb.Cech.fixedPointsComparison_app

/--
info: 'TopComb.Cech.fixedPointsComparison_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsComparison_app

#check @TopComb.Cech.exists_approx_fixedPointsComparison

/--
info: 'TopComb.Cech.exists_approx_fixedPointsComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_approx_fixedPointsComparison

#check @TopComb.Cech.isIso_colimMap_fixedPointsComparison

/--
info: 'TopComb.Cech.isIso_colimMap_fixedPointsComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_colimMap_fixedPointsComparison

#check @TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_toCohomology_eq

/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_toCohomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_toCohomology_eq

#check @TopComb.Cech.fixedPointsCohomologyIso

/--
info: 'TopComb.Cech.fixedPointsCohomologyIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPointsCohomologyIso

#check @TopComb.Cech.ι_fixedPointsCohomologyIso_hom

/--
info: 'TopComb.Cech.ι_fixedPointsCohomologyIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_fixedPointsCohomologyIso_hom

#check @TopComb.Cech.ι_fixedPointsCohomologyIso_hom_assoc

/--
info: 'TopComb.Cech.ι_fixedPointsCohomologyIso_hom_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ι_fixedPointsCohomologyIso_hom_assoc
