module

import TopComb.Cech.Refinement
import TopComb.Cech.OrbitCovering
import TopComb.Cech.StarRefinement
import TopComb.Cech.FixedPoints
import TopComb.Cech.Finitistic
import TopComb.Cech.Pullback

/-!
# Axiom audit for refinements, orbit coverings, fixed points and pullbacks of `G`-coverings

`Cech/Refinement.lean`, `Cech/OrbitCovering.lean`, `Cech/StarRefinement.lean`,
`Cech/FixedPoints.lean`, `Cech/Finitistic.lean`, `Cech/Pullback.lean` (Bredon, *Introduction to
Compact Transformation Groups*, Section III.6), including star refinements and finitistic
spaces. Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Cech.GCovering.inf
/--
info: 'TopComb.Cech.GCovering.inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.inf

#check @TopComb.Cech.GCovering.mem_inf
/--
info: 'TopComb.Cech.GCovering.mem_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_inf

#check @TopComb.Cech.GCovering.inf_refines_left
/--
info: 'TopComb.Cech.GCovering.inf_refines_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.inf_refines_left

#check @TopComb.Cech.GCovering.inf_refines_right
/--
info: 'TopComb.Cech.GCovering.inf_refines_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.inf_refines_right

#check @TopComb.Cech.GCovering.Refines.inf
/--
info: 'TopComb.Cech.GCovering.Refines.inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.inf

#check @TopComb.Cech.GCovering.top
/--
info: 'TopComb.Cech.GCovering.top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.top

#check @TopComb.Cech.GCovering.refines_top
/--
info: 'TopComb.Cech.GCovering.refines_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.refines_top

#check @TopComb.Cech.GCovering.isDirectedOrder
/--
info: 'TopComb.Cech.GCovering.isDirectedOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isDirectedOrder

#check @TopComb.Cech.GCovering.isFiltered
/--
info: 'TopComb.Cech.GCovering.isFiltered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isFiltered

#check @TopComb.Cech.GCovering.IsProjection
/--
info: 'TopComb.Cech.GCovering.IsProjection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection

#check @TopComb.Cech.GCovering.Refines.exists_isProjection
/--
info: 'TopComb.Cech.GCovering.Refines.exists_isProjection' depends on axioms: [Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.exists_isProjection

#check @TopComb.Cech.GCovering.isProjection_id
/--
info: 'TopComb.Cech.GCovering.isProjection_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjection_id

#check @TopComb.Cech.GCovering.IsProjection.comp
/--
info: 'TopComb.Cech.GCovering.IsProjection.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.comp

#check @TopComb.Cech.GCovering.Vertex.smul_eq_of_subset
/--
info: 'TopComb.Cech.GCovering.Vertex.smul_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Vertex.smul_eq_of_subset

#check @TopComb.Cech.exists_equivariant_of_rel
/--
info: 'TopComb.Cech.exists_equivariant_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_equivariant_of_rel

#check @TopComb.Cech.GCovering.exists_equivariant_choice
/--
info: 'TopComb.Cech.GCovering.exists_equivariant_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_equivariant_choice

#check @TopComb.Cech.GCovering.Refines.exists_equivariant
/--
info: 'TopComb.Cech.GCovering.Refines.exists_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.exists_equivariant

#check @TopComb.Cech.GCovering.iInter_subset_iInter
/--
info: 'TopComb.Cech.GCovering.iInter_subset_iInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.iInter_subset_iInter

#check @TopComb.Cech.GCovering.mem_nerve_of_forall_subset
/--
info: 'TopComb.Cech.GCovering.mem_nerve_of_forall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerve_of_forall_subset

#check @TopComb.Cech.GCovering.mem_nerveRel_of_forall_subset
/--
info: 'TopComb.Cech.GCovering.mem_nerveRel_of_forall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveRel_of_forall_subset

#check @TopComb.Cech.GCovering.mem_nerveFull_of_forall_subset
/--
info: 'TopComb.Cech.GCovering.mem_nerveFull_of_forall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerveFull_of_forall_subset

#check @TopComb.Cech.GCovering.IsProjection.forall_image
/--
info: 'TopComb.Cech.GCovering.IsProjection.forall_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.forall_image

#check @TopComb.Cech.GCovering.IsProjection.forall_union_image
/--
info: 'TopComb.Cech.GCovering.IsProjection.forall_union_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.forall_union_image

#check @TopComb.Cech.GCovering.IsProjection.image_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsProjection.image_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.image_mem_nerve

#check @TopComb.Cech.GCovering.IsProjection.image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsProjection.image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsProjection.image_mem_nerveFull
/--
info: 'TopComb.Cech.GCovering.IsProjection.image_mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.image_mem_nerveFull

#check @TopComb.Cech.GCovering.IsProjection.union_image_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsProjection.union_image_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.union_image_mem_nerve

#check @TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveFull
/--
info: 'TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.union_image_mem_nerveFull

#check @TopComb.Cech.GCovering.IsProjection.simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.simplicialMap

#check @TopComb.Cech.GCovering.IsProjection.relMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.relMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.relMap

#check @TopComb.Cech.GCovering.IsProjection.fullMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.fullMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.fullMap

#check @TopComb.Cech.GCovering.IsProjection.coe_simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.coe_simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.coe_simplicialMap

#check @TopComb.Cech.GCovering.IsProjection.coe_relMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.coe_relMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.coe_relMap

#check @TopComb.Cech.GCovering.IsProjection.coe_fullMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.coe_fullMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.coe_fullMap

#check @TopComb.Cech.GCovering.IsProjection.areContiguous
/--
info: 'TopComb.Cech.GCovering.IsProjection.areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.areContiguous

#check @TopComb.Cech.GCovering.IsProjection.areContiguous_relMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.areContiguous_relMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.areContiguous_relMap

#check @TopComb.Cech.GCovering.IsProjection.areContiguous_fullMap
/--
info: 'TopComb.Cech.GCovering.IsProjection.areContiguous_fullMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.areContiguous_fullMap

#check @TopComb.Cech.GCovering.image_mk_smul_set
/--
info: 'TopComb.Cech.GCovering.image_mk_smul_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.image_mk_smul_set

#check @TopComb.Cech.GCovering.orbitSet
/--
info: 'TopComb.Cech.GCovering.orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet

#check @TopComb.Cech.GCovering.orbitSet_mk
/--
info: 'TopComb.Cech.GCovering.orbitSet_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet_mk

#check @TopComb.Cech.GCovering.orbitSet_nonempty
/--
info: 'TopComb.Cech.GCovering.orbitSet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet_nonempty

#check @TopComb.Cech.GCovering.iUnion_orbitSet
/--
info: 'TopComb.Cech.GCovering.iUnion_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.iUnion_orbitSet

#check @TopComb.Cech.GCovering.isOpen_orbitSet
/--
info: 'TopComb.Cech.GCovering.isOpen_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isOpen_orbitSet

#check @TopComb.Cech.GCovering.orbitNerve
/--
info: 'TopComb.Cech.GCovering.orbitNerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitNerve

#check @TopComb.Cech.GCovering.mem_orbitNerve
/--
info: 'TopComb.Cech.GCovering.mem_orbitNerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_orbitNerve

#check @TopComb.Cech.GCovering.nerve_quotient_eq_orbitNerve
/--
info: 'TopComb.Cech.GCovering.nerve_quotient_eq_orbitNerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerve_quotient_eq_orbitNerve

#check @TopComb.Cech.GCovering.exists_smul_eq_of_image_eq
/--
info: 'TopComb.Cech.GCovering.exists_smul_eq_of_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_smul_eq_of_image_eq

#check @TopComb.Cech.GCovering.smul_preimage_mk
/--
info: 'TopComb.Cech.GCovering.smul_preimage_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smul_preimage_mk

#check @TopComb.Cech.GCovering.orbitComap
/--
info: 'TopComb.Cech.GCovering.orbitComap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitComap

#check @TopComb.Cech.GCovering.orbitSet_orbitComap_mk
/--
info: 'TopComb.Cech.GCovering.orbitSet_orbitComap_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.orbitSet_orbitComap_mk

#check @TopComb.Cech.GCovering.range_orbitSet_orbitComap
/--
info: 'TopComb.Cech.GCovering.range_orbitSet_orbitComap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.range_orbitSet_orbitComap

#check @TopComb.Cech.GCovering.injective_orbitSet_orbitComap
/--
info: 'TopComb.Cech.GCovering.injective_orbitSet_orbitComap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.injective_orbitSet_orbitComap

#check @TopComb.Cech.GCovering.IsStarProjection
/--
info: 'TopComb.Cech.GCovering.IsStarProjection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection

#check @TopComb.Cech.GCovering.IsStarRefinement
/--
info: 'TopComb.Cech.GCovering.IsStarRefinement' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarRefinement

#check @TopComb.Cech.GCovering.IsStarProjection.isProjection
/--
info: 'TopComb.Cech.GCovering.IsStarProjection.isProjection' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.isProjection

#check @TopComb.Cech.GCovering.IsStarProjection.subset_of_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsStarProjection.subset_of_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.subset_of_mem_nerve

#check @TopComb.Cech.GCovering.IsStarProjection.image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsStarProjection.image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsStarProjection.fullToRelMap
/--
info: 'TopComb.Cech.GCovering.IsStarProjection.fullToRelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.fullToRelMap

#check @TopComb.Cech.GCovering.IsStarProjection.coe_fullToRelMap
/--
info: 'TopComb.Cech.GCovering.IsStarProjection.coe_fullToRelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarProjection.coe_fullToRelMap

#check @TopComb.Cech.GCovering.IsProjection.comp_isStarProjection
/--
info: 'TopComb.Cech.GCovering.IsProjection.comp_isStarProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.comp_isStarProjection

#check @TopComb.Cech.GCovering.IsStarRefinement.exists_equivariant
/--
info: 'TopComb.Cech.GCovering.IsStarRefinement.exists_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsStarRefinement.exists_equivariant

#check @TopComb.Cech.mem_preFixedComplex_iff
/--
info: 'TopComb.Cech.mem_preFixedComplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_preFixedComplex_iff

#check @TopComb.Cech.GCovering.smul_eq_of_mem_fixedPoints
/--
info: 'TopComb.Cech.GCovering.smul_eq_of_mem_fixedPoints' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smul_eq_of_mem_fixedPoints

#check @TopComb.Cech.GCovering.Vertex.smul_eq_of_mem_fixedPoints
/--
info: 'TopComb.Cech.GCovering.Vertex.smul_eq_of_mem_fixedPoints' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Vertex.smul_eq_of_mem_fixedPoints

#check @TopComb.Cech.GCovering.nerveRel_inter_fixedPoints_le
/--
info: 'TopComb.Cech.GCovering.nerveRel_inter_fixedPoints_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveRel_inter_fixedPoints_le

#check @TopComb.Cech.GCovering.FixedMeets
/--
info: 'TopComb.Cech.GCovering.FixedMeets' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.FixedMeets

#check @TopComb.Cech.GCovering.nerveFull_inter_fixedPoints_le
/--
info: 'TopComb.Cech.GCovering.nerveFull_inter_fixedPoints_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.nerveFull_inter_fixedPoints_le

#check @TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveRel_le
/--
info: 'TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveRel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveRel_le

#check @TopComb.Cech.GCovering.fixedMeets_of_fixedSubcomplex_le
/--
info: 'TopComb.Cech.GCovering.fixedMeets_of_fixedSubcomplex_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.fixedMeets_of_fixedSubcomplex_le

#check @TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveFull_eq
/--
info: 'TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveFull_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerveFull_eq

#check @TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerve_eq
/--
info: 'TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerve_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.FixedMeets.fixedSubcomplex_nerve_eq

#check @TopComb.Cech.GCovering.exists_refines_fixedMeets
/--
info: 'TopComb.Cech.GCovering.exists_refines_fixedMeets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_refines_fixedMeets

#check @TopComb.Cech.GCovering.exists_refines_fixedPoints
/--
info: 'TopComb.Cech.GCovering.exists_refines_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_refines_fixedPoints

#check @TopComb.Cech.GCovering.DimLE.mono
/--
info: 'TopComb.Cech.GCovering.DimLE.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.DimLE.mono

#check @TopComb.Cech.GCovering.dimLE_of_subset_finset
/--
info: 'TopComb.Cech.GCovering.dimLE_of_subset_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_of_subset_finset

#check @TopComb.Cech.GCovering.exists_refines_dimLE_of_coveringDimLE
/--
info: 'TopComb.Cech.GCovering.exists_refines_dimLE_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_refines_dimLE_of_coveringDimLE

#check @TopComb.Cech.finitistic_of_coveringDimLE
/--
info: 'TopComb.Cech.finitistic_of_coveringDimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_of_coveringDimLE

#check @TopComb.Cech.finitistic_of_compactSpace
/--
info: 'TopComb.Cech.finitistic_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_of_compactSpace

#check @TopComb.Cech.Finitistic.subtype_of_isClosed
/--
info: 'TopComb.Cech.Finitistic.subtype_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic.subtype_of_isClosed

#check @TopComb.Cech.GCovering.invInter
/--
info: 'TopComb.Cech.GCovering.invInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.invInter

#check @TopComb.Cech.GCovering.mem_invInter
/--
info: 'TopComb.Cech.GCovering.mem_invInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_invInter

#check @TopComb.Cech.GCovering.invInter_refines
/--
info: 'TopComb.Cech.GCovering.invInter_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.invInter_refines

#check @TopComb.Cech.GCovering.smul_mem_invInter
/--
info: 'TopComb.Cech.GCovering.smul_mem_invInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smul_mem_invInter

#check @TopComb.Cech.GCovering.dimLE_invInter
/--
info: 'TopComb.Cech.GCovering.dimLE_invInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_invInter

#check @TopComb.Cech.Finitistic.exists_invariant_refines_dimLE
/--
info: 'TopComb.Cech.Finitistic.exists_invariant_refines_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.Finitistic.exists_invariant_refines_dimLE

#check @TopComb.Cech.GCovering.mem_nerve_of_preimage
/--
info: 'TopComb.Cech.GCovering.mem_nerve_of_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_nerve_of_preimage

#check @TopComb.Cech.GCovering.smul_preimage_of_equivariant
/--
info: 'TopComb.Cech.GCovering.smul_preimage_of_equivariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.smul_preimage_of_equivariant

#check @TopComb.Cech.GCovering.comap
/--
info: 'TopComb.Cech.GCovering.comap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.comap

#check @TopComb.Cech.GCovering.mem_comap_sets
/--
info: 'TopComb.Cech.GCovering.mem_comap_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.mem_comap_sets

#check @TopComb.Cech.GCovering.isRegular_comap
/--
info: 'TopComb.Cech.GCovering.isRegular_comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isRegular_comap

#check @TopComb.Cech.GCovering.dimLE_comap
/--
info: 'TopComb.Cech.GCovering.dimLE_comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.dimLE_comap

#check @TopComb.Cech.GCovering.Refines.comap
/--
info: 'TopComb.Cech.GCovering.Refines.comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.Refines.comap

#check @TopComb.Cech.GCovering.IsProjectionAlong
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong

#check @TopComb.Cech.GCovering.isProjectionAlong_id_iff
/--
info: 'TopComb.Cech.GCovering.isProjectionAlong_id_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.isProjectionAlong_id_iff

#check @TopComb.Cech.GCovering.IsProjectionAlong.comp_isProjection
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.comp_isProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.comp_isProjection

#check @TopComb.Cech.GCovering.IsProjection.comp_isProjectionAlong
/--
info: 'TopComb.Cech.GCovering.IsProjection.comp_isProjectionAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjection.comp_isProjectionAlong

#check @TopComb.Cech.GCovering.iInter_subset_preimage_iInter
/--
info: 'TopComb.Cech.GCovering.iInter_subset_preimage_iInter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.iInter_subset_preimage_iInter

#check @TopComb.Cech.GCovering.IsProjectionAlong.forall_union_image
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.forall_union_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.forall_union_image

#check @TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerve

#check @TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveFull
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.union_image_mem_nerveFull

#check @TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerve
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerve

#check @TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveRel
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveRel

#check @TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveFull
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.image_mem_nerveFull

#check @TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.simplicialMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.coe_simplicialMap
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.coe_simplicialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.coe_simplicialMap

#check @TopComb.Cech.GCovering.IsProjectionAlong.areContiguous
/--
info: 'TopComb.Cech.GCovering.IsProjectionAlong.areContiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.IsProjectionAlong.areContiguous

#check @TopComb.Cech.GCovering.exists_equivariant_isProjectionAlong_comap
/--
info: 'TopComb.Cech.GCovering.exists_equivariant_isProjectionAlong_comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.exists_equivariant_isProjectionAlong_comap
