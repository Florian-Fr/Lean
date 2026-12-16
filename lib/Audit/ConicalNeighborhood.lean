module

import TopComb.TransformationGroups.ConicalNeighborhood

/-! # Axiom audit of the library: conical neighborhoods

Prints the results of `TopComb.TransformationGroups.ConicalNeighborhood` (the ray coordinate of an
open cone, conical structures of `(X/A)/G` with vertex `{A}*`, product structures over the bands
of a cone, and Theorem II.8.3 of Bredon's *Introduction to Compact Transformation Groups*), and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ConicalNeighborhood.lean`. -/

#check TopComb.OpenCone.ray_mk_of_ne_zero
/-- info: 'TopComb.OpenCone.ray_mk_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.ray_mk_of_ne_zero

#check TopComb.OpenCone.mk_ray_radius
/-- info: 'TopComb.OpenCone.mk_ray_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.mk_ray_radius

#check TopComb.OpenCone.isOpen_radius_ne_zero
/-- info: 'TopComb.OpenCone.isOpen_radius_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isOpen_radius_ne_zero

#check TopComb.OpenCone.continuousOn_ray
/-- info: 'TopComb.OpenCone.continuousOn_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuousOn_ray

#check TopComb.IsConicalCollapse.continuous
/-- info: 'TopComb.IsConicalCollapse.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConicalCollapse.continuous

#check TopComb.IsConicalCollapse.surjective
/-- info: 'TopComb.IsConicalCollapse.surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConicalCollapse.surjective

#check TopComb.IsConicalCollapse.label_eq_some
/-- info: 'TopComb.IsConicalCollapse.label_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConicalCollapse.label_eq_some

#check TopComb.IsConicalCollapse.comp_homeomorph
/-- info: 'TopComb.IsConicalCollapse.comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConicalCollapse.comp_homeomorph

#check TopComb.isConicalCollapse_iff_exists_homeomorph
/-- info: 'TopComb.isConicalCollapse_iff_exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConicalCollapse_iff_exists_homeomorph

#check TopComb.coneLevel_smul
/-- info: 'TopComb.coneLevel_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneLevel_smul

#check TopComb.coneRay_smul
/-- info: 'TopComb.coneRay_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneRay_smul

#check TopComb.continuous_coneLevel
/-- info: 'TopComb.continuous_coneLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneLevel

#check TopComb.apply_offVertexHomeomorph_symm
/-- info: 'TopComb.apply_offVertexHomeomorph_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_offVertexHomeomorph_symm

#check TopComb.band_pos
/-- info: 'TopComb.band_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.band_pos

#check TopComb.continuous_bandPoint
/-- info: 'TopComb.continuous_bandPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_bandPoint

#check TopComb.exists_isLevelMove_Icc_of_isConicalCollapse
/-- info: 'TopComb.exists_isLevelMove_Icc_of_isConicalCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_Icc_of_isConicalCollapse

#check TopComb.isLevelMove_glueBands
/-- info: 'TopComb.isLevelMove_glueBands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLevelMove_glueBands

#check TopComb.levelMoveCommutes_glueBands
/-- info: 'TopComb.levelMoveCommutes_glueBands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMoveCommutes_glueBands

#check TopComb.glueBands_succ
/-- info: 'TopComb.glueBands_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueBands_succ

#check TopComb.glueBands_of_le
/-- info: 'TopComb.glueBands_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueBands_of_le

#check TopComb.mem_Icc_ceil
/-- info: 'TopComb.mem_Icc_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_Icc_ceil

#check TopComb.exists_isLevelMove_Ici
/-- info: 'TopComb.exists_isLevelMove_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_Ici

#check TopComb.exists_equivariantHomeomorph_of_isLevelMove
/-- info: 'TopComb.exists_equivariantHomeomorph_of_isLevelMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_of_isLevelMove

#check TopComb.exists_isLevelMove_Ici_of_isConicalCollapse
/-- info: 'TopComb.exists_isLevelMove_Ici_of_isConicalCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_Ici_of_isConicalCollapse

#check TopComb.OpenCone.eq_of_radius_eq_zero
/-- info: 'TopComb.OpenCone.eq_of_radius_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.eq_of_radius_eq_zero

#check TopComb.orbitTypeOf_apply_of_injective
/-- info: 'TopComb.orbitTypeOf_apply_of_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_apply_of_injective

#check TopComb.exists_equivariantHomeomorph_of_isConicalCollapse
/-- info: 'TopComb.exists_equivariantHomeomorph_of_isConicalCollapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_of_isConicalCollapse
