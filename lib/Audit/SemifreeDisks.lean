module

import TopComb.TransformationGroups.SemifreeDisks.InvariantField
import TopComb.TransformationGroups.SemifreeDisks.VanKampenRemoval
import TopComb.TransformationGroups.SemifreeDisks.OrbitRemoval
import TopComb.TransformationGroups.SemifreeDisks.InvariantSets
import TopComb.TransformationGroups.SemifreeDisks.FixedPointFlow
import TopComb.TransformationGroups.SemifreeDisks.LinearOrbits
import TopComb.TransformationGroups.SemifreeDisks.FixedSubspace
import TopComb.TransformationGroups.SemifreeDisks.OrthogonalChart
import TopComb.TransformationGroups.SemifreeDisks.RadialFunction
import TopComb.TransformationGroups.SemifreeDisks.FixedDisk
import TopComb.TransformationGroups.SemifreeDisks.BallChart
import TopComb.TransformationGroups.SemifreeDisks.InvariantFunction
import TopComb.TransformationGroups.SemifreeDisks.QuotientStrip
import TopComb.TransformationGroups.SemifreeDisks.RelativeVanishing
import TopComb.TransformationGroups.SemifreeDisks.FreePart
import TopComb.TransformationGroups.SemifreeDisks.CircleOrbitHomology
import TopComb.TransformationGroups.SemifreeDisks.StripRemoval
import TopComb.TransformationGroups.SemifreeDisks.FixedTube
import TopComb.TransformationGroups.SemifreeDisks.StripHomotopy
import TopComb.TransformationGroups.SemifreeDisks.LinearBallExpansion
import TopComb.TransformationGroups.SemifreeDisks.DiskLinearization
import TopComb.TransformationGroups.SemifreeDisks.BallCollar
import TopComb.TransformationGroups.SemifreeDisks.BallExtension
import TopComb.TransformationGroups.SemifreeDisks.ShrunkBall
import TopComb.TransformationGroups.SemifreeDisks.BallLinearization

/-! # Axiom audit of the library: semifree circle actions on disks

Prints the statements on smooth semifree circle actions on disks (Theorem VI.9.1 of Bredon's
*Introduction to Compact Transformation Groups*), with the `h`-cobordism theorem for tame strips that
their proof uses, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SemifreeDisks.lean`. -/

/-! ## The `h`-cobordism theorem for tame strips -/

#check DifferentialGeometry.Topology.hcobordism_strip_of_tame
/-- info: 'DifferentialGeometry.Topology.hcobordism_strip_of_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.hcobordism_strip_of_tame

/-! ## `InvariantField` -/

#check TopComb.SemifreeDisks.le_of_deriv_mem_Icc
/-- info: 'TopComb.SemifreeDisks.le_of_deriv_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.le_of_deriv_mem_Icc

#check TopComb.SemifreeDisks.eq_sub_of_deriv_eq
/-- info: 'TopComb.SemifreeDisks.eq_sub_of_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.eq_sub_of_deriv_eq

#check TopComb.SemifreeDisks.exists_invariant_field_mem_convex
/-- info: 'TopComb.SemifreeDisks.exists_invariant_field_mem_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_invariant_field_mem_convex

#check TopComb.SemifreeDisks.mfderiv_smul_of_invariant
/-- info: 'TopComb.SemifreeDisks.mfderiv_smul_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mfderiv_smul_of_invariant

#check TopComb.SemifreeDisks.exists_invariant_field
/-- info: 'TopComb.SemifreeDisks.exists_invariant_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_invariant_field

#check TopComb.SemifreeDisks.exists_equivariant_flow_of_invariant
/-- info: 'TopComb.SemifreeDisks.exists_equivariant_flow_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_equivariant_flow_of_invariant

#check TopComb.SemifreeDisks.hasDerivAt_along
/-- info: 'TopComb.SemifreeDisks.hasDerivAt_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.hasDerivAt_along

#check TopComb.SemifreeDisks.exists_equivariant_sublevel_diffeomorph
/-- info: 'TopComb.SemifreeDisks.exists_equivariant_sublevel_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_equivariant_sublevel_diffeomorph

/-! ## `VanKampenRemoval` -/

#check TopComb.SemifreeDisks.full_map_fst
/-- info: 'TopComb.SemifreeDisks.full_map_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.full_map_fst

#check TopComb.SemifreeDisks.faithful_map_fst
/-- info: 'TopComb.SemifreeDisks.faithful_map_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.faithful_map_fst

#check TopComb.SemifreeDisks.map_comp_map
/-- info: 'TopComb.SemifreeDisks.map_comp_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.map_comp_map

#check TopComb.SemifreeDisks.map_homeomorph_comp_symm
/-- info: 'TopComb.SemifreeDisks.map_homeomorph_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.map_homeomorph_comp_symm

#check TopComb.SemifreeDisks.faithful_map_homeomorph
/-- info: 'TopComb.SemifreeDisks.faithful_map_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.faithful_map_homeomorph

#check TopComb.SemifreeDisks.full_map_homeomorph
/-- info: 'TopComb.SemifreeDisks.full_map_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.full_map_homeomorph

#check TopComb.SemifreeDisks.fullyFaithful_of_fst
/-- info: 'TopComb.SemifreeDisks.fullyFaithful_of_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fullyFaithful_of_fst

#check TopComb.SemifreeDisks.simplyConnectedSpace_of_interior_cover
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_of_interior_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_of_interior_cover

/-! ## `OrbitRemoval` -/

#check TopComb.SemifreeDisks.orbitCongr_mk
/-- info: 'TopComb.SemifreeDisks.orbitCongr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.orbitCongr_mk

#check TopComb.SemifreeDisks.mem_restrictSub
/-- info: 'TopComb.SemifreeDisks.mem_restrictSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mem_restrictSub

#check TopComb.SemifreeDisks.orbitHomeo_mk
/-- info: 'TopComb.SemifreeDisks.orbitHomeo_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.orbitHomeo_mk

#check TopComb.SemifreeDisks.orbitProd_mk_fst
/-- info: 'TopComb.SemifreeDisks.orbitProd_mk_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.orbitProd_mk_fst

#check TopComb.SemifreeDisks.simplyConnectedSpace_orbit_of_tube
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_orbit_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_orbit_of_tube

/-! ## `InvariantSets` -/

#check TopComb.SemifreeDisks.mem_freeSub
/-- info: 'TopComb.SemifreeDisks.mem_freeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mem_freeSub

#check TopComb.SemifreeDisks.isOpen_freeSub
/-- info: 'TopComb.SemifreeDisks.isOpen_freeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.isOpen_freeSub

#check TopComb.SemifreeDisks.mem_valueSub
/-- info: 'TopComb.SemifreeDisks.mem_valueSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mem_valueSub

#check TopComb.SemifreeDisks.exists_orbitHomeo_of_isEmbedding
/-- info: 'TopComb.SemifreeDisks.exists_orbitHomeo_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orbitHomeo_of_isEmbedding

/-! ## `FixedPointFlow` -/

#check TopComb.SemifreeDisks.isCriticalPointAt_iff
/-- info: 'TopComb.SemifreeDisks.isCriticalPointAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.isCriticalPointAt_iff

#check TopComb.SemifreeDisks.isOpen_regular
/-- info: 'TopComb.SemifreeDisks.isOpen_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.isOpen_regular

#check TopComb.SemifreeDisks.exists_field_near_fixedPoints
/-- info: 'TopComb.SemifreeDisks.exists_field_near_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_field_near_fixedPoints

/-! ## `LinearOrbits` -/

#check TopComb.SemifreeDisks.isConnected_orbit_circle
/-- info: 'TopComb.SemifreeDisks.isConnected_orbit_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.isConnected_orbit_circle

#check TopComb.SemifreeDisks.simplyConnectedSpace_orbit_ball
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_orbit_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_orbit_ball

#check TopComb.SemifreeDisks.neg_one_smul_of_free
/-- info: 'TopComb.SemifreeDisks.neg_one_smul_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.neg_one_smul_of_free

#check TopComb.SemifreeDisks.exists_smul_eq_of_finrank_le_two
/-- info: 'TopComb.SemifreeDisks.exists_smul_eq_of_finrank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_smul_eq_of_finrank_le_two

#check TopComb.SemifreeDisks.simplyConnectedSpace_orbit_punctured
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_orbit_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_orbit_punctured

/-! ## `FixedSubspace` -/

#check TopComb.SemifreeDisks.mem_fixedSubspace
/-- info: 'TopComb.SemifreeDisks.mem_fixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mem_fixedSubspace

#check TopComb.SemifreeDisks.inner_smul_smul_of_norm
/-- info: 'TopComb.SemifreeDisks.inner_smul_smul_of_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.inner_smul_smul_of_norm

#check TopComb.SemifreeDisks.smul_mem_orthogonal
/-- info: 'TopComb.SemifreeDisks.smul_mem_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.smul_mem_orthogonal

#check TopComb.SemifreeDisks.fixedPart_mem
/-- info: 'TopComb.SemifreeDisks.fixedPart_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fixedPart_mem

#check TopComb.SemifreeDisks.normalPart_mem
/-- info: 'TopComb.SemifreeDisks.normalPart_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_mem

#check TopComb.SemifreeDisks.normalPart_add_fixedPart
/-- info: 'TopComb.SemifreeDisks.normalPart_add_fixedPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_add_fixedPart

#check TopComb.SemifreeDisks.continuous_fixedPart
/-- info: 'TopComb.SemifreeDisks.continuous_fixedPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.continuous_fixedPart

#check TopComb.SemifreeDisks.continuous_normalPart
/-- info: 'TopComb.SemifreeDisks.continuous_normalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.continuous_normalPart

#check TopComb.SemifreeDisks.fixedPart_add
/-- info: 'TopComb.SemifreeDisks.fixedPart_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fixedPart_add

#check TopComb.SemifreeDisks.normalPart_add
/-- info: 'TopComb.SemifreeDisks.normalPart_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_add

#check TopComb.SemifreeDisks.fixedPart_smul
/-- info: 'TopComb.SemifreeDisks.fixedPart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fixedPart_smul

#check TopComb.SemifreeDisks.normalPart_smul
/-- info: 'TopComb.SemifreeDisks.normalPart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_smul

#check TopComb.SemifreeDisks.normalPart_eq_zero_iff
/-- info: 'TopComb.SemifreeDisks.normalPart_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_eq_zero_iff

#check TopComb.SemifreeDisks.norm_sq_eq_parts
/-- info: 'TopComb.SemifreeDisks.norm_sq_eq_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.norm_sq_eq_parts

#check TopComb.SemifreeDisks.normalPart_joinVec
/-- info: 'TopComb.SemifreeDisks.normalPart_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.normalPart_joinVec

#check TopComb.SemifreeDisks.fixedPart_joinVec
/-- info: 'TopComb.SemifreeDisks.fixedPart_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fixedPart_joinVec

#check TopComb.SemifreeDisks.norm_joinVec
/-- info: 'TopComb.SemifreeDisks.norm_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.norm_joinVec

#check TopComb.SemifreeDisks.direction_joinVec
/-- info: 'TopComb.SemifreeDisks.direction_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.direction_joinVec

#check TopComb.SemifreeDisks.fixedPart_ne_zero
/-- info: 'TopComb.SemifreeDisks.fixedPart_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.fixedPart_ne_zero

#check TopComb.SemifreeDisks.joinVec_eq
/-- info: 'TopComb.SemifreeDisks.joinVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.joinVec_eq

#check TopComb.SemifreeDisks.continuous_joinVec
/-- info: 'TopComb.SemifreeDisks.continuous_joinVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.continuous_joinVec

/-! ## `OrthogonalChart` -/

#check TopComb.SemifreeDisks.IsOrthogonalChart.zero_mem
/-- info: 'TopComb.SemifreeDisks.IsOrthogonalChart.zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.IsOrthogonalChart.zero_mem

#check TopComb.SemifreeDisks.IsOrthogonalChart.symm_zero
/-- info: 'TopComb.SemifreeDisks.IsOrthogonalChart.symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.IsOrthogonalChart.symm_zero

#check TopComb.SemifreeDisks.IsOrthogonalChart.smul_symm
/-- info: 'TopComb.SemifreeDisks.IsOrthogonalChart.smul_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.IsOrthogonalChart.smul_symm

#check TopComb.SemifreeDisks.IsOrthogonalChart.fixed_iff
/-- info: 'TopComb.SemifreeDisks.IsOrthogonalChart.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.IsOrthogonalChart.fixed_iff

#check TopComb.SemifreeDisks.exists_orthogonal_chart
/-- info: 'TopComb.SemifreeDisks.exists_orthogonal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orthogonal_chart

#check TopComb.SemifreeDisks.exists_fixed_vector
/-- info: 'TopComb.SemifreeDisks.exists_fixed_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_fixed_vector

/-! ## `RadialFunction` -/

#check TopComb.SemifreeDisks.hasDerivAt_ray
/-- info: 'TopComb.SemifreeDisks.hasDerivAt_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.hasDerivAt_ray

#check TopComb.SemifreeDisks.lt_of_radial_pos
/-- info: 'TopComb.SemifreeDisks.lt_of_radial_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.lt_of_radial_pos

#check TopComb.SemifreeDisks.radial_pos_of_max
/-- info: 'TopComb.SemifreeDisks.radial_pos_of_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.radial_pos_of_max

#check TopComb.SemifreeDisks.exists_radial_function
/-- info: 'TopComb.SemifreeDisks.exists_radial_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_radial_function

/-! ## `FixedDisk` -/

#check TopComb.SemifreeDisks.exists_local_left_inverse
/-- info: 'TopComb.SemifreeDisks.exists_local_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_local_left_inverse

#check TopComb.SemifreeDisks.FixedDisk.fixed
/-- info: 'TopComb.SemifreeDisks.FixedDisk.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.fixed

#check TopComb.SemifreeDisks.FixedDisk.le_one
/-- info: 'TopComb.SemifreeDisks.FixedDisk.le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.le_one

#check TopComb.SemifreeDisks.FixedDisk.contMDiffAt
/-- info: 'TopComb.SemifreeDisks.FixedDisk.contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.contMDiffAt

#check TopComb.SemifreeDisks.FixedDisk.contDiffOn
/-- info: 'TopComb.SemifreeDisks.FixedDisk.contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.contDiffOn

#check TopComb.SemifreeDisks.FixedDisk.chart_smooth
/-- info: 'TopComb.SemifreeDisks.FixedDisk.chart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.chart_smooth

#check TopComb.SemifreeDisks.FixedDisk.exists_left_inverse
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_left_inverse

#check TopComb.SemifreeDisks.FixedDisk.exists_pos_of_eq_one
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_pos_of_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_pos_of_eq_one

#check TopComb.SemifreeDisks.FixedDisk.lt_one_iff
/-- info: 'TopComb.SemifreeDisks.FixedDisk.lt_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.lt_one_iff

#check TopComb.SemifreeDisks.FixedDisk.radial_pos
/-- info: 'TopComb.SemifreeDisks.FixedDisk.radial_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.radial_pos

/-! ## `BallChart` -/

#check TopComb.SemifreeDisks.FixedDisk.exists_ball_chart
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_ball_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_ball_chart

/-! ## `InvariantFunction` -/

#check TopComb.SemifreeDisks.exists_invariant_average
/-- info: 'TopComb.SemifreeDisks.exists_invariant_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_invariant_average

#check DifferentialGeometry.Topology.Morse.IsCriticalPointAt.of_eventuallyEq_affine
/-- info: 'DifferentialGeometry.Topology.Morse.IsCriticalPointAt.of_eventuallyEq_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DifferentialGeometry.Topology.Morse.IsCriticalPointAt.of_eventuallyEq_affine

#check TopComb.SemifreeDisks.FixedDisk.exists_local_coordinates
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_local_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_local_coordinates

#check TopComb.SemifreeDisks.FixedDisk.exists_adapted_function
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_adapted_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_adapted_function

/-! ## `QuotientStrip` -/

#check TopComb.SemifreeDisks.tameStrip_of_submersion
/-- info: 'TopComb.SemifreeDisks.tameStrip_of_submersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.tameStrip_of_submersion

#check TopComb.SemifreeDisks.exists_invariant_modification
/-- info: 'TopComb.SemifreeDisks.exists_invariant_modification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_invariant_modification

/-! ## `RelativeVanishing` -/

#check TopComb.SemifreeDisks.relHomologyVanishes_iff
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_iff

#check TopComb.SemifreeDisks.relHomologyVanishes_of_retract
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_of_retract

#check TopComb.SemifreeDisks.relHomologyVanishes_of_homeomorph
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_of_homeomorph

#check TopComb.SemifreeDisks.relHomologyVanishes_iff_ofInclusion
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_iff_ofInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_iff_ofInclusion

#check TopComb.SemifreeDisks.homotopic_of_contractible
/-- info: 'TopComb.SemifreeDisks.homotopic_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.homotopic_of_contractible

#check TopComb.SemifreeDisks.relHomologyVanishes_of_contractible
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_of_contractible

#check TopComb.SemifreeDisks.relHomologyVanishes_excision
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_excision

#check TopComb.SemifreeDisks.relHomologyVanishes_compl
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_compl

/-! ## `FreePart` -/

#check TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_orbit_strip
/-- info: 'TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_orbit_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_orbit_strip

/-! ## `CircleOrbitHomology` -/

#check TopComb.SemifreeDisks.subsingleton_cohomology_orbitSet
/-- info: 'TopComb.SemifreeDisks.subsingleton_cohomology_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.subsingleton_cohomology_orbitSet

#check TopComb.SemifreeDisks.exactAt_of_characters
/-- info: 'TopComb.SemifreeDisks.exactAt_of_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exactAt_of_characters

#check TopComb.SemifreeDisks.subsingleton_cohomology_of_homology
/-- info: 'TopComb.SemifreeDisks.subsingleton_cohomology_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.subsingleton_cohomology_of_homology

#check TopComb.SemifreeDisks.isZero_homology_of_cohomology
/-- info: 'TopComb.SemifreeDisks.isZero_homology_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.isZero_homology_of_cohomology

#check TopComb.SemifreeDisks.relHomologyVanishes_orbitSet
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_orbitSet

/-! ## `StripRemoval` -/

#check TopComb.SemifreeDisks.relHomologyVanishes_cylinder
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_cylinder

#check TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_strip
/-- info: 'TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_strip

#check TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_level
/-- info: 'TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.StripTube.simplyConnectedSpace_orbit_level

#check TopComb.SemifreeDisks.StripTube.relHomologyVanishes_orbit_strip
/-- info: 'TopComb.SemifreeDisks.StripTube.relHomologyVanishes_orbit_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.StripTube.relHomologyVanishes_orbit_strip

/-! ## `FixedTube` -/

#check TopComb.SemifreeDisks.LinearBall.mem_target
/-- info: 'TopComb.SemifreeDisks.LinearBall.mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.mem_target

#check TopComb.SemifreeDisks.LinearBall.value_symm
/-- info: 'TopComb.SemifreeDisks.LinearBall.value_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.value_symm

#check TopComb.SemifreeDisks.LinearBall.norm_eq_one
/-- info: 'TopComb.SemifreeDisks.LinearBall.norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.norm_eq_one

#check TopComb.SemifreeDisks.LinearBall.smul_symm
/-- info: 'TopComb.SemifreeDisks.LinearBall.smul_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.smul_symm

#check TopComb.SemifreeDisks.nonempty_stripTube
/-- info: 'TopComb.SemifreeDisks.nonempty_stripTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.nonempty_stripTube

/-! ## `StripHomotopy` -/

#check TopComb.SemifreeDisks.simplyConnectedSpace_of_retract
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_of_retract

#check TopComb.SemifreeDisks.LinearBall.lt_iff
/-- info: 'TopComb.SemifreeDisks.LinearBall.lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.lt_iff

#check TopComb.SemifreeDisks.LinearBall.le_iff
/-- info: 'TopComb.SemifreeDisks.LinearBall.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.le_iff

#check TopComb.SemifreeDisks.LinearBall.exists_homeomorph
/-- info: 'TopComb.SemifreeDisks.LinearBall.exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.exists_homeomorph

#check TopComb.SemifreeDisks.exists_strip_retraction
/-- info: 'TopComb.SemifreeDisks.exists_strip_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_strip_retraction

#check TopComb.SemifreeDisks.simplyConnectedSpace_strip
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_strip

#check TopComb.SemifreeDisks.relHomologyVanishes_strip
/-- info: 'TopComb.SemifreeDisks.relHomologyVanishes_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.relHomologyVanishes_strip

/-! ## `LinearBallExpansion` -/

#check TopComb.SemifreeDisks.exists_map_milnorJoin
/-- info: 'TopComb.SemifreeDisks.exists_map_milnorJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_map_milnorJoin

#check TopComb.SemifreeDisks.LinearBall.not_isCriticalPointAt
/-- info: 'TopComb.SemifreeDisks.LinearBall.not_isCriticalPointAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.LinearBall.not_isCriticalPointAt

#check TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_linearBall
/-- info: 'TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_linearBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_equivariant_diffeomorph_of_linearBall

/-! ## `DiskLinearization` -/

#check TopComb.SemifreeDisks.smul_eq_of_isOpen_fixed
/-- info: 'TopComb.SemifreeDisks.smul_eq_of_isOpen_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.smul_eq_of_isOpen_fixed

#check TopComb.SemifreeDisks.FixedDisk.exists_linearization
/-- info: 'TopComb.SemifreeDisks.FixedDisk.exists_linearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.FixedDisk.exists_linearization

/-! ## `BallCollar` -/

#check TopComb.SemifreeDisks.BallAction.hasFDerivAt
/-- info: 'TopComb.SemifreeDisks.BallAction.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.hasFDerivAt

#check TopComb.SemifreeDisks.BallAction.spaceDeriv_congr
/-- info: 'TopComb.SemifreeDisks.BallAction.spaceDeriv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.spaceDeriv_congr

#check TopComb.SemifreeDisks.BallAction.spaceDeriv_add
/-- info: 'TopComb.SemifreeDisks.BallAction.spaceDeriv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.spaceDeriv_add

#check TopComb.SemifreeDisks.BallAction.neg_apply
/-- info: 'TopComb.SemifreeDisks.BallAction.neg_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.neg_apply

#check TopComb.SemifreeDisks.BallAction.spaceDeriv_surjective
/-- info: 'TopComb.SemifreeDisks.BallAction.spaceDeriv_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.spaceDeriv_surjective

#check TopComb.SemifreeDisks.BallAction.exists_normSq_deriv_pos
/-- info: 'TopComb.SemifreeDisks.BallAction.exists_normSq_deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.exists_normSq_deriv_pos

#check TopComb.SemifreeDisks.BallAction.differentiableAt_normSq
/-- info: 'TopComb.SemifreeDisks.BallAction.differentiableAt_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.differentiableAt_normSq

#check TopComb.SemifreeDisks.BallAction.normSq_le
/-- info: 'TopComb.SemifreeDisks.BallAction.normSq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.normSq_le

#check TopComb.SemifreeDisks.BallAction.norm_lt_one
/-- info: 'TopComb.SemifreeDisks.BallAction.norm_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.norm_lt_one

#check TopComb.SemifreeDisks.BallAction.norm_eq_one
/-- info: 'TopComb.SemifreeDisks.BallAction.norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.norm_eq_one

#check TopComb.SemifreeDisks.BallAction.inner_spaceDeriv_pos
/-- info: 'TopComb.SemifreeDisks.BallAction.inner_spaceDeriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.inner_spaceDeriv_pos

#check TopComb.SemifreeDisks.BallAction.contDiff_integrand
/-- info: 'TopComb.SemifreeDisks.BallAction.contDiff_integrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.contDiff_integrand

#check TopComb.SemifreeDisks.BallAction.intervalIntegrable
/-- info: 'TopComb.SemifreeDisks.BallAction.intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.intervalIntegrable

#check TopComb.SemifreeDisks.BallAction.contDiff_inwardField
/-- info: 'TopComb.SemifreeDisks.BallAction.contDiff_inwardField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.contDiff_inwardField

#check TopComb.SemifreeDisks.BallAction.spaceDeriv_inwardField
/-- info: 'TopComb.SemifreeDisks.BallAction.spaceDeriv_inwardField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.spaceDeriv_inwardField

#check TopComb.SemifreeDisks.BallAction.inner_inwardField_neg
/-- info: 'TopComb.SemifreeDisks.BallAction.inner_inwardField_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.inner_inwardField_neg

#check TopComb.SemifreeDisks.BallAction.exists_inward_flow
/-- info: 'TopComb.SemifreeDisks.BallAction.exists_inward_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.BallAction.exists_inward_flow

/-! ## `BallExtension` -/

#check TopComb.SemifreeDisks.exists_local_extension_closedBall
/-- info: 'TopComb.SemifreeDisks.exists_local_extension_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_local_extension_closedBall

#check TopComb.SemifreeDisks.exists_contDiff_extension_closedBall
/-- info: 'TopComb.SemifreeDisks.exists_contDiff_extension_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_contDiff_extension_closedBall

/-! ## `ShrunkBall` -/

#check TopComb.SemifreeDisks.mem_openBall
/-- info: 'TopComb.SemifreeDisks.mem_openBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.mem_openBall

#check TopComb.SemifreeDisks.coe_toClosedBall
/-- info: 'TopComb.SemifreeDisks.coe_toClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.coe_toClosedBall

#check TopComb.SemifreeDisks.toClosedBall_coe
/-- info: 'TopComb.SemifreeDisks.toClosedBall_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.toClosedBall_coe

#check TopComb.SemifreeDisks.coe_toOpenBall
/-- info: 'TopComb.SemifreeDisks.coe_toOpenBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.coe_toOpenBall

#check TopComb.SemifreeDisks.toOpenBall_coe
/-- info: 'TopComb.SemifreeDisks.toOpenBall_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.toOpenBall_coe

#check TopComb.SemifreeDisks.contMDiffOn_toOpenBall
/-- info: 'TopComb.SemifreeDisks.contMDiffOn_toOpenBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.contMDiffOn_toOpenBall

#check TopComb.SemifreeDisks.contMDiffOn_toClosedBall
/-- info: 'TopComb.SemifreeDisks.contMDiffOn_toClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.contMDiffOn_toClosedBall

#check TopComb.SemifreeDisks.exists_ballAction
/-- info: 'TopComb.SemifreeDisks.exists_ballAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_ballAction

#check TopComb.SemifreeDisks.exists_shrunkBall
/-- info: 'TopComb.SemifreeDisks.exists_shrunkBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_shrunkBall

/-! ## `BallLinearization` -/

#check TopComb.SemifreeDisks.ShrunkBall.smooth_one
/-- info: 'TopComb.SemifreeDisks.ShrunkBall.smooth_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.ShrunkBall.smooth_one

#check TopComb.SemifreeDisks.ShrunkBall.smooth_neg_one
/-- info: 'TopComb.SemifreeDisks.ShrunkBall.smooth_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.ShrunkBall.smooth_neg_one

#check TopComb.SemifreeDisks.ShrunkBall.fixed_iff
/-- info: 'TopComb.SemifreeDisks.ShrunkBall.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.ShrunkBall.fixed_iff

#check TopComb.SemifreeDisks.ShrunkBall.fixedDisk
/-- info: 'TopComb.SemifreeDisks.ShrunkBall.fixedDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.ShrunkBall.fixedDisk

#check TopComb.SemifreeDisks.simplyConnectedSpace_sphere_of_three_le
/-- info: 'TopComb.SemifreeDisks.simplyConnectedSpace_sphere_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.simplyConnectedSpace_sphere_of_three_le

#check TopComb.SemifreeDisks.exists_orthogonal_ball
/-- info: 'TopComb.SemifreeDisks.exists_orthogonal_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orthogonal_ball

#check TopComb.SemifreeDisks.exists_orthogonal_ball_of_immersion
/-- info: 'TopComb.SemifreeDisks.exists_orthogonal_ball_of_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orthogonal_ball_of_immersion

#check TopComb.SemifreeDisks.exists_orthogonal_ball_of_isSmoothEmbedding
/-- info: 'TopComb.SemifreeDisks.exists_orthogonal_ball_of_isSmoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orthogonal_ball_of_isSmoothEmbedding

#check TopComb.SemifreeDisks.exists_orthogonal_ball_of_fixedPoint
/-- info: 'TopComb.SemifreeDisks.exists_orthogonal_ball_of_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.exists_orthogonal_ball_of_fixedPoint
