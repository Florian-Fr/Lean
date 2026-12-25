module

import TopComb.TransformationGroups.SemifreeSpheres.StraightChart
import TopComb.TransformationGroups.SemifreeSpheres.DiskExpansion
import TopComb.TransformationGroups.SemifreeSpheres.BallComplement
import TopComb.TransformationGroups.SemifreeSpheres.StandardRep
import TopComb.TransformationGroups.SemifreeSpheres.PunctureExpansion
import TopComb.TransformationGroups.SemifreeSpheres.TwoDisks
import TopComb.TransformationGroups.SemifreeSpheres.OrthogonalSphere
import TopComb.TransformationGroups.SemifreeSpheres.EmbeddedDisks
import TopComb.TransformationGroups.SemifreeSpheres.HomotopySpheres

/-! # Axiom audit of the library: semifree circle actions on homotopy spheres

Prints the statements on smooth semifree circle actions on homotopy spheres (Corollaries VI.9.2 and
VI.9.3 of Bredon's *Introduction to Compact Transformation Groups*) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/SemifreeSpheres.lean`. -/

/-! ## `StraightChart` -/

#check TopComb.SemifreeSpheres.coe_fixedProj
/-- info: 'TopComb.SemifreeSpheres.coe_fixedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.coe_fixedProj

#check TopComb.SemifreeSpheres.contDiff_fixedProj
/-- info: 'TopComb.SemifreeSpheres.contDiff_fixedProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiff_fixedProj

#check TopComb.SemifreeSpheres.fixedProj_add
/-- info: 'TopComb.SemifreeSpheres.fixedProj_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.fixedProj_add

#check TopComb.SemifreeSpheres.fixedProj_coe
/-- info: 'TopComb.SemifreeSpheres.fixedProj_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.fixedProj_coe

#check TopComb.SemifreeSpheres.extendNormal_apply
/-- info: 'TopComb.SemifreeSpheres.extendNormal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.extendNormal_apply

#check TopComb.SemifreeSpheres.extendNormal_symm
/-- info: 'TopComb.SemifreeSpheres.extendNormal_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.extendNormal_symm

#check TopComb.SemifreeSpheres.contDiffOn_extendNormal
/-- info: 'TopComb.SemifreeSpheres.contDiffOn_extendNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiffOn_extendNormal

#check TopComb.SemifreeSpheres.extendNormal_smul
/-- info: 'TopComb.SemifreeSpheres.extendNormal_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.extendNormal_smul

#check TopComb.SemifreeSpheres.exists_local_inverse
/-- info: 'TopComb.SemifreeSpheres.exists_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_local_inverse

#check TopComb.SemifreeDisks.IsOrthogonalChart.comp_immersion
/-- info: 'TopComb.SemifreeDisks.IsOrthogonalChart.comp_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeDisks.IsOrthogonalChart.comp_immersion

#check TopComb.SemifreeSpheres.FixedCell.contMDiffAt
/-- info: 'TopComb.SemifreeSpheres.FixedCell.contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.contMDiffAt

#check TopComb.SemifreeSpheres.FixedCell.exists_fixed_inverse
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_fixed_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_fixed_inverse

#check TopComb.SemifreeSpheres.FixedCell.exists_straight_chart
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_straight_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_straight_chart

/-! ## `DiskExpansion` -/

#check TopComb.SemifreeSpheres.FixedCell.exists_isEmbedding
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_isEmbedding

#check TopComb.SemifreeSpheres.FixedCell.exists_radial_field
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_radial_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_radial_field

#check TopComb.SemifreeSpheres.FixedCell.exists_expansion
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_expansion

#check TopComb.SemifreeSpheres.FixedCell.exists_linear_chart
/-- info: 'TopComb.SemifreeSpheres.FixedCell.exists_linear_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.FixedCell.exists_linear_chart

/-! ## `BallComplement` -/

#check TopComb.SemifreeSpheres.contDiff_levelFun
/-- info: 'TopComb.SemifreeSpheres.contDiff_levelFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiff_levelFun

#check TopComb.SemifreeSpheres.levelFun_of_le
/-- info: 'TopComb.SemifreeSpheres.levelFun_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.levelFun_of_le

#check TopComb.SemifreeSpheres.levelFun_of_ge
/-- info: 'TopComb.SemifreeSpheres.levelFun_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.levelFun_of_ge

#check TopComb.SemifreeSpheres.levelFun_le
/-- info: 'TopComb.SemifreeSpheres.levelFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.levelFun_le

#check TopComb.SemifreeSpheres.le_one_of_levelFun
/-- info: 'TopComb.SemifreeSpheres.le_one_of_levelFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.le_one_of_levelFun

#check TopComb.SemifreeSpheres.exists_linearBall
/-- info: 'TopComb.SemifreeSpheres.exists_linearBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_linearBall

#check TopComb.SemifreeSpheres.contractibleSpace_sphere_ne
/-- info: 'TopComb.SemifreeSpheres.contractibleSpace_sphere_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contractibleSpace_sphere_ne

#check TopComb.SemifreeSpheres.contractibleSpace_complement
/-- info: 'TopComb.SemifreeSpheres.contractibleSpace_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contractibleSpace_complement

#check TopComb.SemifreeSpheres.simplyConnectedSpace_unitSphere
/-- info: 'TopComb.SemifreeSpheres.simplyConnectedSpace_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.simplyConnectedSpace_unitSphere

#check TopComb.SemifreeSpheres.simplyConnectedSpace_level
/-- info: 'TopComb.SemifreeSpheres.simplyConnectedSpace_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.simplyConnectedSpace_level

#check TopComb.SemifreeSpheres.IsTwistedSphere.symm
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.symm

#check TopComb.SemifreeSpheres.IsTwistedSphere.eventually_mem
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.eventually_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.eventually_mem

#check TopComb.SemifreeSpheres.IsTwistedSphere.fixedDisk
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.fixedDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.fixedDisk

#check TopComb.SemifreeSpheres.IsTwistedSphere.exists_two_charts
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.exists_two_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.exists_two_charts

/-! ## `StandardRep` -/

#check TopComb.SemifreeSpheres.StandardRep.instFiniteDimensionalReal
/-- info: 'TopComb.SemifreeSpheres.StandardRep.instFiniteDimensionalReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.instFiniteDimensionalReal

#check TopComb.SemifreeSpheres.StandardRep.norm_sq
/-- info: 'TopComb.SemifreeSpheres.StandardRep.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.norm_sq

#check TopComb.SemifreeSpheres.StandardRep.finrank_eq
/-- info: 'TopComb.SemifreeSpheres.StandardRep.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.finrank_eq

#check TopComb.SemifreeSpheres.StandardRep.coords_smul
/-- info: 'TopComb.SemifreeSpheres.StandardRep.coords_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.coords_smul

#check TopComb.SemifreeSpheres.StandardRep.instSMulCommClassCircleReal
/-- info: 'TopComb.SemifreeSpheres.StandardRep.instSMulCommClassCircleReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.instSMulCommClassCircleReal

#check TopComb.SemifreeSpheres.StandardRep.instContinuousSMulCircle
/-- info: 'TopComb.SemifreeSpheres.StandardRep.instContinuousSMulCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.instContinuousSMulCircle

#check TopComb.SemifreeSpheres.StandardRep.norm_smul_eq
/-- info: 'TopComb.SemifreeSpheres.StandardRep.norm_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.norm_smul_eq

#check TopComb.SemifreeSpheres.StandardRep.mem_fixedSubspace_iff
/-- info: 'TopComb.SemifreeSpheres.StandardRep.mem_fixedSubspace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.mem_fixedSubspace_iff

#check TopComb.SemifreeSpheres.StandardRep.finrank_fixedSubspace
/-- info: 'TopComb.SemifreeSpheres.StandardRep.finrank_fixedSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.finrank_fixedSubspace

#check TopComb.SemifreeSpheres.circle_endo_eq
/-- info: 'TopComb.SemifreeSpheres.circle_endo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.circle_endo_eq

#check TopComb.SemifreeSpheres.exists_standard_coordinates
/-- info: 'TopComb.SemifreeSpheres.exists_standard_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_standard_coordinates

/-! ## `PunctureExpansion` -/

#check TopComb.SemifreeSpheres.radialFun_of_le
/-- info: 'TopComb.SemifreeSpheres.radialFun_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.radialFun_of_le

#check TopComb.SemifreeSpheres.radialFun_of_ge
/-- info: 'TopComb.SemifreeSpheres.radialFun_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.radialFun_of_ge

#check TopComb.SemifreeSpheres.contDiff_radialFun
/-- info: 'TopComb.SemifreeSpheres.contDiff_radialFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiff_radialFun

#check TopComb.SemifreeSpheres.deriv_radialFun_pos
/-- info: 'TopComb.SemifreeSpheres.deriv_radialFun_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.deriv_radialFun_pos

#check TopComb.SemifreeSpheres.radialHomeo_apply
/-- info: 'TopComb.SemifreeSpheres.radialHomeo_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.radialHomeo_apply

#check TopComb.SemifreeSpheres.contDiff_radialHomeo_symm
/-- info: 'TopComb.SemifreeSpheres.contDiff_radialHomeo_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiff_radialHomeo_symm

#check TopComb.SemifreeSpheres.strictMono_radialHomeo
/-- info: 'TopComb.SemifreeSpheres.strictMono_radialHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.strictMono_radialHomeo

#check TopComb.SemifreeSpheres.one_lt_radialHomeo
/-- info: 'TopComb.SemifreeSpheres.one_lt_radialHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.one_lt_radialHomeo

#check TopComb.SemifreeSpheres.contDiffAt_radialMap
/-- info: 'TopComb.SemifreeSpheres.contDiffAt_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.contDiffAt_radialMap

#check TopComb.SemifreeSpheres.norm_radialMap
/-- info: 'TopComb.SemifreeSpheres.norm_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.norm_radialMap

#check TopComb.SemifreeSpheres.radialMap_radialMap
/-- info: 'TopComb.SemifreeSpheres.radialMap_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.radialMap_radialMap

#check TopComb.SemifreeSpheres.radialMap_of_eq
/-- info: 'TopComb.SemifreeSpheres.radialMap_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.radialMap_of_eq

#check TopComb.SemifreeSpheres.chartRadialMap_of_mem
/-- info: 'TopComb.SemifreeSpheres.chartRadialMap_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.chartRadialMap_of_mem

#check TopComb.SemifreeSpheres.chartRadialMap_of_notMem
/-- info: 'TopComb.SemifreeSpheres.chartRadialMap_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.chartRadialMap_of_notMem

#check TopComb.SemifreeSpheres.chartRadialMap_spec
/-- info: 'TopComb.SemifreeSpheres.chartRadialMap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.chartRadialMap_spec

#check TopComb.SemifreeSpheres.exists_puncture_expansion
/-- info: 'TopComb.SemifreeSpheres.exists_puncture_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_puncture_expansion

/-! ## `TwoDisks` -/

#check TopComb.SemifreeSpheres.exists_inside_outside
/-- info: 'TopComb.SemifreeSpheres.exists_inside_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_inside_outside

#check TopComb.SemifreeSpheres.ComplementaryCharts.snd_of_fst
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.snd_of_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.snd_of_fst

#check TopComb.SemifreeSpheres.ComplementaryCharts.fst_of_snd
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.fst_of_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.fst_of_snd

#check TopComb.SemifreeSpheres.ComplementaryCharts.symm
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.symm

#check TopComb.SemifreeSpheres.ComplementaryCharts.cover
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.cover

#check TopComb.SemifreeSpheres.ComplementaryCharts.norm_change
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.norm_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.norm_change

#check TopComb.SemifreeSpheres.ComplementaryCharts.eq_iff
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.eq_iff

#check TopComb.SemifreeSpheres.ComplementaryCharts.gluing_smul
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.gluing_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.gluing_smul

#check TopComb.SemifreeSpheres.semifree_of_chart
/-- info: 'TopComb.SemifreeSpheres.semifree_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.semifree_of_chart

#check TopComb.SemifreeSpheres.isOrthogonalChart_trans
/-- info: 'TopComb.SemifreeSpheres.isOrthogonalChart_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.isOrthogonalChart_trans

#check TopComb.SemifreeSpheres.IsTwistedSphere.exists_standard_charts
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.exists_standard_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.exists_standard_charts

/-! ## `OrthogonalSphere` -/

#check TopComb.SemifreeSpheres.StandardRep.norm_sq_split
/-- info: 'TopComb.SemifreeSpheres.StandardRep.norm_sq_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.norm_sq_split

#check TopComb.SemifreeSpheres.StandardRep.split_smul
/-- info: 'TopComb.SemifreeSpheres.StandardRep.split_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.split_smul

#check TopComb.SemifreeSpheres.StandardRep.contDiff_split
/-- info: 'TopComb.SemifreeSpheres.StandardRep.contDiff_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.contDiff_split

#check TopComb.SemifreeSpheres.StandardRep.contDiff_split_symm
/-- info: 'TopComb.SemifreeSpheres.StandardRep.contDiff_split_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.contDiff_split_symm

#check TopComb.SemifreeSpheres.StandardRep.norm_stereoFun
/-- info: 'TopComb.SemifreeSpheres.StandardRep.norm_stereoFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.norm_stereoFun

#check TopComb.SemifreeSpheres.StandardRep.stereo_stereoInv
/-- info: 'TopComb.SemifreeSpheres.StandardRep.stereo_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.stereo_stereoInv

#check TopComb.SemifreeSpheres.StandardRep.split_ne_one
/-- info: 'TopComb.SemifreeSpheres.StandardRep.split_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.split_ne_one

#check TopComb.SemifreeSpheres.StandardRep.stereoInv_ne
/-- info: 'TopComb.SemifreeSpheres.StandardRep.stereoInv_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.stereoInv_ne

#check TopComb.SemifreeSpheres.StandardRep.stereoInv_stereo
/-- info: 'TopComb.SemifreeSpheres.StandardRep.stereoInv_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.stereoInv_stereo

#check TopComb.SemifreeSpheres.StandardRep.stereoInv_smul
/-- info: 'TopComb.SemifreeSpheres.StandardRep.stereoInv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.stereoInv_smul

#check TopComb.SemifreeSpheres.StandardRep.smul_pole
/-- info: 'TopComb.SemifreeSpheres.StandardRep.smul_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.smul_pole

#check TopComb.SemifreeSpheres.StandardRep.contMDiff_stereoInv
/-- info: 'TopComb.SemifreeSpheres.StandardRep.contMDiff_stereoInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.contMDiff_stereoInv

#check TopComb.SemifreeSpheres.StandardRep.contMDiffOn_stereo
/-- info: 'TopComb.SemifreeSpheres.StandardRep.contMDiffOn_stereo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.StandardRep.contMDiffOn_stereo

#check TopComb.SemifreeSpheres.exists_homeomorph_of_compl
/-- info: 'TopComb.SemifreeSpheres.exists_homeomorph_of_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_homeomorph_of_compl

#check TopComb.SemifreeSpheres.ComplementaryCharts.exists_puncture_diffeomorph
/-- info: 'TopComb.SemifreeSpheres.ComplementaryCharts.exists_puncture_diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.ComplementaryCharts.exists_puncture_diffeomorph

#check TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_sphere
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_sphere

/-! ## `EmbeddedDisks` -/

#check TopComb.SemifreeSpheres.exists_ball_extension
/-- info: 'TopComb.SemifreeSpheres.exists_ball_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_ball_extension

#check TopComb.SemifreeSpheres.exists_isTwistedSphere
/-- info: 'TopComb.SemifreeSpheres.exists_isTwistedSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.exists_isTwistedSphere

#check TopComb.SemifreeSpheres.isTwistedSphere_of_fixedPoints
/-- info: 'TopComb.SemifreeSpheres.isTwistedSphere_of_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.isTwistedSphere_of_fixedPoints

#check TopComb.SemifreeSpheres.isSmoothEmbedding_chart_symm
/-- info: 'TopComb.SemifreeSpheres.isSmoothEmbedding_chart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.isSmoothEmbedding_chart_symm

/-! ## `HomotopySpheres` -/

#check TopComb.SemifreeSpheres.IsTwistedSphere.exists_union_of_disks
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.exists_union_of_disks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.exists_union_of_disks

#check TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_orthogonal
/-- info: 'TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SemifreeSpheres.IsTwistedSphere.exists_homeomorph_orthogonal
