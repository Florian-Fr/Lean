module

import TopComb.TransformationGroups.HomotopySphereInvolutions.Basic
import TopComb.TransformationGroups.HomotopySphereInvolutions.Bridge
import TopComb.TransformationGroups.HomotopySphereInvolutions.Charts
import TopComb.TransformationGroups.HomotopySphereInvolutions.Collar
import TopComb.TransformationGroups.HomotopySphereInvolutions.ContractibleFilling
import TopComb.TransformationGroups.HomotopySphereInvolutions.Cylinder
import TopComb.TransformationGroups.HomotopySphereInvolutions.EndMaps
import TopComb.TransformationGroups.HomotopySphereInvolutions.Equivalence
import TopComb.TransformationGroups.HomotopySphereInvolutions.FixedSets
import TopComb.TransformationGroups.HomotopySphereInvolutions.Flattening
import TopComb.TransformationGroups.HomotopySphereInvolutions.FlowProduct
import TopComb.TransformationGroups.HomotopySphereInvolutions.Gluing
import TopComb.TransformationGroups.HomotopySphereInvolutions.Group
import TopComb.TransformationGroups.HomotopySphereInvolutions.InverseSum
import TopComb.TransformationGroups.HomotopySphereInvolutions.LEquivalence
import TopComb.TransformationGroups.HomotopySphereInvolutions.NeckMap
import TopComb.TransformationGroups.HomotopySphereInvolutions.OpenEnds
import TopComb.TransformationGroups.HomotopySphereInvolutions.OpenUnion
import TopComb.TransformationGroups.HomotopySphereInvolutions.PlaneMap
import TopComb.TransformationGroups.HomotopySphereInvolutions.PointRemoval
import TopComb.TransformationGroups.HomotopySphereInvolutions.ProductEnd
import TopComb.TransformationGroups.HomotopySphereInvolutions.ProductStrip
import TopComb.TransformationGroups.HomotopySphereInvolutions.Slab
import TopComb.TransformationGroups.HomotopySphereInvolutions.SphereClasses
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumAssociativity
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumCylinder
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumEnd
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumExistence
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumFixedPoints
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumLEquivalence
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumMaps
import TopComb.TransformationGroups.HomotopySphereInvolutions.SumTopology
import TopComb.TransformationGroups.HomotopySphereInvolutions.Tube
import TopComb.TransformationGroups.HomotopySphereInvolutions.TubeCalculus
import TopComb.TransformationGroups.HomotopySphereInvolutions.TubeEnds
import TopComb.TransformationGroups.HomotopySphereInvolutions.Unrolled
import TopComb.TransformationGroups.HomotopySphereInvolutions.UnrolledOrientation
import TopComb.TransformationGroups.HomotopySphereInvolutions.ZeroCriterion

/-! # Axiom audit of the library: groups of involutions of homotopy spheres

Prints the results of `TopComb/TransformationGroups/HomotopySphereInvolutions/` and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`): smooth involutions of closed manifolds, `L`-equivalence and connected sums of the
involutions of homotopy spheres of Section VI.8 of Bredon's *Introduction to Compact Transformation
Groups* (pp. 338-340).
Run with `lake env lean -DwarningAsError=true Audit/HomotopySphereInvolutions.lean`. -/

#check TopComb.SmoothInvolution.Equivalent
/-- info: 'TopComb.SmoothInvolution.Equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent

#check TopComb.SmoothInvolution.neg
/-- info: 'TopComb.SmoothInvolution.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.neg

#check TopComb.SmoothInvolution.IsConnectedSum
/-- info: 'TopComb.SmoothInvolution.IsConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsConnectedSum

#check TopComb.SmoothInvolution.heightDeriv
/-- info: 'TopComb.SmoothInvolution.heightDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv

#check TopComb.SmoothInvolution.IsCylinderEnd
/-- info: 'TopComb.SmoothInvolution.IsCylinderEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsCylinderEnd

#check TopComb.SmoothInvolution.LEquivalent
/-- info: 'TopComb.SmoothInvolution.LEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent

#check TopComb.SphereInvolution.toSmoothInvolution
/-- info: 'TopComb.SphereInvolution.toSmoothInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.toSmoothInvolution

#check TopComb.HomotopySphereInvolution.LEquivalent
/-- info: 'TopComb.HomotopySphereInvolution.LEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.LEquivalent

#check TopComb.HomotopySphereInvolution.IsConnectedSum
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum

#check TopComb.HomotopySphereInvolution.neg
/-- info: 'TopComb.HomotopySphereInvolution.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.neg

#check TopComb.SphereInvolution.toHomotopySphereInvolution
/-- info: 'TopComb.SphereInvolution.toHomotopySphereInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.toHomotopySphereInvolution

#check TopComb.SphereInvolution.lEquivalent_toHomotopySphereInvolution
/-- info: 'TopComb.SphereInvolution.lEquivalent_toHomotopySphereInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.lEquivalent_toHomotopySphereInvolution

#check TopComb.exists_modification_without_critical_points
/-- info: 'TopComb.exists_modification_without_critical_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_modification_without_critical_points

#check TopComb.deriv_nonneg_of_lt_imp_le
/-- info: 'TopComb.deriv_nonneg_of_lt_imp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deriv_nonneg_of_lt_imp_le

#check TopComb.exists_curve_hasDerivAt
/-- info: 'TopComb.exists_curve_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_curve_hasDerivAt

#check TopComb.mvfderiv_pos_of_lt_imp_le
/-- info: 'TopComb.mvfderiv_pos_of_lt_imp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mvfderiv_pos_of_lt_imp_le

#check TopComb.SmoothInvolution.IsLevel.congr_fun
/-- info: 'TopComb.SmoothInvolution.IsLevel.congr_fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsLevel.congr_fun

#check TopComb.SmoothInvolution.lEquivalent_of_strip
/-- info: 'TopComb.SmoothInvolution.lEquivalent_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_of_strip

#check TopComb.SmoothInvolution.lEquivalent_of_isHomotopyEquivInclusion
/-- info: 'TopComb.SmoothInvolution.lEquivalent_of_isHomotopyEquivInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_of_isHomotopyEquivInclusion

#check TopComb.SmoothInvolution.isPositiveChart_of_point
/-- info: 'TopComb.SmoothInvolution.isPositiveChart_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isPositiveChart_of_point

#check TopComb.SmoothInvolution.IsPositiveChart.comp
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp

#check TopComb.SmoothInvolution.IsPositiveChart.comp_ballParam
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp_ballParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp_ballParam

#check TopComb.SmoothInvolution.exists_isPositiveChart
/-- info: 'TopComb.SmoothInvolution.exists_isPositiveChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isPositiveChart

#check TopComb.SmoothInvolution.IsPositiveChart.contMDiff
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.contMDiff

#check TopComb.SmoothInvolution.IsPositiveChart.isOpenEmbedding
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.isOpenEmbedding

#check TopComb.SmoothInvolution.exists_diffeomorph_insert
/-- info: 'TopComb.SmoothInvolution.exists_diffeomorph_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_diffeomorph_insert

#check TopComb.SmoothInvolution.exists_notMem_image
/-- info: 'TopComb.SmoothInvolution.exists_notMem_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_notMem_image

#check TopComb.SmoothInvolution.positive_of_eventuallyEq_id
/-- info: 'TopComb.SmoothInvolution.positive_of_eventuallyEq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.positive_of_eventuallyEq_id

#check TopComb.SmoothInvolution.exists_isEquivalence_insert
/-- info: 'TopComb.SmoothInvolution.exists_isEquivalence_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEquivalence_insert

#check TopComb.SmoothInvolution.exists_isEquivalence_smul
/-- info: 'TopComb.SmoothInvolution.exists_isEquivalence_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEquivalence_smul

#check TopComb.SmoothInvolution.exists_isEquivalence_chart
/-- info: 'TopComb.SmoothInvolution.exists_isEquivalence_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEquivalence_chart

#check TopComb.exists_cylinderCollar
/-- info: 'TopComb.exists_cylinderCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cylinderCollar

#check TopComb.splitFirstCoord
/-- info: 'TopComb.splitFirstCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splitFirstCoord

#check TopComb.tailVec_linInvolution
/-- info: 'TopComb.tailVec_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tailVec_linInvolution

#check TopComb.linInvolution_apply_zero
/-- info: 'TopComb.linInvolution_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linInvolution_apply_zero

#check TopComb.SmoothInvolution.equivalent_linear_of_apply
/-- info: 'TopComb.SmoothInvolution.equivalent_linear_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.equivalent_linear_of_apply

#check TopComb.SmoothInvolution.image_eq_preimage_val
/-- info: 'TopComb.SmoothInvolution.image_eq_preimage_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.image_eq_preimage_val

#check TopComb.SmoothInvolution.lEquivalent_linear_of_chart
/-- info: 'TopComb.SmoothInvolution.lEquivalent_linear_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_linear_of_chart

#check TopComb.SmoothInvolution.lEquivalent_linear_of_end
/-- info: 'TopComb.SmoothInvolution.lEquivalent_linear_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_linear_of_end

#check TopComb.SmoothInvolution.Cylinder.refl
/-- info: 'TopComb.SmoothInvolution.Cylinder.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.refl

#check TopComb.SmoothInvolution.Cylinder.pos_lo_iff
/-- info: 'TopComb.SmoothInvolution.Cylinder.pos_lo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.pos_lo_iff

#check TopComb.SmoothInvolution.Cylinder.pos_hi_iff
/-- info: 'TopComb.SmoothInvolution.Cylinder.pos_hi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.pos_hi_iff

#check TopComb.SmoothInvolution.Cylinder.transport
/-- info: 'TopComb.SmoothInvolution.Cylinder.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.transport

#check TopComb.SmoothInvolution.Cylinder.symm
/-- info: 'TopComb.SmoothInvolution.Cylinder.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.symm

#check TopComb.SmoothInvolution.Cylinder.stack
/-- info: 'TopComb.SmoothInvolution.Cylinder.stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.stack

#check TopComb.SmoothInvolution.CylEquivalent
/-- info: 'TopComb.SmoothInvolution.CylEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.CylEquivalent

#check TopComb.SmoothInvolution.Equivalent.cylEquivalent
/-- info: 'TopComb.SmoothInvolution.Equivalent.cylEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.cylEquivalent

#check TopComb.SmoothInvolution.CylEquivalent.symm
/-- info: 'TopComb.SmoothInvolution.CylEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.CylEquivalent.symm

#check TopComb.SmoothInvolution.CylEquivalent.trans
/-- info: 'TopComb.SmoothInvolution.CylEquivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.CylEquivalent.trans

#check TopComb.sameSide_flipFrame_consFrame
/-- info: 'TopComb.sameSide_flipFrame_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sameSide_flipFrame_consFrame

#check TopComb.FixedOrientation.prodLine_reverse
/-- info: 'TopComb.FixedOrientation.prodLine_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.prodLine_reverse

#check TopComb.SmoothInvolution.isEnd_of_preserves
/-- info: 'TopComb.SmoothInvolution.isEnd_of_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isEnd_of_preserves

#check TopComb.SmoothInvolution.exists_isEnd
/-- info: 'TopComb.SmoothInvolution.exists_isEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEnd

#check TopComb.SmoothInvolution.exists_isEnd_orientation
/-- info: 'TopComb.SmoothInvolution.exists_isEnd_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEnd_orientation

#check TopComb.SmoothInvolution.IsEnd.shift
/-- info: 'TopComb.SmoothInvolution.IsEnd.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.shift

#check TopComb.SmoothInvolution.IsEnd.exists_restrict
/-- info: 'TopComb.SmoothInvolution.IsEnd.exists_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.exists_restrict

#check TopComb.SmoothInvolution.mdifferentiable
/-- info: 'TopComb.SmoothInvolution.mdifferentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mdifferentiable

#check TopComb.SmoothInvolution.IsEquivalence.refl
/-- info: 'TopComb.SmoothInvolution.IsEquivalence.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEquivalence.refl

#check TopComb.SmoothInvolution.IsEquivalence.symm
/-- info: 'TopComb.SmoothInvolution.IsEquivalence.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEquivalence.symm

#check TopComb.SmoothInvolution.IsEquivalence.trans
/-- info: 'TopComb.SmoothInvolution.IsEquivalence.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEquivalence.trans

#check TopComb.SmoothInvolution.Equivalent.refl
/-- info: 'TopComb.SmoothInvolution.Equivalent.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.refl

#check TopComb.SmoothInvolution.Equivalent.symm
/-- info: 'TopComb.SmoothInvolution.Equivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.symm

#check TopComb.SmoothInvolution.Equivalent.trans
/-- info: 'TopComb.SmoothInvolution.Equivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.trans

#check TopComb.SmoothInvolution.isEquivalence_of_point
/-- info: 'TopComb.SmoothInvolution.isEquivalence_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isEquivalence_of_point

#check TopComb.SmoothInvolution.IsPositiveChart.comp_isEquivalence
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp_isEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp_isEquivalence

#check TopComb.SmoothInvolution.Equivalent.neg
/-- info: 'TopComb.SmoothInvolution.Equivalent.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.neg

#check TopComb.SmoothInvolution.conj
/-- info: 'TopComb.SmoothInvolution.conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.conj

#check TopComb.SmoothInvolution.isEquivalence_conj
/-- info: 'TopComb.SmoothInvolution.isEquivalence_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isEquivalence_conj

#check TopComb.SmoothInvolution.idObject
/-- info: 'TopComb.SmoothInvolution.idObject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.idObject

#check TopComb.SmoothInvolution.IsPositiveChart.isLocallyEuclideanAt
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.isLocallyEuclideanAt

#check TopComb.SmoothInvolution.isModCohomologySphere_fixed
/-- info: 'TopComb.SmoothInvolution.isModCohomologySphere_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isModCohomologySphere_fixed

#check TopComb.SmoothInvolution.isPreconnected_fixed
/-- info: 'TopComb.SmoothInvolution.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isPreconnected_fixed

#check TopComb.SmoothInvolution.Cylinder.exists_slab
/-- info: 'TopComb.SmoothInvolution.Cylinder.exists_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.exists_slab

#check TopComb.SmoothInvolution.isPreconnected_fixed_of_ends
/-- info: 'TopComb.SmoothInvolution.isPreconnected_fixed_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isPreconnected_fixed_of_ends

#check TopComb.SmoothInvolution.Cylinder.isPreconnected_fixed
/-- info: 'TopComb.SmoothInvolution.Cylinder.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.isPreconnected_fixed

#check TopComb.isModCohomologySphere_of_homotopySphere
/-- info: 'TopComb.isModCohomologySphere_of_homotopySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModCohomologySphere_of_homotopySphere

#check TopComb.HomotopySphereInvolution.isModCohomologySphere
/-- info: 'TopComb.HomotopySphereInvolution.isModCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.isModCohomologySphere

#check TopComb.HomotopySphereInvolution.isPreconnected_fixed
/-- info: 'TopComb.HomotopySphereInvolution.isPreconnected_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.isPreconnected_fixed

#check TopComb.HomotopySphereInvolution.preconnectedSpace
/-- info: 'TopComb.HomotopySphereInvolution.preconnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.preconnectedSpace

#check TopComb.SmoothInvolution.snd_pos_of_involutive
/-- info: 'TopComb.SmoothInvolution.snd_pos_of_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.snd_pos_of_involutive

#check TopComb.SmoothInvolution.exists_flattening_end
/-- info: 'TopComb.SmoothInvolution.exists_flattening_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_flattening_end

#check TopComb.SmoothInvolution.reflectC
/-- info: 'TopComb.SmoothInvolution.reflectC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.reflectC

#check TopComb.SmoothInvolution.contMDiff_reflectC
/-- info: 'TopComb.SmoothInvolution.contMDiff_reflectC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.contMDiff_reflectC

#check TopComb.SmoothInvolution.reflectC_reflectC
/-- info: 'TopComb.SmoothInvolution.reflectC_reflectC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.reflectC_reflectC

#check TopComb.SmoothInvolution.exists_flattening
/-- info: 'TopComb.SmoothInvolution.exists_flattening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_flattening

#check TopComb.exists_product_strip
/-- info: 'TopComb.exists_product_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_product_strip

#check TopComb.GlueRel
/-- info: 'TopComb.GlueRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlueRel

#check TopComb.GluedSpace
/-- info: 'TopComb.GluedSpace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace

#check TopComb.GluedSpace.mk
/-- info: 'TopComb.GluedSpace.mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.mk

#check TopComb.GluedSpace.mk_glue
/-- info: 'TopComb.GluedSpace.mk_glue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.mk_glue

#check TopComb.GluedSpace.mk_eq_iff
/-- info: 'TopComb.GluedSpace.mk_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.mk_eq_iff

#check TopComb.GluedSpace.isOpenQuotientMap_mk
/-- info: 'TopComb.GluedSpace.isOpenQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.isOpenQuotientMap_mk

#check TopComb.GluedSpace.isOpenEmbedding_inl
/-- info: 'TopComb.GluedSpace.isOpenEmbedding_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.isOpenEmbedding_inl

#check TopComb.GluedSpace.isOpenEmbedding_inr
/-- info: 'TopComb.GluedSpace.isOpenEmbedding_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.isOpenEmbedding_inr

#check TopComb.GluedSpace.isLocalHomeomorph_mk
/-- info: 'TopComb.GluedSpace.isLocalHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.isLocalHomeomorph_mk

#check TopComb.GluedSpace.t2Space
/-- info: 'TopComb.GluedSpace.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.t2Space

#check TopComb.GluedSpace.exists_transition
/-- info: 'TopComb.GluedSpace.exists_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.exists_transition

#check TopComb.GluedSpace.exists_deck
/-- info: 'TopComb.GluedSpace.exists_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.exists_deck

#check TopComb.GluedSpace.exists_manifold
/-- info: 'TopComb.GluedSpace.exists_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluedSpace.exists_manifold

#check TopComb.contMDiffAt_of_comp
/-- info: 'TopComb.contMDiffAt_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_of_comp

#check TopComb.exists_extend_opens
/-- info: 'TopComb.exists_extend_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extend_opens

#check TopComb.exists_gluing
/-- info: 'TopComb.exists_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gluing

#check TopComb.exists_of_mem_closure_of_isCompact
/-- info: 'TopComb.exists_of_mem_closure_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_mem_closure_of_isCompact

#check TopComb.IsGluing.exists_map
/-- info: 'TopComb.IsGluing.exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGluing.exists_map

#check TopComb.IsGluing.contMDiff
/-- info: 'TopComb.IsGluing.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGluing.contMDiff

#check TopComb.FixedOrientation.exists_of_cover
/-- info: 'TopComb.FixedOrientation.exists_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.exists_of_cover

#check TopComb.HomotopySphereInvolution.simplyConnectedSpace
/-- info: 'TopComb.HomotopySphereInvolution.simplyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.simplyConnectedSpace

#check TopComb.HomotopySphereInvolution.LEquivalent.refl
/-- info: 'TopComb.HomotopySphereInvolution.LEquivalent.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.LEquivalent.refl

#check TopComb.HomotopySphereInvolution.LEquivalent.symm
/-- info: 'TopComb.HomotopySphereInvolution.LEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.LEquivalent.symm

#check TopComb.HomotopySphereInvolution.LEquivalent.trans
/-- info: 'TopComb.HomotopySphereInvolution.LEquivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.LEquivalent.trans

#check TopComb.HomotopySphereInvolution.exists_isPositiveChart
/-- info: 'TopComb.HomotopySphereInvolution.exists_isPositiveChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_isPositiveChart

#check TopComb.HomotopySphereInvolution.exists_isConnectedSum
/-- info: 'TopComb.HomotopySphereInvolution.exists_isConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_isConnectedSum

#check TopComb.HomotopySphereInvolution.IsConnectedSum.symm
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.symm

#check TopComb.HomotopySphereInvolution.IsConnectedSum.equivalent
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.equivalent

#check TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_left
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_left

#check TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent

#check TopComb.HomotopySphereInvolution.IsConnectedSum.assoc
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.assoc

#check TopComb.HomotopySphereInvolution.linear
/-- info: 'TopComb.HomotopySphereInvolution.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.linear

#check TopComb.HomotopySphereInvolution.isConnectedSum_linear
/-- info: 'TopComb.HomotopySphereInvolution.isConnectedSum_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.isConnectedSum_linear

#check TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_linear
/-- info: 'TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent_linear

#check TopComb.HomotopySphereInvolution.lSetoid
/-- info: 'TopComb.HomotopySphereInvolution.lSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.lSetoid

#check TopComb.HomotopySphereInvolution.Theta
/-- info: 'TopComb.HomotopySphereInvolution.Theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta

#check TopComb.HomotopySphereInvolution.Theta.mk
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_mk
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_mk

#check TopComb.HomotopySphereInvolution.Theta.mk_surjective
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_surjective

#check TopComb.HomotopySphereInvolution.Theta.addCommGroup
/-- info: 'TopComb.HomotopySphereInvolution.Theta.addCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.addCommGroup

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_add
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_add

#check TopComb.HomotopySphereInvolution.Theta.mk_neg
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_neg

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_exists_involution
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_exists_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_exists_involution

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_nsmul
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_nsmul

#check TopComb.HomotopySphereInvolution.Theta.nsmul_mk_eq_zero_iff
/-- info: 'TopComb.HomotopySphereInvolution.Theta.nsmul_mk_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.nsmul_mk_eq_zero_iff

#check TopComb.isClosed_image_of_escape
/-- info: 'TopComb.isClosed_image_of_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_image_of_escape

#check TopComb.SmoothInvolution.IsPositiveChart.comp_reflectFirst
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp_reflectFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp_reflectFirst

#check TopComb.SmoothInvolution.IsSumAlong.lEquivalent_linear
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.lEquivalent_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.lEquivalent_linear

#check TopComb.SmoothInvolution.Flattening.lift_of_nonpos
/-- info: 'TopComb.SmoothInvolution.Flattening.lift_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift_of_nonpos

#check TopComb.SmoothInvolution.Flattening.lift_of_one_le
/-- info: 'TopComb.SmoothInvolution.Flattening.lift_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift_of_one_le

#check TopComb.SmoothInvolution.Flattening.fixedOrientation
/-- info: 'TopComb.SmoothInvolution.Flattening.fixedOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.fixedOrientation

#check TopComb.SmoothInvolution.Flattening.cylinder
/-- info: 'TopComb.SmoothInvolution.Flattening.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.cylinder

#check TopComb.SmoothInvolution.orientation_eq_of_fits
/-- info: 'TopComb.SmoothInvolution.orientation_eq_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.orientation_eq_of_fits

#check TopComb.SmoothInvolution.exists_positive_map
/-- info: 'TopComb.SmoothInvolution.exists_positive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_positive_map

#check TopComb.SmoothInvolution.apply_conj_of_end
/-- info: 'TopComb.SmoothInvolution.apply_conj_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.apply_conj_of_end

#check TopComb.SmoothInvolution.LEquivalent.cylEquivalent
/-- info: 'TopComb.SmoothInvolution.LEquivalent.cylEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.cylEquivalent

#check TopComb.neckMap
/-- info: 'TopComb.neckMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap

#check TopComb.neckMap_apply
/-- info: 'TopComb.neckMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap_apply

#check TopComb.neckMap_of_notMem
/-- info: 'TopComb.neckMap_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap_of_notMem

#check TopComb.fst_neckMap_mem_range
/-- info: 'TopComb.fst_neckMap_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fst_neckMap_mem_range

#check TopComb.fst_neckMap_ne
/-- info: 'TopComb.fst_neckMap_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fst_neckMap_ne

#check TopComb.neckMap_injOn
/-- info: 'TopComb.neckMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap_injOn

#check TopComb.neckMap_eq_mirror
/-- info: 'TopComb.neckMap_eq_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap_eq_mirror

#check TopComb.neckMap_comm
/-- info: 'TopComb.neckMap_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neckMap_comm

#check TopComb.exists_neckMap_eq
/-- info: 'TopComb.exists_neckMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_neckMap_eq

#check TopComb.exists_neckMap_bound
/-- info: 'TopComb.exists_neckMap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_neckMap_bound

#check TopComb.isLocalDiffeomorphAt_neckMap
/-- info: 'TopComb.isLocalDiffeomorphAt_neckMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_neckMap

#check TopComb.map_nhds_of_isLocalDiffeomorphAt
/-- info: 'TopComb.map_nhds_of_isLocalDiffeomorphAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_nhds_of_isLocalDiffeomorphAt

#check TopComb.exists_contMDiff_extension_zero
/-- info: 'TopComb.exists_contMDiff_extension_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiff_extension_zero

#check TopComb.SmoothInvolution.IsEnd.mono
/-- info: 'TopComb.SmoothInvolution.IsEnd.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.mono

#check TopComb.SmoothInvolution.IsEnd.isOpen_image
/-- info: 'TopComb.SmoothInvolution.IsEnd.isOpen_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.isOpen_image

#check TopComb.SmoothInvolution.IsEnd.continuous_level
/-- info: 'TopComb.SmoothInvolution.IsEnd.continuous_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.continuous_level

#check TopComb.SmoothInvolution.IsEnd.injective_level
/-- info: 'TopComb.SmoothInvolution.IsEnd.injective_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.injective_level

#check TopComb.SmoothInvolution.IsEnd.isLevel
/-- info: 'TopComb.SmoothInvolution.IsEnd.isLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.isLevel

#check TopComb.SmoothInvolution.IsEnd.nonempty_homeomorph_level
/-- info: 'TopComb.SmoothInvolution.IsEnd.nonempty_homeomorph_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.nonempty_homeomorph_level

#check TopComb.SmoothInvolution.IsEnd.not_isCriticalPointAt
/-- info: 'TopComb.SmoothInvolution.IsEnd.not_isCriticalPointAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.not_isCriticalPointAt

#check TopComb.SmoothInvolution.IsEnd.continuousAt_family
/-- info: 'TopComb.SmoothInvolution.IsEnd.continuousAt_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.continuousAt_family

#check TopComb.SmoothInvolution.IsEnd.continuousAt_push
/-- info: 'TopComb.SmoothInvolution.IsEnd.continuousAt_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEnd.continuousAt_push

#check TopComb.SmoothInvolution.exists_height
/-- info: 'TopComb.SmoothInvolution.exists_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_height

#check TopComb.SmoothInvolution.isHomotopyEquivInclusion_of_ends
/-- info: 'TopComb.SmoothInvolution.isHomotopyEquivInclusion_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isHomotopyEquivInclusion_of_ends

#check TopComb.SmoothInvolution.isHomotopyEquivInclusion_level
/-- info: 'TopComb.SmoothInvolution.isHomotopyEquivInclusion_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isHomotopyEquivInclusion_level

#check TopComb.SmoothInvolution.lEquivalent_of_ends
/-- info: 'TopComb.SmoothInvolution.lEquivalent_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_of_ends

#check TopComb.simplyConnectedSpace_of_openEmbeddings
/-- info: 'TopComb.simplyConnectedSpace_of_openEmbeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_of_openEmbeddings

#check TopComb.relHomologyVanishes_range
/-- info: 'TopComb.relHomologyVanishes_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relHomologyVanishes_range

#check TopComb.relHomologyVanishes_of_openEmbeddings
/-- info: 'TopComb.relHomologyVanishes_of_openEmbeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relHomologyVanishes_of_openEmbeddings

#check TopComb.relHomologyVanishes_prod_line
/-- info: 'TopComb.relHomologyVanishes_prod_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relHomologyVanishes_prod_line

#check TopComb.axisLine
/-- info: 'TopComb.axisLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.axisLine

#check TopComb.isOpenEmbedding_punctured
/-- info: 'TopComb.isOpenEmbedding_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_punctured

#check TopComb.range_punctured
/-- info: 'TopComb.range_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_punctured

#check TopComb.simplyConnectedSpace_compl_line
/-- info: 'TopComb.simplyConnectedSpace_compl_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_compl_line

#check TopComb.relHomologyVanishes_compl_line
/-- info: 'TopComb.relHomologyVanishes_compl_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relHomologyVanishes_compl_line

#check TopComb.oddStep
/-- info: 'TopComb.oddStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep

#check TopComb.contDiff_oddStep
/-- info: 'TopComb.contDiff_oddStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_oddStep

#check TopComb.oddStep_neg
/-- info: 'TopComb.oddStep_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_neg

#check TopComb.oddStep_zero
/-- info: 'TopComb.oddStep_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_zero

#check TopComb.oddStep_of_one_le
/-- info: 'TopComb.oddStep_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_of_one_le

#check TopComb.monotone_oddStep
/-- info: 'TopComb.monotone_oddStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotone_oddStep

#check TopComb.oddStep_le_one
/-- info: 'TopComb.oddStep_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_le_one

#check TopComb.neg_one_le_oddStep
/-- info: 'TopComb.neg_one_le_oddStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neg_one_le_oddStep

#check TopComb.oddStep_nonneg
/-- info: 'TopComb.oddStep_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_nonneg

#check TopComb.hasDerivAt_oddStep
/-- info: 'TopComb.hasDerivAt_oddStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_oddStep

#check TopComb.oddStep_pos
/-- info: 'TopComb.oddStep_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_pos

#check TopComb.oddStep_eq_zero_iff
/-- info: 'TopComb.oddStep_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddStep_eq_zero_iff

#check TopComb.foldPlane
/-- info: 'TopComb.foldPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane

#check TopComb.foldPlane_neg
/-- info: 'TopComb.foldPlane_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane_neg

#check TopComb.foldPlane_of_one_le
/-- info: 'TopComb.foldPlane_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane_of_one_le

#check TopComb.contDiff_foldPlane
/-- info: 'TopComb.contDiff_foldPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_foldPlane

#check TopComb.isLocalDiffeomorphAt_foldPlane
/-- info: 'TopComb.isLocalDiffeomorphAt_foldPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorphAt_foldPlane

#check TopComb.foldPlane_eq_aux
/-- info: 'TopComb.foldPlane_eq_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane_eq_aux

#check TopComb.foldPlane_eq_of_nonneg
/-- info: 'TopComb.foldPlane_eq_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane_eq_of_nonneg

#check TopComb.foldPlane_injOn
/-- info: 'TopComb.foldPlane_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.foldPlane_injOn

#check TopComb.exists_foldPlane_eq_of_pos
/-- info: 'TopComb.exists_foldPlane_eq_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_foldPlane_eq_of_pos

#check TopComb.exists_foldPlane_eq
/-- info: 'TopComb.exists_foldPlane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_foldPlane_eq

#check TopComb.exists_foldPlane_bound
/-- info: 'TopComb.exists_foldPlane_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_foldPlane_bound

#check TopComb.simplyConnectedSpace_compl_point
/-- info: 'TopComb.simplyConnectedSpace_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_compl_point

#check TopComb.relHomologyVanishes_compl_point
/-- info: 'TopComb.relHomologyVanishes_compl_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relHomologyVanishes_compl_point

#check TopComb.mvfderiv_of_product
/-- info: 'TopComb.mvfderiv_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mvfderiv_of_product

#check TopComb.FixedOrientation.positive_cons_of_product
/-- info: 'TopComb.FixedOrientation.positive_cons_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.positive_cons_of_product

#check TopComb.SmoothInvolution.isLevel_of_product
/-- info: 'TopComb.SmoothInvolution.isLevel_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isLevel_of_product

#check TopComb.SmoothInvolution.mfderiv_prodMap_consFrame
/-- info: 'TopComb.SmoothInvolution.mfderiv_prodMap_consFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mfderiv_prodMap_consFrame

#check TopComb.SmoothInvolution.Cylinder.isLevel
/-- info: 'TopComb.SmoothInvolution.Cylinder.isLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.isLevel

#check TopComb.SmoothInvolution.CylEquivalent.lEquivalent
/-- info: 'TopComb.SmoothInvolution.CylEquivalent.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.CylEquivalent.lEquivalent

#check TopComb.SmoothInvolution.Equivalent.lEquivalent
/-- info: 'TopComb.SmoothInvolution.Equivalent.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Equivalent.lEquivalent

#check TopComb.SmoothInvolution.LEquivalent.refl
/-- info: 'TopComb.SmoothInvolution.LEquivalent.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.refl

#check TopComb.SmoothInvolution.LEquivalent.symm
/-- info: 'TopComb.SmoothInvolution.LEquivalent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.symm

#check TopComb.SmoothInvolution.LEquivalent.trans
/-- info: 'TopComb.SmoothInvolution.LEquivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.trans

#check TopComb.SmoothInvolution.IsLevel.apply_mem
/-- info: 'TopComb.SmoothInvolution.IsLevel.apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsLevel.apply_mem

#check TopComb.FixedOrientation.restrictStrip
/-- info: 'TopComb.FixedOrientation.restrictStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.restrictStrip

#check TopComb.SmoothInvolution.isCylinderEnd_of_isLevel
/-- info: 'TopComb.SmoothInvolution.isCylinderEnd_of_isLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isCylinderEnd_of_isLevel

#check TopComb.SmoothInvolution.lEquivalent_of_product
/-- info: 'TopComb.SmoothInvolution.lEquivalent_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_of_product

#check TopComb.SmoothInvolution.cylSlab
/-- info: 'TopComb.SmoothInvolution.cylSlab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.cylSlab

#check TopComb.SmoothInvolution.slab_zero
/-- info: 'TopComb.SmoothInvolution.slab_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.slab_zero

#check TopComb.SmoothInvolution.slab_one
/-- info: 'TopComb.SmoothInvolution.slab_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.slab_one

#check TopComb.SmoothInvolution.injective_slab
/-- info: 'TopComb.SmoothInvolution.injective_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.injective_slab

#check TopComb.SmoothInvolution.contMDiff_slab
/-- info: 'TopComb.SmoothInvolution.contMDiff_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.contMDiff_slab

#check TopComb.SmoothInvolution.mfderiv_slab
/-- info: 'TopComb.SmoothInvolution.mfderiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mfderiv_slab

#check TopComb.SmoothInvolution.tangentOne
/-- info: 'TopComb.SmoothInvolution.tangentOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.tangentOne

#check TopComb.SmoothInvolution.liftVec
/-- info: 'TopComb.SmoothInvolution.liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.liftVec

#check TopComb.SmoothInvolution.heightDeriv_liftVec
/-- info: 'TopComb.SmoothInvolution.heightDeriv_liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv_liftVec

#check TopComb.SmoothInvolution.continuous_one_Icc
/-- info: 'TopComb.SmoothInvolution.continuous_one_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.continuous_one_Icc

#check TopComb.SmoothInvolution.continuousAt_liftVec
/-- info: 'TopComb.SmoothInvolution.continuousAt_liftVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.continuousAt_liftVec

#check TopComb.SmoothInvolution.injective_mfderiv_slab
/-- info: 'TopComb.SmoothInvolution.injective_mfderiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.injective_mfderiv_slab

#check TopComb.SmoothInvolution.exists_equiv_slab
/-- info: 'TopComb.SmoothInvolution.exists_equiv_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_equiv_slab

#check TopComb.SmoothInvolution.orientsNear_slab
/-- info: 'TopComb.SmoothInvolution.orientsNear_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.orientsNear_slab

#check TopComb.SphereInvolution.isConnectedSum_toHomotopySphereInvolution
/-- info: 'TopComb.SphereInvolution.isConnectedSum_toHomotopySphereInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereInvolution.isConnectedSum_toHomotopySphereInvolution

#check TopComb.HomotopySphereInvolution.Theta.ofPhi
/-- info: 'TopComb.HomotopySphereInvolution.Theta.ofPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.ofPhi

#check TopComb.HomotopySphereInvolution.Theta.ofPhi_mk
/-- info: 'TopComb.HomotopySphereInvolution.Theta.ofPhi_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.ofPhi_mk

#check TopComb.HomotopySphereInvolution.Theta.ofPhi_injective
/-- info: 'TopComb.HomotopySphereInvolution.Theta.ofPhi_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.ofPhi_injective

#check TopComb.HomotopySphereInvolution.Theta.mem_range_ofPhi
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mem_range_ofPhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mem_range_ofPhi

#check TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_extendsOverDisc
/-- info: 'TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_extendsOverDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_extendsOverDisc

#check TopComb.SmoothInvolution.IsPositiveChart.object
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.object

#check TopComb.SmoothInvolution.IsPositiveChart.isEmbeddingOn
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.isEmbeddingOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.isEmbeddingOn

#check TopComb.SmoothInvolution.IsPositiveChart.comp_isEmbeddingOn
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.comp_isEmbeddingOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.comp_isEmbeddingOn

#check TopComb.SmoothInvolution.IsPositiveChart.exists_disjoint
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.exists_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.exists_disjoint

#check TopComb.SmoothInvolution.IsSumAlong.congr_left
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.congr_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.congr_left

#check TopComb.SmoothInvolution.IsSumAlong.assoc
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.assoc

#check TopComb.SmoothInvolution.IsPositiveChart.isSumAlong_linear
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.isSumAlong_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.isSumAlong_linear

#check TopComb.SmoothInvolution.Cylinder.exists_isNormalTube
/-- info: 'TopComb.SmoothInvolution.Cylinder.exists_isNormalTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.exists_isNormalTube

#check TopComb.SmoothInvolution.IsNormalTube.isOpenEmbedding
/-- info: 'TopComb.SmoothInvolution.IsNormalTube.isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsNormalTube.isOpenEmbedding

#check TopComb.SmoothInvolution.IsNormalTube.isClosed_axisLine
/-- info: 'TopComb.SmoothInvolution.IsNormalTube.isClosed_axisLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsNormalTube.isClosed_axisLine

#check TopComb.SmoothInvolution.IsNormalTube.apply_mem_compl
/-- info: 'TopComb.SmoothInvolution.IsNormalTube.apply_mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsNormalTube.apply_mem_compl

#check TopComb.SmoothInvolution.IsNormalTube.exists_sumCylinder
/-- info: 'TopComb.SmoothInvolution.IsNormalTube.exists_sumCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsNormalTube.exists_sumCylinder

#check TopComb.SmoothInvolution.isEndOn_shift
/-- info: 'TopComb.SmoothInvolution.isEndOn_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isEndOn_shift

#check TopComb.SmoothInvolution.IsEndOn.of_comp
/-- info: 'TopComb.SmoothInvolution.IsEndOn.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEndOn.of_comp

#check TopComb.SmoothInvolution.IsSumAlong.exists_isEnd
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.exists_isEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.exists_isEnd

#check TopComb.SmoothInvolution.IsPositiveChart.exists_notMem_closedBall
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.exists_notMem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.exists_notMem_closedBall

#check TopComb.SmoothInvolution.linInvolution_self
/-- info: 'TopComb.SmoothInvolution.linInvolution_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.linInvolution_self

#check TopComb.SmoothInvolution.IsPositiveChart.positive_comp_inversion
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.positive_comp_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.positive_comp_inversion

#check TopComb.SmoothInvolution.exists_ne_zero_linInvolution
/-- info: 'TopComb.SmoothInvolution.exists_ne_zero_linInvolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_ne_zero_linInvolution

#check TopComb.SmoothInvolution.IsPositiveChart.exists_isSumAlong
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.exists_isSumAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.exists_isSumAlong

#check TopComb.SmoothInvolution.IsSumAlong.compactSpace
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.compactSpace

#check TopComb.fixedInclusion
/-- info: 'TopComb.fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedInclusion

#check TopComb.fixedInclusion_apply
/-- info: 'TopComb.fixedInclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedInclusion_apply

#check TopComb.fixedHomeomorph
/-- info: 'TopComb.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedHomeomorph

#check TopComb.inversion_fixedInclusion
/-- info: 'TopComb.inversion_fixedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inversion_fixedInclusion

#check TopComb.SmoothInvolution.IsPositiveChart.apply_mem_compl
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.apply_mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.apply_mem_compl

#check TopComb.SmoothInvolution.IsPositiveChart.exists_fixed
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.exists_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.exists_fixed

#check TopComb.SmoothInvolution.IsEmbeddingOn.exists_fixed
/-- info: 'TopComb.SmoothInvolution.IsEmbeddingOn.exists_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEmbeddingOn.exists_fixed

#check TopComb.SmoothInvolution.IsSumAlong.exists_fixed
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.exists_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.exists_fixed

#check TopComb.isOpenEmbedding_restrict
/-- info: 'TopComb.isOpenEmbedding_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_restrict

#check TopComb.SmoothInvolution.IsSumCylinder.exists_end
/-- info: 'TopComb.SmoothInvolution.IsSumCylinder.exists_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumCylinder.exists_end

#check TopComb.SmoothInvolution.IsNormalTube.lEquivalent
/-- info: 'TopComb.SmoothInvolution.IsNormalTube.lEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsNormalTube.lEquivalent

#check TopComb.FixedOrientation.exists_positive_of_map
/-- info: 'TopComb.FixedOrientation.exists_positive_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedOrientation.exists_positive_of_map

#check TopComb.SmoothInvolution.IsEmbeddingOn.mono
/-- info: 'TopComb.SmoothInvolution.IsEmbeddingOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEmbeddingOn.mono

#check TopComb.SmoothInvolution.IsEquivalence.isEmbeddingOn
/-- info: 'TopComb.SmoothInvolution.IsEquivalence.isEmbeddingOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEquivalence.isEmbeddingOn

#check TopComb.SmoothInvolution.IsEmbeddingOn.comp
/-- info: 'TopComb.SmoothInvolution.IsEmbeddingOn.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEmbeddingOn.comp

#check TopComb.SmoothInvolution.IsEmbeddingOn.of_comp
/-- info: 'TopComb.SmoothInvolution.IsEmbeddingOn.of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEmbeddingOn.of_comp

#check TopComb.SmoothInvolution.isConnectedSum_iff
/-- info: 'TopComb.SmoothInvolution.isConnectedSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isConnectedSum_iff

#check TopComb.SmoothInvolution.IsSumAlong.isConnectedSum
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.isConnectedSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.isConnectedSum

#check TopComb.SmoothInvolution.IsSumAlong.symm
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.symm

#check TopComb.SmoothInvolution.IsConnectedSum.symm
/-- info: 'TopComb.SmoothInvolution.IsConnectedSum.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsConnectedSum.symm

#check TopComb.SmoothInvolution.IsPositiveChart.apply_zero
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.apply_zero

#check TopComb.SmoothInvolution.IsPositiveChart.apply_notMem
/-- info: 'TopComb.SmoothInvolution.IsPositiveChart.apply_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsPositiveChart.apply_notMem

#check TopComb.SmoothInvolution.IsSumAlong.exists_map
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.exists_map

#check TopComb.SmoothInvolution.IsEmbeddingOn.equivalent
/-- info: 'TopComb.SmoothInvolution.IsEmbeddingOn.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsEmbeddingOn.equivalent

#check TopComb.SmoothInvolution.exists_isEquivalence_chart_two
/-- info: 'TopComb.SmoothInvolution.exists_isEquivalence_chart_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_isEquivalence_chart_two

#check TopComb.SmoothInvolution.norm_inversion_le_two
/-- info: 'TopComb.SmoothInvolution.norm_inversion_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.norm_inversion_le_two

#check TopComb.SmoothInvolution.norm_inversion_le_half
/-- info: 'TopComb.SmoothInvolution.norm_inversion_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.norm_inversion_le_half

#check TopComb.SmoothInvolution.two_le_norm_inversion
/-- info: 'TopComb.SmoothInvolution.two_le_norm_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.two_le_norm_inversion

#check TopComb.SmoothInvolution.IsSumAlong.exists_preimage
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.exists_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.exists_preimage

#check TopComb.SmoothInvolution.IsSumAlong.equivalent
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.equivalent

#check TopComb.nonempty_integralHomology_iso_of_cover
/-- info: 'TopComb.nonempty_integralHomology_iso_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_integralHomology_iso_of_cover

#check TopComb.nonempty_homotopyEquiv_sphere_of_cover
/-- info: 'TopComb.nonempty_homotopyEquiv_sphere_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphere_of_cover

#check TopComb.contractibleSpace_compl_of_homotopySphere
/-- info: 'TopComb.contractibleSpace_compl_of_homotopySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_compl_of_homotopySphere

#check TopComb.nonempty_homeomorph_image
/-- info: 'TopComb.nonempty_homeomorph_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_image

#check TopComb.SmoothInvolution.IsSumAlong.image_inter_image
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.image_inter_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.image_inter_image

#check TopComb.SmoothInvolution.IsSumAlong.nonempty_homotopyEquiv
/-- info: 'TopComb.SmoothInvolution.IsSumAlong.nonempty_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsSumAlong.nonempty_homotopyEquiv

#check TopComb.HomotopySphereInvolution.exists_isSumAlong
/-- info: 'TopComb.HomotopySphereInvolution.exists_isSumAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphereInvolution.exists_isSumAlong

#check TopComb.SmoothInvolution.exists_thickening
/-- info: 'TopComb.SmoothInvolution.exists_thickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_thickening

#check TopComb.SmoothInvolution.exists_invariant_tube
/-- info: 'TopComb.SmoothInvolution.exists_invariant_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_invariant_tube

#check TopComb.SmoothInvolution.shearTube
/-- info: 'TopComb.SmoothInvolution.shearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.shearTube

#check TopComb.SmoothInvolution.straightTube
/-- info: 'TopComb.SmoothInvolution.straightTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.straightTube

#check TopComb.SmoothInvolution.shearTube_axis
/-- info: 'TopComb.SmoothInvolution.shearTube_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.shearTube_axis

#check TopComb.SmoothInvolution.contDiff_height
/-- info: 'TopComb.SmoothInvolution.contDiff_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.contDiff_height

#check TopComb.SmoothInvolution.contMDiff_shearTube
/-- info: 'TopComb.SmoothInvolution.contMDiff_shearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.contMDiff_shearTube

#check TopComb.SmoothInvolution.snd_mfderiv
/-- info: 'TopComb.SmoothInvolution.snd_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.snd_mfderiv

#check TopComb.SmoothInvolution.mfderiv_shearTube
/-- info: 'TopComb.SmoothInvolution.mfderiv_shearTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mfderiv_shearTube

#check TopComb.SmoothInvolution.injective_mfderiv_straightTube
/-- info: 'TopComb.SmoothInvolution.injective_mfderiv_straightTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.injective_mfderiv_straightTube

#check TopComb.SmoothInvolution.exists_axis_straightening
/-- info: 'TopComb.SmoothInvolution.exists_axis_straightening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_axis_straightening

#check TopComb.SmoothInvolution.mfderiv_consFrame_of_end
/-- info: 'TopComb.SmoothInvolution.mfderiv_consFrame_of_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mfderiv_consFrame_of_end

#check TopComb.SmoothInvolution.preserves_linLine
/-- info: 'TopComb.SmoothInvolution.preserves_linLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.preserves_linLine

#check TopComb.SmoothInvolution.positive_of_preserves_linLine
/-- info: 'TopComb.SmoothInvolution.positive_of_preserves_linLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.positive_of_preserves_linLine

#check TopComb.SmoothInvolution.Cylinder.exists_isTube
/-- info: 'TopComb.SmoothInvolution.Cylinder.exists_isTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Cylinder.exists_isTube

#check TopComb.SmoothInvolution.heightDeriv_eq
/-- info: 'TopComb.SmoothInvolution.heightDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv_eq

#check TopComb.SmoothInvolution.tangent_ext
/-- info: 'TopComb.SmoothInvolution.tangent_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.tangent_ext

#check TopComb.SmoothInvolution.nonempty_flattening
/-- info: 'TopComb.SmoothInvolution.nonempty_flattening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.nonempty_flattening

#check TopComb.SmoothInvolution.Flattening.D
/-- info: 'TopComb.SmoothInvolution.Flattening.D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.D

#check TopComb.SmoothInvolution.Flattening.contMDiff_D
/-- info: 'TopComb.SmoothInvolution.Flattening.contMDiff_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.contMDiff_D

#check TopComb.SmoothInvolution.Flattening.strictMonoOn_S
/-- info: 'TopComb.SmoothInvolution.Flattening.strictMonoOn_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.strictMonoOn_S

#check TopComb.SmoothInvolution.Flattening.S_mem_Ioo
/-- info: 'TopComb.SmoothInvolution.Flattening.S_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.S_mem_Ioo

#check TopComb.SmoothInvolution.Flattening.D_injOn
/-- info: 'TopComb.SmoothInvolution.Flattening.D_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.D_injOn

#check TopComb.SmoothInvolution.Flattening.exists_D_eq
/-- info: 'TopComb.SmoothInvolution.Flattening.exists_D_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.exists_D_eq

#check TopComb.SmoothInvolution.Flattening.J_mem_Ioo
/-- info: 'TopComb.SmoothInvolution.Flattening.J_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.J_mem_Ioo

#check TopComb.SmoothInvolution.Flattening.exists_height
/-- info: 'TopComb.SmoothInvolution.Flattening.exists_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.exists_height

#check TopComb.SmoothInvolution.Flattening.lift
/-- info: 'TopComb.SmoothInvolution.Flattening.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift

#check TopComb.SmoothInvolution.Flattening.D_lift
/-- info: 'TopComb.SmoothInvolution.Flattening.D_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.D_lift

#check TopComb.SmoothInvolution.Flattening.lift_mem
/-- info: 'TopComb.SmoothInvolution.Flattening.lift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift_mem

#check TopComb.SmoothInvolution.Flattening.lift_eq
/-- info: 'TopComb.SmoothInvolution.Flattening.lift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift_eq

#check TopComb.SmoothInvolution.Flattening.not_mem_Ioo
/-- info: 'TopComb.SmoothInvolution.Flattening.not_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.not_mem_Ioo

#check TopComb.SmoothInvolution.Flattening.lift_lift
/-- info: 'TopComb.SmoothInvolution.Flattening.lift_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.lift_lift

#check TopComb.SmoothInvolution.Flattening.dS
/-- info: 'TopComb.SmoothInvolution.Flattening.dS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.dS

#check TopComb.SmoothInvolution.Flattening.fst_mfderiv_D
/-- info: 'TopComb.SmoothInvolution.Flattening.fst_mfderiv_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.fst_mfderiv_D

#check TopComb.SmoothInvolution.Flattening.heightDeriv_mfderiv_D
/-- info: 'TopComb.SmoothInvolution.Flattening.heightDeriv_mfderiv_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.heightDeriv_mfderiv_D

#check TopComb.SmoothInvolution.Flattening.contMDiff_coe_S
/-- info: 'TopComb.SmoothInvolution.Flattening.contMDiff_coe_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.contMDiff_coe_S

#check TopComb.SmoothInvolution.Flattening.dS_pos
/-- info: 'TopComb.SmoothInvolution.Flattening.dS_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.dS_pos

#check TopComb.SmoothInvolution.Flattening.isLocalDiffeomorphAt_D
/-- info: 'TopComb.SmoothInvolution.Flattening.isLocalDiffeomorphAt_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.isLocalDiffeomorphAt_D

#check TopComb.SmoothInvolution.Flattening.contMDiff_lift
/-- info: 'TopComb.SmoothInvolution.Flattening.contMDiff_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.contMDiff_lift

#check TopComb.SmoothInvolution.FitsAt
/-- info: 'TopComb.SmoothInvolution.FitsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.FitsAt

#check TopComb.SmoothInvolution.heightDeriv_horizontal
/-- info: 'TopComb.SmoothInvolution.heightDeriv_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv_horizontal

#check TopComb.SmoothInvolution.heightDeriv_add
/-- info: 'TopComb.SmoothInvolution.heightDeriv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv_add

#check TopComb.SmoothInvolution.heightDeriv_smul
/-- info: 'TopComb.SmoothInvolution.heightDeriv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.heightDeriv_smul

#check TopComb.SmoothInvolution.mfderiv_horizontal
/-- info: 'TopComb.SmoothInvolution.mfderiv_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.mfderiv_horizontal

#check TopComb.SmoothInvolution.exists_fixed_pos
/-- info: 'TopComb.SmoothInvolution.exists_fixed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.exists_fixed_pos

#check TopComb.SmoothInvolution.Flattening.orientsNear_end
/-- info: 'TopComb.SmoothInvolution.Flattening.orientsNear_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.Flattening.orientsNear_end

#check TopComb.nonempty_fixedOrientation_contractible
/-- info: 'TopComb.nonempty_fixedOrientation_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedOrientation_contractible

#check TopComb.isLocalDiffeomorph_add_exp
/-- info: 'TopComb.isLocalDiffeomorph_add_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_add_exp

#check TopComb.SmoothInvolution.IsFilling.lEquivalent_linear
/-- info: 'TopComb.SmoothInvolution.IsFilling.lEquivalent_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.IsFilling.lEquivalent_linear

#check TopComb.SmoothInvolution.isFilling_euclidean
/-- info: 'TopComb.SmoothInvolution.isFilling_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.isFilling_euclidean

#check TopComb.SmoothInvolution.LEquivalent.exists_involution
/-- info: 'TopComb.SmoothInvolution.LEquivalent.exists_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.exists_involution

#check TopComb.SmoothInvolution.lEquivalent_linear_iff
/-- info: 'TopComb.SmoothInvolution.lEquivalent_linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.lEquivalent_linear_iff

#check TopComb.SmoothInvolution.LEquivalent.exists_involution_fixed_iff
/-- info: 'TopComb.SmoothInvolution.LEquivalent.exists_involution_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SmoothInvolution.LEquivalent.exists_involution_fixed_iff
