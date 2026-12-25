import TopComb.EquivariantHopf.ManifoldClassification.Classification
import TopComb.EquivariantHopf.ManifoldClassification.CodimensionOne
import TopComb.EquivariantHopf.ManifoldClassification.DegreeClass
import TopComb.EquivariantHopf.ManifoldClassification.LocalStep
import TopComb.EquivariantHopf.ManifoldClassification.OtherTypes
import TopComb.EquivariantHopf.ManifoldClassification.Realization
import TopComb.EquivariantHopf.ManifoldClassification.SphereTargets

/-! # Equivariant maps from manifolds to unit spheres of representations -/

#check TopComb.OrbitDegree.TopDegreeCondition
/-- info: 'TopComb.OrbitDegree.TopDegreeCondition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.TopDegreeCondition

#check TopComb.OrbitDegree.FixedRow.coveringDim_eq
/-- info: 'TopComb.OrbitDegree.FixedRow.coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coveringDim_eq

#check TopComb.OrbitDegree.fixedPoints_subset_of_coveringDim_eq
/-- info: 'TopComb.OrbitDegree.fixedPoints_subset_of_coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.fixedPoints_subset_of_coveringDim_eq

#check TopComb.OrbitDegree.orbitInjective_iff_homotopicRel
/-- info: 'TopComb.OrbitDegree.orbitInjective_iff_homotopicRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.orbitInjective_iff_homotopicRel

#check TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff_of_finrank
/-- info: 'TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff_of_finrank

#check TopComb.OrbitDegree.topDegreeCondition_iff
/-- info: 'TopComb.OrbitDegree.topDegreeCondition_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.topDegreeCondition_iff

#check TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim
/-- info: 'TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.subsingleton_fixedPoints_of_coveringDim

#check TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport
/-- info: 'TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_eq_two_of_mem_relativeWeylSupport

#check TopComb.OrbitDegree.homotopicRel_of_subsingleton
/-- info: 'TopComb.OrbitDegree.homotopicRel_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.homotopicRel_of_subsingleton

#check TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes
/-- info: 'TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.relativeOrbitDegreeInjective_otherTypes

#check TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq
/-- info: 'TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.equivariantHomotopicRel_iff_deg_eq

#check TopComb.OrbitDegree.isGHomotopic_iff_deg_eq
/-- info: 'TopComb.OrbitDegree.isGHomotopic_iff_deg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isGHomotopic_iff_deg_eq

#check TopComb.OrbitDegree.IsLocallyLinear.isLocallySmooth
/-- info: 'TopComb.OrbitDegree.IsLocallyLinear.isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsLocallyLinear.isLocallySmooth

#check TopComb.OrbitDegree.FixedRow.exists_integralPullback_ne_zero
/-- info: 'TopComb.OrbitDegree.FixedRow.exists_integralPullback_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.exists_integralPullback_ne_zero

#check TopComb.OrbitDegree.FixedRow.integralPullback_translation_map
/-- info: 'TopComb.OrbitDegree.FixedRow.integralPullback_translation_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.integralPullback_translation_map

#check TopComb.OrbitDegree.FixedRow.integralPullback_translation
/-- info: 'TopComb.OrbitDegree.FixedRow.integralPullback_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.integralPullback_translation

#check TopComb.OrbitDegree.topDegreeCondition_of_codimensionOne
/-- info: 'TopComb.OrbitDegree.topDegreeCondition_of_codimensionOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.topDegreeCondition_of_codimensionOne

#check TopComb.OrbitDegree.topDegreeCondition_of_isNilpotent
/-- info: 'TopComb.OrbitDegree.topDegreeCondition_of_isNilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.topDegreeCondition_of_isNilpotent

#check TopComb.liftHomology
/-- info: 'TopComb.liftHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftHomology

#check TopComb.liftHomology_naturality
/-- info: 'TopComb.liftHomology_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftHomology_naturality

#check TopComb.integralFundamentalClass
/-- info: 'TopComb.integralFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralFundamentalClass

#check TopComb.liftHomology_integralFundamentalClass
/-- info: 'TopComb.liftHomology_integralFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftHomology_integralFundamentalClass

#check TopComb.exists_eq_zsmul_integralFundamentalClass
/-- info: 'TopComb.exists_eq_zsmul_integralFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_zsmul_integralFundamentalClass

#check TopComb.exists_hom_integralFundamentalClass
/-- info: 'TopComb.exists_hom_integralFundamentalClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hom_integralFundamentalClass

#check TopComb.integralEvaluation
/-- info: 'TopComb.integralEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralEvaluation

#check TopComb.integralEvaluation_zsmul
/-- info: 'TopComb.integralEvaluation_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralEvaluation_zsmul

#check TopComb.integralEvaluation_injective
/-- info: 'TopComb.integralEvaluation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralEvaluation_injective

#check TopComb.integralEvaluation_integralPullback
/-- info: 'TopComb.integralEvaluation_integralPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralEvaluation_integralPullback

#check TopComb.degree_eq_iff_integralPullback_eq
/-- info: 'TopComb.degree_eq_iff_integralPullback_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degree_eq_iff_integralPullback_eq

#check TopComb.OrbitDegree.exists_continuousLinearEquiv_det_neg
/-- info: 'TopComb.OrbitDegree.exists_continuousLinearEquiv_det_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_continuousLinearEquiv_det_neg

#check TopComb.OrbitDegree.exists_linear_localDegree
/-- info: 'TopComb.OrbitDegree.exists_linear_localDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_linear_localDegree

#check TopComb.OrbitDegree.crossing
/-- info: 'TopComb.OrbitDegree.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.crossing

#check TopComb.OrbitDegree.crossing_eq_zero_iff
/-- info: 'TopComb.OrbitDegree.crossing_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.crossing_eq_zero_iff

#check TopComb.OrbitDegree.localDegree_crossing
/-- info: 'TopComb.OrbitDegree.localDegree_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.localDegree_crossing

#check TopComb.OrbitDegree.exists_crossing_localDegree
/-- info: 'TopComb.OrbitDegree.exists_crossing_localDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_crossing_localDegree

#check TopComb.OrbitDegree.exists_normalized
/-- info: 'TopComb.OrbitDegree.exists_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_normalized

#check TopComb.OrbitDegree.exists_unit_change
/-- info: 'TopComb.OrbitDegree.exists_unit_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_unit_change

#check TopComb.OrbitDegree.exists_change_type
/-- info: 'TopComb.OrbitDegree.exists_change_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_change_type

#check TopComb.OrbitDegree.exists_change_sum
/-- info: 'TopComb.OrbitDegree.exists_change_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_change_sum

#check TopComb.otherTypes
/-- info: 'TopComb.otherTypes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.otherTypes

#check TopComb.otherTypes_subset
/-- info: 'TopComb.otherTypes_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.otherTypes_subset

#check TopComb.smul_mem_otherTypes
/-- info: 'TopComb.smul_mem_otherTypes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_otherTypes

#check TopComb.exists_stabilizer_eq_of_notMem
/-- info: 'TopComb.exists_stabilizer_eq_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_eq_of_notMem

#check TopComb.isotropyTypesOff_otherTypes
/-- info: 'TopComb.isotropyTypesOff_otherTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyTypesOff_otherTypes

#check TopComb.otherTypes_inter_subset
/-- info: 'TopComb.otherTypes_inter_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.otherTypes_inter_subset

#check TopComb.OrbitDegree.LinearTube.IsTube.mem_stabilizer_apply_iff
/-- info: 'TopComb.OrbitDegree.LinearTube.IsTube.mem_stabilizer_apply_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.mem_stabilizer_apply_iff

#check TopComb.OrbitDegree.LinearTube.IsTube.mem_closure_stabilizer
/-- info: 'TopComb.OrbitDegree.LinearTube.IsTube.mem_closure_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.IsTube.mem_closure_stabilizer

#check TopComb.fixedPoints_subset_closure_stabilizer
/-- info: 'TopComb.fixedPoints_subset_closure_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subset_closure_stabilizer

#check TopComb.isClosed_otherTypes
/-- info: 'TopComb.isClosed_otherTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_otherTypes

#check TopComb.CubeDisk.mem_closure_interior
/-- info: 'TopComb.CubeDisk.mem_closure_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeDisk.mem_closure_interior

#check TopComb.isSubcomplex_otherTypes
/-- info: 'TopComb.isSubcomplex_otherTypes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubcomplex_otherTypes

#check TopComb.forall_sum_mul_eq_zero_iff
/-- info: 'TopComb.forall_sum_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_sum_mul_eq_zero_iff

#check TopComb.exists_mulVec_eq_of_lowerTriangular
/-- info: 'TopComb.exists_mulVec_eq_of_lowerTriangular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mulVec_eq_of_lowerTriangular

#check TopComb.OrbitDegree.related_of_eqOn
/-- info: 'TopComb.OrbitDegree.related_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.related_of_eqOn

#check TopComb.OrbitDegree.exists_equivariant_extension_unitSphere
/-- info: 'TopComb.OrbitDegree.exists_equivariant_extension_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_extension_unitSphere

#check TopComb.OrbitDegree.FixedRow.orbitCoeff_self
/-- info: 'TopComb.OrbitDegree.FixedRow.orbitCoeff_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.orbitCoeff_self

#check TopComb.OrbitDegree.FixedRow.orbitCoeff_self_ne_zero
/-- info: 'TopComb.OrbitDegree.FixedRow.orbitCoeff_self_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.orbitCoeff_self_ne_zero

#check TopComb.OrbitDegree.forall_deg_eq_iff
/-- info: 'TopComb.OrbitDegree.forall_deg_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.forall_deg_eq_iff

#check TopComb.fixedPointsEquivFixedSubMulAction
/-- info: 'TopComb.fixedPointsEquivFixedSubMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsEquivFixedSubMulAction

#check TopComb.hasIndex_unitSphere
/-- info: 'TopComb.hasIndex_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasIndex_unitSphere

#check TopComb.OrbitDegree.fixedPointsSphereEquiv
/-- info: 'TopComb.OrbitDegree.fixedPointsSphereEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.fixedPointsSphereEquiv

#check TopComb.OrbitDegree.nonempty_fixedPoints_sphere
/-- info: 'TopComb.OrbitDegree.nonempty_fixedPoints_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.nonempty_fixedPoints_sphere

#check TopComb.OrbitDegree.subsingleton_homotopyGroup_fixedPoints_sphere
/-- info: 'TopComb.OrbitDegree.subsingleton_homotopyGroup_fixedPoints_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.subsingleton_homotopyGroup_fixedPoints_sphere

#check TopComb.OrbitDegree.nonempty_homotopyGroup_fixedPoints_sphere
/-- info: 'TopComb.OrbitDegree.nonempty_homotopyGroup_fixedPoints_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.nonempty_homotopyGroup_fixedPoints_sphere

#check TopComb.OrbitDegree.cyclicTarget_fixedPoints_sphere
/-- info: 'TopComb.OrbitDegree.cyclicTarget_fixedPoints_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.cyclicTarget_fixedPoints_sphere

#check TopComb.OrbitDegree.FixedRow.mapDeg
/-- info: 'TopComb.OrbitDegree.FixedRow.mapDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.mapDeg

#check TopComb.OrbitDegree.FixedRow.deg_eq_mapDeg
/-- info: 'TopComb.OrbitDegree.FixedRow.deg_eq_mapDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.deg_eq_mapDeg

#check TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff
/-- info: 'TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.mapDeg_eq_iff

#check TopComb.OrbitDegree.hopfIndex
/-- info: 'TopComb.OrbitDegree.hopfIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.hopfIndex

#check TopComb.OrbitDegree.hopfIndex_of_eq
/-- info: 'TopComb.OrbitDegree.hopfIndex_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.hopfIndex_of_eq

#check TopComb.OrbitDegree.relativeExtensionAssumptions_sphere
/-- info: 'TopComb.OrbitDegree.relativeExtensionAssumptions_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.relativeExtensionAssumptions_sphere
