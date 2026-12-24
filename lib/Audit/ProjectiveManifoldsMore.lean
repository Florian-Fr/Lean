module

import TopComb.TransformationGroups.ProjectiveManifolds.TranslatedCharts
import TopComb.TransformationGroups.ProjectiveManifolds.RealProjective
import TopComb.TransformationGroups.ProjectiveManifolds.FlagAtlas

/-!
# Audit: real projective space and flag manifolds as manifolds

The axioms used by the manifold structures of real projective space and of the space of flags, and
by the results on charts obtained by translation and on the uniqueness of quotient structures.
-/

/-! ### `TopComb.TransformationGroups.ProjectiveManifolds.TranslatedCharts` -/

#check @TopComb.translatedChart
/-- info: 'TopComb.translatedChart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translatedChart

#check @TopComb.translatedChart_apply
/-- info: 'TopComb.translatedChart_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translatedChart_apply

#check @TopComb.translatedChart_symm_apply
/-- info: 'TopComb.translatedChart_symm_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translatedChart_symm_apply

#check @TopComb.mem_translatedChart_source
/-- info: 'TopComb.mem_translatedChart_source'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_translatedChart_source

#check @TopComb.translatedChart_target
/-- info: 'TopComb.translatedChart_target'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translatedChart_target

#check @TopComb.translatedChartedSpace
/-- info: 'TopComb.translatedChartedSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translatedChartedSpace

#check @TopComb.IsTranslatableChart
/-- info: 'TopComb.IsTranslatableChart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart

#check @TopComb.IsTranslatableChart.contMDiffAt
/-- info: 'TopComb.IsTranslatableChart.contMDiffAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart.contMDiffAt

#check @TopComb.IsTranslatableChart.isManifold
/-- info: 'TopComb.IsTranslatableChart.isManifold'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart.isManifold

#check @TopComb.IsTranslatableChart.translatedChart_mem_maximalAtlas
/-- info: 'TopComb.IsTranslatableChart.translatedChart_mem_maximalAtlas'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart.translatedChart_mem_maximalAtlas

#check @TopComb.IsTranslatableChart.mem_maximalAtlas
/-- info: 'TopComb.IsTranslatableChart.mem_maximalAtlas'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart.mem_maximalAtlas

#check @TopComb.IsTranslatableChart.contMDiffSMul
/-- info: 'TopComb.IsTranslatableChart.contMDiffSMul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTranslatableChart.contMDiffSMul

#check @TopComb.maximalAtlas_eq_of_contMDiff_id
/-- info: 'TopComb.maximalAtlas_eq_of_contMDiff_id'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_eq_of_contMDiff_id

#check @TopComb.maximalAtlas_eq_of_isSubmersion
/-- info: 'TopComb.maximalAtlas_eq_of_isSubmersion'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_eq_of_isSubmersion

#check @TopComb.mem_maximalAtlas_iff_of_isLocalDiffeomorph
/-- info: 'TopComb.mem_maximalAtlas_iff_of_isLocalDiffeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_maximalAtlas_iff_of_isLocalDiffeomorph

#check @TopComb.maximalAtlas_eq_of_isLocalDiffeomorph
/-- info: 'TopComb.maximalAtlas_eq_of_isLocalDiffeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_eq_of_isLocalDiffeomorph

/-! ### `TopComb.TransformationGroups.ProjectiveManifolds.RealProjective` -/

#check @TopComb.orbitSpaceMulAction
/-- info: 'TopComb.orbitSpaceMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpaceMulAction

#check @TopComb.orbitSpace_smul_mk
/-- info: 'TopComb.orbitSpace_smul_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpace_smul_mk

#check @TopComb.contMDiffSMul_orbitSpace
/-- info: 'TopComb.contMDiffSMul_orbitSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_orbitSpace

#check @TopComb.contMDiffConstSMul_antipodal
/-- info: 'TopComb.contMDiffConstSMul_antipodal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffConstSMul_antipodal

#check @TopComb.isManifold_antipodalOrbitSpace
/-- info: 'TopComb.isManifold_antipodalOrbitSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_antipodalOrbitSpace

#check @TopComb.mem_maximalAtlas_antipodalOrbitSpace_iff
/-- info: 'TopComb.mem_maximalAtlas_antipodalOrbitSpace_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_maximalAtlas_antipodalOrbitSpace_iff

#check @TopComb.maximalAtlas_antipodalOrbitSpace_unique
/-- info: 'TopComb.maximalAtlas_antipodalOrbitSpace_unique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_antipodalOrbitSpace_unique

#check @TopComb.orthogonalSphereMulAction
/-- info: 'TopComb.orthogonalSphereMulAction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalSphereMulAction

#check @TopComb.coe_orthogonalSphere_smul
/-- info: 'TopComb.coe_orthogonalSphere_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_orthogonalSphere_smul

#check @TopComb.mem_unitary_iff_forall_norm_map
/-- info: 'TopComb.mem_unitary_iff_forall_norm_map'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_unitary_iff_forall_norm_map

#check @TopComb.smulCommClass_orthogonal_antipodal
/-- info: 'TopComb.smulCommClass_orthogonal_antipodal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_orthogonal_antipodal

#check @TopComb.contMDiffSMul_orthogonalSphere
/-- info: 'TopComb.contMDiffSMul_orthogonalSphere'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_orthogonalSphere

#check @TopComb.contMDiffSMul_antipodalOrbitSpace
/-- info: 'TopComb.contMDiffSMul_antipodalOrbitSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_antipodalOrbitSpace

#check @TopComb.antipodalOrbitSpaceHomeomorphPi
/-- info: 'TopComb.antipodalOrbitSpaceHomeomorphPi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceHomeomorphPi

#check @TopComb.ofLp_ne_zero_of_mem_realSphere
/-- info: 'TopComb.ofLp_ne_zero_of_mem_realSphere'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofLp_ne_zero_of_mem_realSphere

#check @TopComb.antipodalOrbitSpaceHomeomorphPi_mk
/-- info: 'TopComb.antipodalOrbitSpaceHomeomorphPi_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceHomeomorphPi_mk

#check @TopComb.norm_insertNth_one_ne_zero
/-- info: 'TopComb.norm_insertNth_one_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_insertNth_one_ne_zero

#check @TopComb.affineUnitVector
/-- info: 'TopComb.affineUnitVector'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affineUnitVector

#check @TopComb.contMDiff_affineUnitVector
/-- info: 'TopComb.contMDiff_affineUnitVector'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_affineUnitVector

#check @TopComb.antipodalOrbitSpaceHomeomorphPi_affineUnitVector
/-- info: 'TopComb.antipodalOrbitSpaceHomeomorphPi_affineUnitVector'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceHomeomorphPi_affineUnitVector

#check @TopComb.contMDiff_antipodalOrbitSpaceHomeomorphPi_comp_mk
/-- info: 'TopComb.contMDiff_antipodalOrbitSpaceHomeomorphPi_comp_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_antipodalOrbitSpaceHomeomorphPi_comp_mk

#check @TopComb.antipodalOrbitSpaceDiffeomorph
/-- info: 'TopComb.antipodalOrbitSpaceDiffeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceDiffeomorph

#check @TopComb.antipodalOrbitSpaceDiffeomorph_mk
/-- info: 'TopComb.antipodalOrbitSpaceDiffeomorph_mk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antipodalOrbitSpaceDiffeomorph_mk

/-! ### `TopComb.TransformationGroups.ProjectiveManifolds.FlagAtlas` -/

#check @TopComb.leadingColumns
/-- info: 'TopComb.leadingColumns'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leadingColumns

#check @TopComb.lowerUnitriangular
/-- info: 'TopComb.lowerUnitriangular'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerUnitriangular

#check @TopComb.lowerCoords
/-- info: 'TopComb.lowerCoords'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerCoords

#check @TopComb.leadingColumns_apply
/-- info: 'TopComb.leadingColumns_apply'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leadingColumns_apply

#check @TopComb.lowerUnitriangular_of_lt
/-- info: 'TopComb.lowerUnitriangular_of_lt'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerUnitriangular_of_lt

#check @TopComb.lowerUnitriangular_of_le
/-- info: 'TopComb.lowerUnitriangular_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerUnitriangular_of_le

#check @TopComb.leadingColumns_one
/-- info: 'TopComb.leadingColumns_one'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leadingColumns_one

#check @TopComb.leadingColumns_mul
/-- info: 'TopComb.leadingColumns_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leadingColumns_mul

#check @TopComb.det_lowerUnitriangular
/-- info: 'TopComb.det_lowerUnitriangular'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_lowerUnitriangular

#check @TopComb.det_leadingColumns_lowerUnitriangular
/-- info: 'TopComb.det_leadingColumns_lowerUnitriangular'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_leadingColumns_lowerUnitriangular

#check @TopComb.exists_mul_eq_lowerUnitriangular
/-- info: 'TopComb.exists_mul_eq_lowerUnitriangular'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mul_eq_lowerUnitriangular

#check @TopComb.lowerCoords_eq_of_mul_eq
/-- info: 'TopComb.lowerCoords_eq_of_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerCoords_eq_of_mul_eq

#check @TopComb.lowerUnitriangularGL
/-- info: 'TopComb.lowerUnitriangularGL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerUnitriangularGL

#check @TopComb.coe_lowerUnitriangularGL
/-- info: 'TopComb.coe_lowerUnitriangularGL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_lowerUnitriangularGL

#check @TopComb.lowerUnitriangularGL_zero
/-- info: 'TopComb.lowerUnitriangularGL_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowerUnitriangularGL_zero

#check @TopComb.smul_standardFlag_eq_smul_standardFlag_iff
/-- info: 'TopComb.smul_standardFlag_eq_smul_standardFlag_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_standardFlag_eq_smul_standardFlag_iff

#check @TopComb.flagCell
/-- info: 'TopComb.flagCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagCell

#check @TopComb.smul_standardFlag_eq_flagCell_iff
/-- info: 'TopComb.smul_standardFlag_eq_flagCell_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_standardFlag_eq_flagCell_iff

#check @TopComb.flagCell_injective
/-- info: 'TopComb.flagCell_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagCell_injective

#check @TopComb.flagCell_zero
/-- info: 'TopComb.flagCell_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagCell_zero

#check @TopComb.exists_mem_range_flagCell
/-- info: 'TopComb.exists_mem_range_flagCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_range_flagCell

#check @TopComb.contDiff_lowerUnitriangular_apply
/-- info: 'TopComb.contDiff_lowerUnitriangular_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_lowerUnitriangular_apply

#check @TopComb.contDiff_leadingColumns_apply
/-- info: 'TopComb.contDiff_leadingColumns_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_leadingColumns_apply

#check @TopComb.contDiffAt_lowerCoords
/-- info: 'TopComb.contDiffAt_lowerCoords'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_lowerCoords

#check @TopComb.isOpen_det_leadingColumns_ne_zero
/-- info: 'TopComb.isOpen_det_leadingColumns_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_det_leadingColumns_ne_zero

#check @TopComb.continuous_lowerUnitriangularGL
/-- info: 'TopComb.continuous_lowerUnitriangularGL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_lowerUnitriangularGL

#check @TopComb.isOpenMap_smul_standardFlag
/-- info: 'TopComb.isOpenMap_smul_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_smul_standardFlag

#check @TopComb.isOpenEmbedding_flagCell
/-- info: 'TopComb.isOpenEmbedding_flagCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_flagCell

#check @TopComb.flagChart
/-- info: 'TopComb.flagChart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart

#check @TopComb.flagChart_source
/-- info: 'TopComb.flagChart_source'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart_source

#check @TopComb.flagChart_target
/-- info: 'TopComb.flagChart_target'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart_target

#check @TopComb.flagChart_symm_apply
/-- info: 'TopComb.flagChart_symm_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart_symm_apply

#check @TopComb.flagChart_flagCell
/-- info: 'TopComb.flagChart_flagCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart_flagCell

#check @TopComb.flagChartedSpace
/-- info: 'TopComb.flagChartedSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChartedSpace

#check @TopComb.contDiff_mul_lowerUnitriangularGL
/-- info: 'TopComb.contDiff_mul_lowerUnitriangularGL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_mul_lowerUnitriangularGL

#check @TopComb.isManifold_flags
/-- info: 'TopComb.isManifold_flags'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_flags

#check @TopComb.isManifold_real_flags
/-- info: 'TopComb.isManifold_real_flags'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_real_flags

#check @TopComb.finrank_flagCoordinates
/-- info: 'TopComb.finrank_flagCoordinates'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_flagCoordinates

#check @TopComb.flagChart_mem_maximalAtlas
/-- info: 'TopComb.flagChart_mem_maximalAtlas'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.flagChart_mem_maximalAtlas

#check @TopComb.contMDiff_flagCell
/-- info: 'TopComb.contMDiff_flagCell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_flagCell

#check @TopComb.contMDiffAt_of_eventually_eq_smul_standardFlag
/-- info: 'TopComb.contMDiffAt_of_eventually_eq_smul_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_of_eventually_eq_smul_standardFlag

#check @TopComb.exists_contMDiffAt_matrix
/-- info: 'TopComb.exists_contMDiffAt_matrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiffAt_matrix

#check @TopComb.contMDiffConstSMul_flags
/-- info: 'TopComb.contMDiffConstSMul_flags'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffConstSMul_flags

#check @TopComb.contMDiffConstSMul_unitary_flags
/-- info: 'TopComb.contMDiffConstSMul_unitary_flags'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffConstSMul_unitary_flags

#check @TopComb.contMDiff_gl_apply
/-- info: 'TopComb.contMDiff_gl_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_gl_apply

#check @TopComb.contMDiff_smul_standardFlag
/-- info: 'TopComb.contMDiff_smul_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_smul_standardFlag

#check @TopComb.isSubmersion_smul_standardFlag
/-- info: 'TopComb.isSubmersion_smul_standardFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmersion_smul_standardFlag

#check @TopComb.maximalAtlas_flags_unique
/-- info: 'TopComb.maximalAtlas_flags_unique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maximalAtlas_flags_unique

#check @TopComb.contMDiffSMul_flags
/-- info: 'TopComb.contMDiffSMul_flags'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_flags
