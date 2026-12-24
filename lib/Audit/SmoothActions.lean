module

import TopComb.TransformationGroups.SmoothActions.DimensionBound
import TopComb.TransformationGroups.SmoothActions.NormalRepresentation
import TopComb.TransformationGroups.SmoothActions.NormalStrata
import TopComb.TransformationGroups.SmoothActions.OrbitBundle
import TopComb.TransformationGroups.SmoothActions.OrbitCharts
import TopComb.TransformationGroups.SmoothActions.OrbitDimension
import TopComb.TransformationGroups.SmoothActions.Orbits
import TopComb.TransformationGroups.SmoothActions.SingularStrata
import TopComb.TransformationGroups.SmoothActions.SliceRepresentation
import TopComb.TransformationGroups.SmoothActions.SliceTheorem
import TopComb.TransformationGroups.SmoothActions.SmoothTube
import TopComb.TransformationGroups.SmoothActions.Strata
import TopComb.TransformationGroups.SmoothActions.Submanifold
import TopComb.TransformationGroups.SmoothActions.TwistedManifold

/-! Axiom audit of smooth actions of compact Lie groups, tom Dieck I.5 and I (9.9). -/

#check @TopComb.skewOperators
/--
info: 'TopComb.skewOperators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.skewOperators

#check @TopComb.finrank_skewOperators_le
/--
info: 'TopComb.finrank_skewOperators_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_skewOperators_le

#check @TopComb.smul_eq_self_of_isOpen
/--
info: 'TopComb.smul_eq_self_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_self_of_isOpen

#check @TopComb.finrank_subgroupModelSpace_bot
/--
info: 'TopComb.finrank_subgroupModelSpace_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_subgroupModelSpace_bot

#check @TopComb.finrank_le_of_injective_orthogonal
/--
info: 'TopComb.finrank_le_of_injective_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_le_of_injective_orthogonal

#check @TopComb.finrank_le_of_faithfulSMul
/--
info: 'TopComb.finrank_le_of_faithfulSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_le_of_faithfulSMul

#check @TopComb.NormalQuotient
/--
info: 'TopComb.NormalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalQuotient

#check @TopComb.mkNormalQuotient
/--
info: 'TopComb.mkNormalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkNormalQuotient

#check @TopComb.mkNormalQuotient_surjective
/--
info: 'TopComb.mkNormalQuotient_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkNormalQuotient_surjective

#check @TopComb.mkNormalQuotient_eq_zero_iff
/--
info: 'TopComb.mkNormalQuotient_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkNormalQuotient_eq_zero_iff

#check @TopComb.smul_mkNormalQuotient
/--
info: 'TopComb.smul_mkNormalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mkNormalQuotient

#check @TopComb.finrank_normalQuotient_add
/--
info: 'TopComb.finrank_normalQuotient_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_normalQuotient_add

#check @TopComb.isOpenQuotientMap_mkNormalQuotient
/--
info: 'TopComb.isOpenQuotientMap_mkNormalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_mkNormalQuotient

#check @TopComb.IsConjugatePair
/--
info: 'TopComb.IsConjugatePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair

#check @TopComb.isConjugatePair_of_equiv
/--
info: 'TopComb.isConjugatePair_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_of_equiv

#check @TopComb.IsConjugatePair.symm
/--
info: 'TopComb.IsConjugatePair.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.symm

#check @TopComb.IsConjugatePair.trans
/--
info: 'TopComb.IsConjugatePair.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.trans

#check @TopComb.IsConjugatePair.finrank_eq
/--
info: 'TopComb.IsConjugatePair.finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.finrank_eq

#check @TopComb.IsConjugatePair.fixedVectorSubspace_eq_bot
/--
info: 'TopComb.IsConjugatePair.fixedVectorSubspace_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.fixedVectorSubspace_eq_bot

#check @TopComb.IsConjugatePair.normalQuotient
/--
info: 'TopComb.IsConjugatePair.normalQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.normalQuotient

#check @TopComb.orthogonalFixedVectors
/--
info: 'TopComb.orthogonalFixedVectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedVectors

#check @TopComb.fixedProjection
/--
info: 'TopComb.fixedProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProjection

#check @TopComb.fixedProjection_coe
/--
info: 'TopComb.fixedProjection_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProjection_coe

#check @TopComb.fixedProjection_smul
/--
info: 'TopComb.fixedProjection_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedProjection_smul

#check @TopComb.fixedVectorSubspace_normalQuotient_orthogonal
/--
info: 'TopComb.fixedVectorSubspace_normalQuotient_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedVectorSubspace_normalQuotient_orthogonal

#check @TopComb.NormalRepresentation
/--
info: 'TopComb.NormalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalRepresentation

#check @TopComb.isConjugatePair_orbitNormalSpace_smul
/--
info: 'TopComb.isConjugatePair_orbitNormalSpace_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_orbitNormalSpace_smul

#check @TopComb.isConjugatePair_normalRepresentation_smul
/--
info: 'TopComb.isConjugatePair_normalRepresentation_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_normalRepresentation_smul

#check @TopComb.IsSmoothTube.isConjugatePair_orbitNormalSpace
/--
info: 'TopComb.IsSmoothTube.isConjugatePair_orbitNormalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isConjugatePair_orbitNormalSpace

#check @TopComb.IsSmoothTube.isConjugatePair_apply_mk
/--
info: 'TopComb.IsSmoothTube.isConjugatePair_apply_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isConjugatePair_apply_mk

#check @TopComb.normalStratum
/--
info: 'TopComb.normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalStratum

#check @TopComb.mem_normalStratum_iff
/--
info: 'TopComb.mem_normalStratum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalStratum_iff

#check @TopComb.IsConjugatePair.exists_map_conj_eq
/--
info: 'TopComb.IsConjugatePair.exists_map_conj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConjugatePair.exists_map_conj_eq

#check @TopComb.mem_pointsOfType_of_mem_normalStratum
/--
info: 'TopComb.mem_pointsOfType_of_mem_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfType_of_mem_normalStratum

#check @TopComb.IsSmoothTube.isConjugatePair_normalRepresentation
/--
info: 'TopComb.IsSmoothTube.isConjugatePair_normalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isConjugatePair_normalRepresentation

#check @TopComb.IsSmoothTube.apply_mk_mem_normalStratum_iff
/--
info: 'TopComb.IsSmoothTube.apply_mk_mem_normalStratum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.apply_mk_mem_normalStratum_iff

#check @TopComb.eventually_isConjugatePair_normalRepresentation
/--
info: 'TopComb.eventually_isConjugatePair_normalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_isConjugatePair_normalRepresentation

#check @TopComb.fixedVectorSubspace_normalRepresentation
/--
info: 'TopComb.fixedVectorSubspace_normalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedVectorSubspace_normalRepresentation

#check @TopComb.isClopen_normalStratum
/--
info: 'TopComb.isClopen_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_normalStratum

#check @TopComb.IsSmoothTube.finrank_fixedVectorSubspace_add
/--
info: 'TopComb.IsSmoothTube.finrank_fixedVectorSubspace_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.finrank_fixedVectorSubspace_add

#check @TopComb.finrank_add_le_of_mem_normalStratum
/--
info: 'TopComb.finrank_add_le_of_mem_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_add_le_of_mem_normalStratum

#check @TopComb.exists_isOrbitChart_normalStratum
/--
info: 'TopComb.exists_isOrbitChart_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOrbitChart_normalStratum

#check @TopComb.StratumModelSpace
/--
info: 'TopComb.StratumModelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StratumModelSpace

#check @TopComb.isOrbitAtlas_normalStratum
/--
info: 'TopComb.isOrbitAtlas_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitAtlas_normalStratum

#check @TopComb.normalStratumChartedSpace
/--
info: 'TopComb.normalStratumChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalStratumChartedSpace

#check @TopComb.isOrbitProjection_normalStratum
/--
info: 'TopComb.isOrbitProjection_normalStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitProjection_normalStratum

#check @TopComb.normalStratumOrbitChartedSpace
/--
info: 'TopComb.normalStratumOrbitChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalStratumOrbitChartedSpace

#check @TopComb.exists_diffeomorph_opens
/--
info: 'TopComb.exists_diffeomorph_opens' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_diffeomorph_opens

#check @TopComb.IsOrbitAtlas
/--
info: 'TopComb.IsOrbitAtlas' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas

#check @TopComb.IsOrbitProjection
/--
info: 'TopComb.IsOrbitProjection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitProjection

#check @TopComb.IsOrbitAtlas.totalChartedSpace
/--
info: 'TopComb.IsOrbitAtlas.totalChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.totalChartedSpace

#check @TopComb.IsOrbitAtlas.isManifold_total
/--
info: 'TopComb.IsOrbitAtlas.isManifold_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.isManifold_total

#check @TopComb.IsOrbitAtlas.isLocalDiffeomorph_total
/--
info: 'TopComb.IsOrbitAtlas.isLocalDiffeomorph_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.isLocalDiffeomorph_total

#check @TopComb.IsOrbitAtlas.contMDiff_total_iff
/--
info: 'TopComb.IsOrbitAtlas.contMDiff_total_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.contMDiff_total_iff

#check @TopComb.IsOrbitAtlas.contMDiffSMul_total
/--
info: 'TopComb.IsOrbitAtlas.contMDiffSMul_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.contMDiffSMul_total

#check @TopComb.IsOrbitAtlas.proj_apply
/--
info: 'TopComb.IsOrbitAtlas.proj_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.proj_apply

#check @TopComb.IsOrbitAtlas.proj_apply_eq_iff
/--
info: 'TopComb.IsOrbitAtlas.proj_apply_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.proj_apply_eq_iff

#check @TopComb.IsOrbitAtlas.isOpenEmbedding_base
/--
info: 'TopComb.IsOrbitAtlas.isOpenEmbedding_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.isOpenEmbedding_base

#check @TopComb.IsOrbitAtlas.cover_base
/--
info: 'TopComb.IsOrbitAtlas.cover_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.cover_base

#check @TopComb.IsOrbitAtlas.exists_transition_base
/--
info: 'TopComb.IsOrbitAtlas.exists_transition_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.exists_transition_base

#check @TopComb.IsOrbitAtlas.baseChartedSpace
/--
info: 'TopComb.IsOrbitAtlas.baseChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.baseChartedSpace

#check @TopComb.IsOrbitAtlas.isManifold_base
/--
info: 'TopComb.IsOrbitAtlas.isManifold_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.isManifold_base

#check @TopComb.IsOrbitAtlas.isLocalDiffeomorph_base
/--
info: 'TopComb.IsOrbitAtlas.isLocalDiffeomorph_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.isLocalDiffeomorph_base

#check @TopComb.IsOrbitAtlas.contMDiff_proj
/--
info: 'TopComb.IsOrbitAtlas.contMDiff_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.contMDiff_proj

#check @TopComb.IsOrbitAtlas.exists_trivialization
/--
info: 'TopComb.IsOrbitAtlas.exists_trivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitAtlas.exists_trivialization

#check @TopComb.IsOrbitChart
/--
info: 'TopComb.IsOrbitChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrbitChart

#check @TopComb.isOrbitAtlas_orbitCharts
/--
info: 'TopComb.isOrbitAtlas_orbitCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitAtlas_orbitCharts

#check @TopComb.isSmoothEmbedding_subtype_val_of_orbitCharts
/--
info: 'TopComb.isSmoothEmbedding_subtype_val_of_orbitCharts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEmbedding_subtype_val_of_orbitCharts

#check @TopComb.orbitImage
/--
info: 'TopComb.orbitImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitImage

#check @TopComb.orbitProjection
/--
info: 'TopComb.orbitProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProjection

#check @TopComb.isOrbitProjection_orbitProjection
/--
info: 'TopComb.isOrbitProjection_orbitProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitProjection_orbitProjection

#check @TopComb.TwistedProduct.fixedInclusion
/--
info: 'TopComb.TwistedProduct.fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.fixedInclusion

#check @TopComb.TwistedProduct.fixedInclusion_mk
/--
info: 'TopComb.TwistedProduct.fixedInclusion_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.fixedInclusion_mk

#check @TopComb.TwistedProduct.fixedInclusion_smul
/--
info: 'TopComb.TwistedProduct.fixedInclusion_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.fixedInclusion_smul

#check @TopComb.TwistedProduct.fixedRetraction
/--
info: 'TopComb.TwistedProduct.fixedRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.fixedRetraction

#check @TopComb.TwistedProduct.leftInverse_fixedRetraction
/--
info: 'TopComb.TwistedProduct.leftInverse_fixedRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.leftInverse_fixedRetraction

#check @TopComb.TwistedProduct.contMDiff_fixedInclusion
/--
info: 'TopComb.TwistedProduct.contMDiff_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_fixedInclusion

#check @TopComb.TwistedProduct.contMDiff_fixedRetraction
/--
info: 'TopComb.TwistedProduct.contMDiff_fixedRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_fixedRetraction

#check @TopComb.IsSmoothTube.isEmbedding_comp_fixedInclusion
/--
info: 'TopComb.IsSmoothTube.isEmbedding_comp_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isEmbedding_comp_fixedInclusion

#check @TopComb.IsSmoothTube.isImmersion_comp_fixedInclusion
/--
info: 'TopComb.IsSmoothTube.isImmersion_comp_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isImmersion_comp_fixedInclusion

#check @TopComb.finrank_eq_of_continuousMulEquiv
/--
info: 'TopComb.finrank_eq_of_continuousMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_eq_of_continuousMulEquiv

#check @TopComb.finiteIndex_iff_finrank_quotientModelSpace_eq_zero
/--
info: 'TopComb.finiteIndex_iff_finrank_quotientModelSpace_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_iff_finrank_quotientModelSpace_eq_zero

#check @TopComb.finiteIndex_subgroupOf_iff_finrank_eq
/--
info: 'TopComb.finiteIndex_subgroupOf_iff_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_subgroupOf_iff_finrank_eq

#check @TopComb.isSingularOrbit_iff_finrank_lt
/--
info: 'TopComb.isSingularOrbit_iff_finrank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularOrbit_iff_finrank_lt

#check @TopComb.IsSingularOrbit.of_mem_pointsOfType
/--
info: 'TopComb.IsSingularOrbit.of_mem_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSingularOrbit.of_mem_pointsOfType

#check @TopComb.ofQuotientStabilizer_smul_and_range
/--
info: 'TopComb.ofQuotientStabilizer_smul_and_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofQuotientStabilizer_smul_and_range

#check @TopComb.isClosed_stabilizer_of_contMDiffSMul
/--
info: 'TopComb.isClosed_stabilizer_of_contMDiffSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_stabilizer_of_contMDiffSMul

#check @TopComb.finrank_lieSubalgebraOfSubgroup_stabilizer
/--
info: 'TopComb.finrank_lieSubalgebraOfSubgroup_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_lieSubalgebraOfSubgroup_stabilizer

#check @TopComb.finrank_orbitTangent_add_finrank_stabilizer
/--
info: 'TopComb.finrank_orbitTangent_add_finrank_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orbitTangent_add_finrank_stabilizer

#check @TopComb.finrank_quotientModelSpace_stabilizer
/--
info: 'TopComb.finrank_quotientModelSpace_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_quotientModelSpace_stabilizer

#check @TopComb.isImmersion_ofQuotientStabilizer
/--
info: 'TopComb.isImmersion_ofQuotientStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isImmersion_ofQuotientStabilizer

#check @TopComb.isSmoothEmbedding_ofQuotientStabilizer
/--
info: 'TopComb.isSmoothEmbedding_ofQuotientStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothEmbedding_ofQuotientStabilizer

#check @TopComb.finite_orbit_orthogonalOp_of_le
/--
info: 'TopComb.finite_orbit_orthogonalOp_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbit_orthogonalOp_of_le

#check @TopComb.finrank_fixedVectorSubspace_add_two_le
/--
info: 'TopComb.finrank_fixedVectorSubspace_add_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedVectorSubspace_add_two_le

#check @TopComb.add_two_le_of_isSingularOrbit
/--
info: 'TopComb.add_two_le_of_isSingularOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_two_le_of_isSingularOrbit

#check @TopComb.IsSmoothTube.contMDiff_mk_one
/--
info: 'TopComb.IsSmoothTube.contMDiff_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.contMDiff_mk_one

#check @TopComb.IsSmoothTube.surjective_mfderiv_smul
/--
info: 'TopComb.IsSmoothTube.surjective_mfderiv_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.surjective_mfderiv_smul

#check @TopComb.IsSmoothTube.finrank_add
/--
info: 'TopComb.IsSmoothTube.finrank_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.finrank_add

#check @TopComb.IsSmoothTube.isLocalDiffeomorph_mk_one
/--
info: 'TopComb.IsSmoothTube.isLocalDiffeomorph_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isLocalDiffeomorph_mk_one

#check @TopComb.IsSmoothTube.exists_equiv_orbitNormalSpace
/--
info: 'TopComb.IsSmoothTube.exists_equiv_orbitNormalSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_equiv_orbitNormalSpace

#check @TopComb.IsSmoothTube.exists_equivariant_equiv
/--
info: 'TopComb.IsSmoothTube.exists_equivariant_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_equivariant_equiv

#check @TopComb.orbitTangentSubspace_eq_bot
/--
info: 'TopComb.orbitTangentSubspace_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTangentSubspace_eq_bot

#check @TopComb.IsSmoothTube.exists_equiv_tangentSpace
/--
info: 'TopComb.IsSmoothTube.exists_equiv_tangentSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_equiv_tangentSpace

#check @TopComb.exists_linearization
/--
info: 'TopComb.exists_linearization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_linearization

#check @TopComb.exists_isSmoothTube
/--
info: 'TopComb.exists_isSmoothTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSmoothTube

#check @TopComb.orthogonalDistribMulAction
/--
info: 'TopComb.orthogonalDistribMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalDistribMulAction

#check @TopComb.smulCommClass_orthogonalDistribMulAction
/--
info: 'TopComb.smulCommClass_orthogonalDistribMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_orthogonalDistribMulAction

#check @TopComb.isSmoothSubgroupAction_orthogonal
/--
info: 'TopComb.isSmoothSubgroupAction_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubgroupAction_orthogonal

#check @TopComb.IsSmoothTube
/--
info: 'TopComb.IsSmoothTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube

#check @TopComb.IsSmoothTube.contMDiff
/--
info: 'TopComb.IsSmoothTube.contMDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.contMDiff

#check @TopComb.IsSmoothTube.isOpenEmbedding
/--
info: 'TopComb.IsSmoothTube.isOpenEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isOpenEmbedding

#check @TopComb.IsSmoothTube.apply_mk
/--
info: 'TopComb.IsSmoothTube.apply_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.apply_mk

#check @TopComb.IsSmoothTube.image
/--
info: 'TopComb.IsSmoothTube.image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.image

#check @TopComb.IsSmoothTube.exists_diffeomorph
/--
info: 'TopComb.IsSmoothTube.exists_diffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_diffeomorph

#check @TopComb.IsSmoothTube.smul_mem_image
/--
info: 'TopComb.IsSmoothTube.smul_mem_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.smul_mem_image

#check @TopComb.IsSmoothTube.stabilizer_apply_mk_one
/--
info: 'TopComb.IsSmoothTube.stabilizer_apply_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.stabilizer_apply_mk_one

#check @TopComb.isSmoothTube_of_diffeomorph
/--
info: 'TopComb.isSmoothTube_of_diffeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothTube_of_diffeomorph

#check @TopComb.surjective_mfderiv_smul_of_one
/--
info: 'TopComb.surjective_mfderiv_smul_of_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_mfderiv_smul_of_one

#check @TopComb.isSmoothTube_lift
/--
info: 'TopComb.isSmoothTube_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothTube_lift

#check @TopComb.fixedVectorSubspace
/--
info: 'TopComb.fixedVectorSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedVectorSubspace

#check @TopComb.mem_fixedVectorSubspace
/--
info: 'TopComb.mem_fixedVectorSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedVectorSubspace

#check @TopComb.IsSmoothTube.exists_isLocalDiffeomorphAt_prod
/--
info: 'TopComb.IsSmoothTube.exists_isLocalDiffeomorphAt_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.exists_isLocalDiffeomorphAt_prod

#check @TopComb.IsSmoothTube.apply_mk_mem_pointsOfType_iff
/--
info: 'TopComb.IsSmoothTube.apply_mk_mem_pointsOfType_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.apply_mk_mem_pointsOfType_iff

#check @TopComb.IsSmoothTube.isSubmanifoldAt_pointsOfType
/--
info: 'TopComb.IsSmoothTube.isSubmanifoldAt_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothTube.isSubmanifoldAt_pointsOfType

#check @TopComb.isSmoothSubmanifold_pointsOfType
/--
info: 'TopComb.isSmoothSubmanifold_pointsOfType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubmanifold_pointsOfType

#check @TopComb.isClosed_fixedPoints_of_contMDiffSMul
/--
info: 'TopComb.isClosed_fixedPoints_of_contMDiffSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedPoints_of_contMDiffSMul

#check @TopComb.isSmoothSubmanifold_fixedPoints
/--
info: 'TopComb.isSmoothSubmanifold_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubmanifold_fixedPoints

#check @TopComb.IsSubmanifoldAt
/--
info: 'TopComb.IsSubmanifoldAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt

#check @TopComb.IsSmoothSubmanifold
/--
info: 'TopComb.IsSmoothSubmanifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothSubmanifold

#check @TopComb.isSubmanifoldAt_submodule
/--
info: 'TopComb.isSubmanifoldAt_submodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmanifoldAt_submodule

#check @TopComb.isSubmanifoldAt_prod
/--
info: 'TopComb.isSubmanifoldAt_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSubmanifoldAt_prod

#check @TopComb.IsSubmanifoldAt.congr
/--
info: 'TopComb.IsSubmanifoldAt.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.congr

#check @TopComb.IsSubmanifoldAt.eventually
/--
info: 'TopComb.IsSubmanifoldAt.eventually' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.eventually

#check @TopComb.IsSubmanifoldAt.of_isLocalDiffeomorphAt
/--
info: 'TopComb.IsSubmanifoldAt.of_isLocalDiffeomorphAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.of_isLocalDiffeomorphAt

#check @TopComb.IsSubmanifoldAt.dim_unique
/--
info: 'TopComb.IsSubmanifoldAt.dim_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.dim_unique

#check @TopComb.IsSubmanifoldAt.dim_le_finrank
/--
info: 'TopComb.IsSubmanifoldAt.dim_le_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSubmanifoldAt.dim_le_finrank

#check @TopComb.SubgroupModelSpace
/--
info: 'TopComb.SubgroupModelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupModelSpace

#check @TopComb.subgroupChartedSpace
/--
info: 'TopComb.subgroupChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupChartedSpace

#check @TopComb.lieGroup_subgroupChartedSpace
/--
info: 'TopComb.lieGroup_subgroupChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieGroup_subgroupChartedSpace

#check @TopComb.contMDiff_subgroup_val
/--
info: 'TopComb.contMDiff_subgroup_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_subgroup_val

#check @TopComb.IsSmoothSubgroupAction
/--
info: 'TopComb.IsSmoothSubgroupAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSmoothSubgroupAction

#check @TopComb.isSmoothSubgroupAction_restrict
/--
info: 'TopComb.isSmoothSubgroupAction_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubgroupAction_restrict

#check @TopComb.isSmoothSubgroupAction_linear
/--
info: 'TopComb.isSmoothSubgroupAction_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSmoothSubgroupAction_linear

#check @TopComb.TwistedProduct.SmoothModelSpace
/--
info: 'TopComb.TwistedProduct.SmoothModelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.SmoothModelSpace

#check @TopComb.TwistedProduct.contMDiffSMul_prod
/--
info: 'TopComb.TwistedProduct.contMDiffSMul_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiffSMul_prod

#check @TopComb.TwistedProduct.properSMul_prod
/--
info: 'TopComb.TwistedProduct.properSMul_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.properSMul_prod

#check @TopComb.TwistedProduct.smoothChartedSpace
/--
info: 'TopComb.TwistedProduct.smoothChartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.smoothChartedSpace

#check @TopComb.TwistedProduct.isManifold_smooth
/--
info: 'TopComb.TwistedProduct.isManifold_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isManifold_smooth

#check @TopComb.TwistedProduct.t2Space_smooth
/--
info: 'TopComb.TwistedProduct.t2Space_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.t2Space_smooth

#check @TopComb.TwistedProduct.isSubmersion_mk'
/--
info: 'TopComb.TwistedProduct.isSubmersion_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isSubmersion_mk'

#check @TopComb.TwistedProduct.contMDiff_mk'
/--
info: 'TopComb.TwistedProduct.contMDiff_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_mk'

#check @TopComb.TwistedProduct.mk'_surjective
/--
info: 'TopComb.TwistedProduct.mk'_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.mk'_surjective

#check @TopComb.TwistedProduct.contMDiff_iff_comp_mk'
/--
info: 'TopComb.TwistedProduct.contMDiff_iff_comp_mk'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_iff_comp_mk'

#check @TopComb.TwistedProduct.contMDiffSMul_smooth
/--
info: 'TopComb.TwistedProduct.contMDiffSMul_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiffSMul_smooth

#check @TopComb.TwistedProduct.finrank_smoothModelSpace_add
/--
info: 'TopComb.TwistedProduct.finrank_smoothModelSpace_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.finrank_smoothModelSpace_add

#check @TopComb.TwistedProduct.isSubmersion_twistedProj
/--
info: 'TopComb.TwistedProduct.isSubmersion_twistedProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.isSubmersion_twistedProj

#check @TopComb.TwistedProduct.contMDiff_map
/--
info: 'TopComb.TwistedProduct.contMDiff_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedProduct.contMDiff_map
