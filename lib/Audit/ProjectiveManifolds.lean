module

import TopComb.TransformationGroups.ProjectiveManifolds.GrassmannAtlas
import TopComb.TransformationGroups.ProjectiveManifolds.HyperbolicMetric

/-!
# Audit: Grassmann manifolds and the hyperbolic quadric as manifolds

The axioms used by the results behind the manifold structures in Chapter I, Section 2, of
T. tom Dieck, *Transformation Groups*: the atlas of the Grassmann manifolds, the charts `Hom(P, Q)`
and the action of the general linear group, and the Riemannian metric and the isometry group of the
hyperbolic quadric.
-/

/-! ### `TopComb.TransformationGroups.ProjectiveManifolds.GrassmannAtlas` -/

#check @TopComb.frameSpan_eq_coordPlane_iff
/-- info: 'TopComb.frameSpan_eq_coordPlane_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.frameSpan_eq_coordPlane_iff

#check @TopComb.coordPlane_injective
/-- info: 'TopComb.coordPlane_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coordPlane_injective

#check @TopComb.exists_mem_range_coordPlane
/-- info: 'TopComb.exists_mem_range_coordPlane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_range_coordPlane

#check @TopComb.contDiffAt_frameCoords
/-- info: 'TopComb.contDiffAt_frameCoords'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiffAt_frameCoords

#check @TopComb.isOpenEmbedding_coordPlane
/-- info: 'TopComb.isOpenEmbedding_coordPlane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_coordPlane

#check @TopComb.grassmannChart
/-- info: 'TopComb.grassmannChart'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannChart

#check @TopComb.grassmannChart_frameSpan
/-- info: 'TopComb.grassmannChart_frameSpan'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannChart_frameSpan

#check @TopComb.grassmannChartedSpace
/-- info: 'TopComb.grassmannChartedSpace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.grassmannChartedSpace

#check @TopComb.isManifold_finiteGrassmannian
/-- info: 'TopComb.isManifold_finiteGrassmannian'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_finiteGrassmannian

#check @TopComb.isManifold_real_finiteGrassmannian
/-- info: 'TopComb.isManifold_real_finiteGrassmannian'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_real_finiteGrassmannian

#check @TopComb.contMDiffAt_of_eventually_eq_frameSpan
/-- info: 'TopComb.contMDiffAt_of_eventually_eq_frameSpan'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_of_eventually_eq_frameSpan

#check @TopComb.exists_contMDiffAt_frame
/-- info: 'TopComb.exists_contMDiffAt_frame'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contMDiffAt_frame

#check @TopComb.contMDiffConstSMul_finiteGrassmannian
/-- info: 'TopComb.contMDiffConstSMul_finiteGrassmannian'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffConstSMul_finiteGrassmannian

#check @TopComb.contMDiffSMul_finiteGrassmannian
/-- info: 'TopComb.contMDiffSMul_finiteGrassmannian'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_finiteGrassmannian

#check @TopComb.isLocalDiffeomorph_coordPlane
/-- info: 'TopComb.isLocalDiffeomorph_coordPlane'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_coordPlane

#check @TopComb.complementGraph
/-- info: 'TopComb.complementGraph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complementGraph

#check @TopComb.mem_complementGraph_iff
/-- info: 'TopComb.mem_complementGraph_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_complementGraph_iff

#check @TopComb.range_complementGraph
/-- info: 'TopComb.range_complementGraph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_complementGraph

#check @TopComb.exists_complementGraph_eq_smul
/-- info: 'TopComb.exists_complementGraph_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complementGraph_eq_smul

#check @TopComb.isLocalDiffeomorph_complementGraph
/-- info: 'TopComb.isLocalDiffeomorph_complementGraph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocalDiffeomorph_complementGraph

#check @TopComb.isOpenEmbedding_complementGraph
/-- info: 'TopComb.isOpenEmbedding_complementGraph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_complementGraph

/-! ### `TopComb.TransformationGroups.ProjectiveManifolds.HyperbolicMetric` -/

#check @TopComb.lorentzSheetHomeomorph
/-- info: 'TopComb.lorentzSheetHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheetHomeomorph

#check @TopComb.isManifold_lorentzSheet
/-- info: 'TopComb.isManifold_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifold_lorentzSheet

#check @TopComb.contMDiff_coe_lorentzSheet
/-- info: 'TopComb.contMDiff_coe_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_coe_lorentzSheet

#check @TopComb.contMDiff_lorentzSheet_iff
/-- info: 'TopComb.contMDiff_lorentzSheet_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_lorentzSheet_iff

#check @TopComb.range_lorentzSheetTangentMap
/-- info: 'TopComb.range_lorentzSheetTangentMap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_lorentzSheetTangentMap

#check @TopComb.lorentzForm_tangentMap_self_pos
/-- info: 'TopComb.lorentzForm_tangentMap_self_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzForm_tangentMap_self_pos

#check @TopComb.lorentzSheetMetric
/-- info: 'TopComb.lorentzSheetMetric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lorentzSheetMetric

#check @TopComb.isContMDiffRiemannianBundle_lorentzSheet
/-- info: 'TopComb.isContMDiffRiemannianBundle_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContMDiffRiemannianBundle_lorentzSheet

#check @TopComb.inner_lorentzSheet
/-- info: 'TopComb.inner_lorentzSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_lorentzSheet

#check @TopComb.inner_mfderiv_orthochronousSheet_smul
/-- info: 'TopComb.inner_mfderiv_orthochronousSheet_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_mfderiv_orthochronousSheet_smul

#check @TopComb.orthochronousIsometryHom_injective
/-- info: 'TopComb.orthochronousIsometryHom_injective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthochronousIsometryHom_injective

#check @TopComb.orthochronousIsometryHom_surjective
/-- info: 'TopComb.orthochronousIsometryHom_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthochronousIsometryHom_surjective

#check @TopComb.orthochronousIsometryEquiv
/-- info: 'TopComb.orthochronousIsometryEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthochronousIsometryEquiv

#check @TopComb.coe_orthochronousIsometryEquiv_apply
/-- info: 'TopComb.coe_orthochronousIsometryEquiv_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_orthochronousIsometryEquiv_apply
