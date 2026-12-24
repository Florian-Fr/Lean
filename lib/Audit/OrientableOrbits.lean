module

import TopComb.Cech.DoubleCoverBoundary
import TopComb.TransformationGroups.OrientableOrbitsExceptional
import TopComb.TransformationGroups.OrientableOrbitsSingular

/-! # Axiom audit of the library: double covers and the orientability of orbits

Prints the statements on spaces with only trivial double covers and on the orientability of orbits
used for Theorem IV.4.4, Corollary IV.4.5 and Exercise IV.10 of Bredon's *Introduction to Compact
Transformation Groups*, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrientableOrbits.lean`. -/

#check TopComb.Cech.IsSheetData
/-- info: 'TopComb.Cech.IsSheetData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetData

#check TopComb.Cech.IsSheetSection
/-- info: 'TopComb.Cech.IsSheetSection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetSection

#check TopComb.Cech.TrivialDoubleCoversOn
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn

#check TopComb.Cech.IsSheetData.mono
/-- info: 'TopComb.Cech.IsSheetData.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetData.mono

#check TopComb.Cech.IsSheetSection.eventually_sub_eq
/-- info: 'TopComb.Cech.IsSheetSection.eventually_sub_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetSection.eventually_sub_eq

#check TopComb.Cech.eq_of_eventually_eq
/-- info: 'TopComb.Cech.eq_of_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_eventually_eq

#check TopComb.Cech.TrivialDoubleCoversOn.of_extension
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.of_extension

#check TopComb.Cech.TrivialDoubleCoversOn.union
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.union

#check TopComb.Cech.TrivialDoubleCoversOn.of_isOpenQuotientMap
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.of_isOpenQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.of_isOpenQuotientMap

#check TopComb.Cech.TrivialDoubleCoversOn.image
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.image

#check TopComb.Cech.TrivialDoubleCoversOn.of_image
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.of_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.of_image

#check TopComb.Cech.IsGen
/-- info: 'TopComb.Cech.IsGen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGen

#check TopComb.Cech.genSign
/-- info: 'TopComb.Cech.genSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.genSign

#check TopComb.Cech.genSign_self
/-- info: 'TopComb.Cech.genSign_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.genSign_self

#check TopComb.Cech.eq_of_genSign_eq_zero
/-- info: 'TopComb.Cech.eq_of_genSign_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_of_genSign_eq_zero

#check TopComb.Cech.genSign_map
/-- info: 'TopComb.Cech.genSign_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.genSign_map

#check TopComb.Cech.IsGen.neg
/-- info: 'TopComb.Cech.IsGen.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGen.neg

#check TopComb.Cech.IsGen.map
/-- info: 'TopComb.Cech.IsGen.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGen.map

#check TopComb.Cech.isGen_symm_one
/-- info: 'TopComb.Cech.isGen_symm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isGen_symm_one

#check TopComb.Cech.genSign_add
/-- info: 'TopComb.Cech.genSign_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.genSign_add

#check TopComb.Cech.genSign_neg_self
/-- info: 'TopComb.Cech.genSign_neg_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.genSign_neg_self

#check TopComb.Cech.intCompact
/-- info: 'TopComb.Cech.intCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intCompact

#check TopComb.Cech.extendEquiv
/-- info: 'TopComb.Cech.extendEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendEquiv

#check TopComb.Cech.extendEquiv_trans
/-- info: 'TopComb.Cech.extendEquiv_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendEquiv_trans

#check TopComb.Cech.extendEquiv_self
/-- info: 'TopComb.Cech.extendEquiv_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.extendEquiv_self

#check TopComb.Cech.intCellEquiv
/-- info: 'TopComb.Cech.intCellEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.intCellEquiv

#check TopComb.Cech.relSign
/-- info: 'TopComb.Cech.relSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSign

#check TopComb.Cech.symm_extendEquiv_trans
/-- info: 'TopComb.Cech.symm_extendEquiv_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.symm_extendEquiv_trans

#check TopComb.Cech.relSign_eq
/-- info: 'TopComb.Cech.relSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSign_eq

#check TopComb.Cech.eventually_relSign_eq
/-- info: 'TopComb.Cech.eventually_relSign_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_relSign_eq

#check TopComb.Cech.relSign_add
/-- info: 'TopComb.Cech.relSign_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSign_add

#check TopComb.Cech.relSign_self
/-- info: 'TopComb.Cech.relSign_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSign_self

#check TopComb.Cech.relSign_extendEquiv
/-- info: 'TopComb.Cech.relSign_extendEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.relSign_extendEquiv

#check TopComb.Cech.isOrientable_of_isSheetSection
/-- info: 'TopComb.Cech.isOrientable_of_isSheetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_isSheetSection

#check TopComb.Cech.TrivialDoubleCoversOn.isOrientable
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.isOrientable

#check TopComb.Cech.ActsTrivially
/-- info: 'TopComb.Cech.ActsTrivially' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsTrivially

#check TopComb.Cech.apply_apply_of_leftInverse
/-- info: 'TopComb.Cech.apply_apply_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.apply_apply_of_leftInverse

#check TopComb.Cech.cohomologyMap_onePointCongr_trans
/-- info: 'TopComb.Cech.cohomologyMap_onePointCongr_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_onePointCongr_trans

#check TopComb.Cech.actsTrivially_refl
/-- info: 'TopComb.Cech.actsTrivially_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.actsTrivially_refl

#check TopComb.Cech.ActsTrivially.trans
/-- info: 'TopComb.Cech.ActsTrivially.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsTrivially.trans

#check TopComb.Cech.ActsTrivially.of_trans
/-- info: 'TopComb.Cech.ActsTrivially.of_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsTrivially.of_trans

#check TopComb.Cech.actsTrivially_trans_self
/-- info: 'TopComb.Cech.actsTrivially_trans_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.actsTrivially_trans_self

#check TopComb.Cech.not_actsTrivially
/-- info: 'TopComb.Cech.not_actsTrivially' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.not_actsTrivially

#check TopComb.Cech.ActsTrivially.of_isOpen
/-- info: 'TopComb.Cech.ActsTrivially.of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsTrivially.of_isOpen

#check TopComb.Cech.IsLiftGen
/-- info: 'TopComb.Cech.IsLiftGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLiftGen

#check TopComb.Cech.IsLiftGen.extendMap_eq
/-- info: 'TopComb.Cech.IsLiftGen.extendMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLiftGen.extendMap_eq

#check TopComb.Cech.IsLiftGen.image
/-- info: 'TopComb.Cech.IsLiftGen.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLiftGen.image

#check TopComb.Cech.isOrientable_of_deck
/-- info: 'TopComb.Cech.isOrientable_of_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isOrientable_of_deck

#check TopComb.Cech.ActsBy
/-- info: 'TopComb.Cech.ActsBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy

#check TopComb.Cech.actsBy_one_iff
/-- info: 'TopComb.Cech.actsBy_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.actsBy_one_iff

#check TopComb.Cech.ActsBy.trans
/-- info: 'TopComb.Cech.ActsBy.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy.trans

#check TopComb.Cech.ActsBy.eq_one
/-- info: 'TopComb.Cech.ActsBy.eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ActsBy.eq_one

#check TopComb.Cech.IsometryLift
/-- info: 'TopComb.Cech.IsometryLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsometryLift

#check TopComb.Cech.IsometryLift.actsBy_reflection
/-- info: 'TopComb.Cech.IsometryLift.actsBy_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsometryLift.actsBy_reflection

#check TopComb.Cech.IsometryLift.actsBy_det
/-- info: 'TopComb.Cech.IsometryLift.actsBy_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsometryLift.actsBy_det

#check TopComb.Cech.IsometryLift.actsTrivially_iff
/-- info: 'TopComb.Cech.IsometryLift.actsTrivially_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsometryLift.actsTrivially_iff

#check TopComb.Cech.sheetDomain
/-- info: 'TopComb.Cech.sheetDomain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sheetDomain

#check TopComb.Cech.IsSheetData.mem_sheetDomain
/-- info: 'TopComb.Cech.IsSheetData.mem_sheetDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetData.mem_sheetDomain

#check TopComb.Cech.IsSheetData.bundleCore
/-- info: 'TopComb.Cech.IsSheetData.bundleCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSheetData.bundleCore

#check TopComb.Cech.trivialDoubleCoversOn_univ_of_simplyConnected
/-- info: 'TopComb.Cech.trivialDoubleCoversOn_univ_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialDoubleCoversOn_univ_of_simplyConnected

#check TopComb.Cech.trivialDoubleCoversOn_of_starConvex
/-- info: 'TopComb.Cech.trivialDoubleCoversOn_of_starConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialDoubleCoversOn_of_starConvex

#check TopComb.Cech.trivialDoubleCoversOn_compl_submodule
/-- info: 'TopComb.Cech.trivialDoubleCoversOn_compl_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialDoubleCoversOn_compl_submodule

#check TopComb.Cech.isPreconnected_of_extension
/-- info: 'TopComb.Cech.isPreconnected_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isPreconnected_of_extension

#check TopComb.Cech.ConicalCharts
/-- info: 'TopComb.Cech.ConicalCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts

#check TopComb.Cech.ConicalCharts.mono
/-- info: 'TopComb.Cech.ConicalCharts.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts.mono

#check TopComb.Cech.isConnected_compl_submodule
/-- info: 'TopComb.Cech.isConnected_compl_submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isConnected_compl_submodule

#check TopComb.Cech.ConicalCharts.exists_isConnected
/-- info: 'TopComb.Cech.ConicalCharts.exists_isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts.exists_isConnected

#check TopComb.Cech.ConicalCharts.exists_trivialDoubleCoversOn
/-- info: 'TopComb.Cech.ConicalCharts.exists_trivialDoubleCoversOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts.exists_trivialDoubleCoversOn

#check TopComb.Cech.ConicalCharts.isPreconnected_diff
/-- info: 'TopComb.Cech.ConicalCharts.isPreconnected_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts.isPreconnected_diff

#check TopComb.Cech.ConicalCharts.trivialDoubleCoversOn_diff
/-- info: 'TopComb.Cech.ConicalCharts.trivialDoubleCoversOn_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ConicalCharts.trivialDoubleCoversOn_diff

#check TopComb.Cech.exists_isOpenEmbedding_compl_manifoldBoundary
/-- info: 'TopComb.Cech.exists_isOpenEmbedding_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isOpenEmbedding_compl_manifoldBoundary

#check TopComb.Cech.TrivialDoubleCoversOn.compl_manifoldBoundary
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.compl_manifoldBoundary

#check TopComb.Cech.isLocallyEuclidean_compl_manifoldBoundary
/-- info: 'TopComb.Cech.isLocallyEuclidean_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_compl_manifoldBoundary

#check TopComb.Cech.TrivialDoubleCoversOn.isOrientable_compl_manifoldBoundary
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.isOrientable_compl_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.isOrientable_compl_manifoldBoundary

#check TopComb.Smith.edgeCochain
/-- info: 'TopComb.Smith.edgeCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.edgeCochain

#check TopComb.Smith.vertexCochain
/-- info: 'TopComb.Smith.vertexCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.vertexCochain

#check TopComb.Smith.cochainHom_edgeCochain
/-- info: 'TopComb.Smith.cochainHom_edgeCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_edgeCochain

#check TopComb.Smith.cochainHom_vertexCochain
/-- info: 'TopComb.Smith.cochainHom_vertexCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_vertexCochain

#check TopComb.Smith.tupleEval_edgeCochain
/-- info: 'TopComb.Smith.tupleEval_edgeCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_edgeCochain

#check TopComb.Smith.tupleEval_vertexCochain
/-- info: 'TopComb.Smith.tupleEval_vertexCochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_vertexCochain

#check TopComb.Smith.tupleEval_d_edge
/-- info: 'TopComb.Smith.tupleEval_d_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_edge

#check TopComb.Smith.tupleEval_d_vertex
/-- info: 'TopComb.Smith.tupleEval_d_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_vertex

#check TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff
/-- info: 'TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff

#check TopComb.Cech.notMem_subnerve_empty
/-- info: 'TopComb.Cech.notMem_subnerve_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.notMem_subnerve_empty

#check TopComb.Cech.nerveCochains
/-- info: 'TopComb.Cech.nerveCochains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nerveCochains

#check TopComb.Cech.image_univ_mem_nerve
/-- info: 'TopComb.Cech.image_univ_mem_nerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.image_univ_mem_nerve

#check TopComb.Cech.TrivialDoubleCoversOn.subsingleton_cohomology_one
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.subsingleton_cohomology_one

#check TopComb.Cech.exists_cohomologyMap_eq_zero
/-- info: 'TopComb.Cech.exists_cohomologyMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_cohomologyMap_eq_zero

#check TopComb.Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one
/-- info: 'TopComb.Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one

#check TopComb.Cech.subsingleton_cohomology_one_iff
/-- info: 'TopComb.Cech.subsingleton_cohomology_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_one_iff

#check TopComb.IsSlice.exists_tubeChart
/-- info: 'TopComb.IsSlice.exists_tubeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_tubeChart

#check TopComb.stratumDim
/-- info: 'TopComb.stratumDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumDim

#check TopComb.stratumCodim
/-- info: 'TopComb.stratumCodim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumCodim

#check TopComb.stratumDim_eq
/-- info: 'TopComb.stratumDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumDim_eq

#check TopComb.isLocallyEuclideanAt_pointsOfType_iff
/-- info: 'TopComb.isLocallyEuclideanAt_pointsOfType_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_pointsOfType_iff

#check TopComb.stratumDim_eq_of_homeomorph
/-- info: 'TopComb.stratumDim_eq_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumDim_eq_of_homeomorph

#check TopComb.IsStrataChart
/-- info: 'TopComb.IsStrataChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart

#check TopComb.IsStrataChart.stratumCodim_eq
/-- info: 'TopComb.IsStrataChart.stratumCodim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.stratumCodim_eq

#check TopComb.IsStrataChart.stratumCodim_eq_of_mem
/-- info: 'TopComb.IsStrataChart.stratumCodim_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.stratumCodim_eq_of_mem

#check TopComb.IsStrataChart.orbitType_eq_of_mem
/-- info: 'TopComb.IsStrataChart.orbitType_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.orbitType_eq_of_mem

#check TopComb.IsStrataChart.mem_iff
/-- info: 'TopComb.IsStrataChart.mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.mem_iff

#check TopComb.IsStrataChart.exists_subset
/-- info: 'TopComb.IsStrataChart.exists_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.exists_subset

#check TopComb.stratumDim_smul
/-- info: 'TopComb.stratumDim_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumDim_smul

#check TopComb.exists_stratumDim_eq_add
/-- info: 'TopComb.exists_stratumDim_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stratumDim_eq_add

#check TopComb.finrank_orthogonalFixed_add_stratumCodim
/-- info: 'TopComb.finrank_orthogonalFixed_add_stratumCodim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_add_stratumCodim

#check TopComb.exists_strataChart
/-- info: 'TopComb.exists_strataChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strataChart

#check TopComb.conicalCharts_of_forall_isStrataChart
/-- info: 'TopComb.conicalCharts_of_forall_isStrataChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conicalCharts_of_forall_isStrataChart

#check TopComb.conicalCharts_preimage_lowDimComponents
/-- info: 'TopComb.conicalCharts_preimage_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conicalCharts_preimage_lowDimComponents

#check TopComb.trivialDoubleCoversOn_compl_lowDimComponents
/-- info: 'TopComb.trivialDoubleCoversOn_compl_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialDoubleCoversOn_compl_lowDimComponents

#check TopComb.trivialDoubleCoversOn_univ_of_isLocallySmooth
/-- info: 'TopComb.trivialDoubleCoversOn_univ_of_isLocallySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialDoubleCoversOn_univ_of_isLocallySmooth

#check TopComb.subsingleton_cohomology_compl_lowDimComponents
/-- info: 'TopComb.subsingleton_cohomology_compl_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_compl_lowDimComponents

#check TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_of_eq

#check TopComb.isOrientable_interior_compl_lowDimComponents
/-- info: 'TopComb.isOrientable_interior_compl_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_interior_compl_lowDimComponents

#check TopComb.exists_clm_mem_iff_eq_zero
/-- info: 'TopComb.exists_clm_mem_iff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_clm_mem_iff_eq_zero

#check TopComb.mem_sup_span_singleton
/-- info: 'TopComb.mem_sup_span_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sup_span_singleton

#check TopComb.IsStrataChart.eventually_le
/-- info: 'TopComb.IsStrataChart.eventually_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.eventually_le

#check TopComb.eventually_mem_of_stratumCodim_eq
/-- info: 'TopComb.eventually_mem_of_stratumCodim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_mem_of_stratumCodim_eq

#check TopComb.ColoursAt
/-- info: 'TopComb.ColoursAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoursAt

#check TopComb.ColoursNear
/-- info: 'TopComb.ColoursNear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoursNear

#check TopComb.ColoursAt.of_eventually_eq
/-- info: 'TopComb.ColoursAt.of_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoursAt.of_eventually_eq

#check TopComb.exists_stratumCodim_eq_zero
/-- info: 'TopComb.exists_stratumCodim_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stratumCodim_eq_zero

#check TopComb.isOpen_stratumCodim_le
/-- info: 'TopComb.isOpen_stratumCodim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_stratumCodim_le

#check TopComb.eventually_stratumCodim_eq_zero
/-- info: 'TopComb.eventually_stratumCodim_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_stratumCodim_eq_zero

#check TopComb.ColoursNear.exists_sub_eq_of_eq_one
/-- info: 'TopComb.ColoursNear.exists_sub_eq_of_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoursNear.exists_sub_eq_of_eq_one

#check TopComb.ColoursNear.exists_sub_eq
/-- info: 'TopComb.ColoursNear.exists_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColoursNear.exists_sub_eq

#check TopComb.exists_forall_coloursAt
/-- info: 'TopComb.exists_forall_coloursAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_coloursAt

#check TopComb.coloursNear_of_hyperplanes
/-- info: 'TopComb.coloursNear_of_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coloursNear_of_hyperplanes

#check TopComb.IsStrataChart.exists_finset_hyperplanes
/-- info: 'TopComb.IsStrataChart.exists_finset_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStrataChart.exists_finset_hyperplanes

#check TopComb.exists_coloursNear
/-- info: 'TopComb.exists_coloursNear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloursNear

#check TopComb.stratumCodim_ne_one
/-- info: 'TopComb.stratumCodim_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumCodim_ne_one

#check TopComb.isPrincipalOrbit_iff_stratumCodim_eq_zero
/-- info: 'TopComb.isPrincipalOrbit_iff_stratumCodim_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_iff_stratumCodim_eq_zero

#check TopComb.isPreconnected_setOf_stratumCodim_eq_zero
/-- info: 'TopComb.isPreconnected_setOf_stratumCodim_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_setOf_stratumCodim_eq_zero

#check TopComb.stratumCodim_ne_one_of_trivialDoubleCovers
/-- info: 'TopComb.stratumCodim_ne_one_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumCodim_ne_one_of_trivialDoubleCovers

#check TopComb.not_isSpecialExceptionalOrbit_of_trivialDoubleCovers
/-- info: 'TopComb.not_isSpecialExceptionalOrbit_of_trivialDoubleCovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isSpecialExceptionalOrbit_of_trivialDoubleCovers

#check TopComb.isPreconnected_setOf_isPrincipalOrbit_slice
/-- info: 'TopComb.isPreconnected_setOf_isPrincipalOrbit_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_setOf_isPrincipalOrbit_slice

#check TopComb.principalOrbits
/-- info: 'TopComb.principalOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.principalOrbits

#check TopComb.isLocallyEuclidean_principalOrbits
/-- info: 'TopComb.isLocallyEuclidean_principalOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_principalOrbits

#check TopComb.isOrientable_principalOrbits
/-- info: 'TopComb.isOrientable_principalOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_principalOrbits

#check TopComb.orthogonalIsometry
/-- info: 'TopComb.orthogonalIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalIsometry

#check TopComb.orthogonalIsometry_apply
/-- info: 'TopComb.orthogonalIsometry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalIsometry_apply

#check TopComb.exists_isOpen_forall_mem_of_smul_mem
/-- info: 'TopComb.exists_isOpen_forall_mem_of_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_forall_mem_of_smul_mem

#check TopComb.exists_isOpenEmbedding_quotientMapOfLE
/-- info: 'TopComb.exists_isOpenEmbedding_quotientMapOfLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_quotientMapOfLE

#check TopComb.sliceIsometry
/-- info: 'TopComb.sliceIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceIsometry

#check TopComb.sliceIsometry_apply
/-- info: 'TopComb.sliceIsometry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceIsometry_apply

#check TopComb.isometryLift_slice
/-- info: 'TopComb.isometryLift_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryLift_slice

#check TopComb.isometryLift_prod_slice
/-- info: 'TopComb.isometryLift_prod_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryLift_prod_slice

#check TopComb.isLocallyEuclidean_slice
/-- info: 'TopComb.isLocallyEuclidean_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclidean_slice

#check TopComb.isOrientable_slice
/-- info: 'TopComb.isOrientable_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_slice

#check TopComb.exists_kernel_slice
/-- info: 'TopComb.exists_kernel_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_kernel_slice

#check TopComb.det_orthogonalIsometry_eq_one
/-- info: 'TopComb.det_orthogonalIsometry_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_orthogonalIsometry_eq_one

#check TopComb.isOrientable_orbit_of_not_isSingularOrbit
/-- info: 'TopComb.isOrientable_orbit_of_not_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_orbit_of_not_isSingularOrbit

#check TopComb.isometryFixed
/-- info: 'TopComb.isometryFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometryFixed

#check TopComb.mem_isometryFixed
/-- info: 'TopComb.mem_isometryFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_isometryFixed

#check TopComb.det_linearIsometryEquiv_eq
/-- info: 'TopComb.det_linearIsometryEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.det_linearIsometryEquiv_eq

#check TopComb.exists_stratumCodim_lt
/-- info: 'TopComb.exists_stratumCodim_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stratumCodim_lt

#check TopComb.isExceptionalOrbit_iff_coveringDim
/-- info: 'TopComb.isExceptionalOrbit_iff_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExceptionalOrbit_iff_coveringDim

#check TopComb.isOrientable_orbit_of_coveringDim_eq
/-- info: 'TopComb.isOrientable_orbit_of_coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_orbit_of_coveringDim_eq

#check TopComb.exists_coveringDim_isExceptionalOrbit_eq
/-- info: 'TopComb.exists_coveringDim_isExceptionalOrbit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_isExceptionalOrbit_eq

#check TopComb.subsingleton_hom_fieldCoeff_iff
/-- info: 'TopComb.subsingleton_hom_fieldCoeff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_hom_fieldCoeff_iff

#check TopComb.Cech.subsingleton_cohomology_one_iff_isZero_singularHomology
/-- info: 'TopComb.Cech.subsingleton_cohomology_one_iff_isZero_singularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_one_iff_isZero_singularHomology

#check TopComb.singularHomologyMap_orbitMap_surjective_int
/-- info: 'TopComb.singularHomologyMap_orbitMap_surjective_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyMap_orbitMap_surjective_int

#check TopComb.isZero_singularHomology_one_of_surjective
/-- info: 'TopComb.isZero_singularHomology_one_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_one_of_surjective

#check TopComb.isZero_singularHomology_one_orbitRel_quotient
/-- info: 'TopComb.isZero_singularHomology_one_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_one_orbitRel_quotient

#check TopComb.Cech.IsLocallyEuclidean.locallyPathConnectedSpace
/-- info: 'TopComb.Cech.IsLocallyEuclidean.locallyPathConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.locallyPathConnectedSpace

#check TopComb.isZero_singularHomology_one_compl_lowDimComponents
/-- info: 'TopComb.isZero_singularHomology_one_compl_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_one_compl_lowDimComponents
