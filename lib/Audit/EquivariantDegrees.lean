module

import TopComb.KTheory.EquivariantDegrees.ClopenDecomposition
import TopComb.KTheory.EquivariantDegrees.DegreeGroups
import TopComb.KTheory.EquivariantDegrees.DegreeZero

/-! # Axiom audit of the groups `K_G^{-n}(X, A)`

Prints the definitions and main results of `KTheory/EquivariantDegrees/` (reduced equivariant
K-groups, the groups of pairs in the degrees `-n`, their splitting after T. tom Dieck,
*Transformation Groups*, IV.(10.21), and the comparison in degree zero) and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/EquivariantDegrees.lean`.
-/

#check @TopComb.BurnsideRing.pullContinuousKAlg
/--
info: 'TopComb.BurnsideRing.pullContinuousKAlg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousKAlg

#check @TopComb.BurnsideRing.pullContinuousKAlg_apply
/--
info: 'TopComb.BurnsideRing.pullContinuousKAlg_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousKAlg_apply

#check @TopComb.BurnsideRing.pullContinuousK_comp
/--
info: 'TopComb.BurnsideRing.pullContinuousK_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_comp

#check @TopComb.BurnsideRing.pullContinuousK_id
/--
info: 'TopComb.BurnsideRing.pullContinuousK_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_id

#check @TopComb.baseMap
/--
info: 'TopComb.baseMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.baseMap

#check @TopComb.underlyingHom
/--
info: 'TopComb.underlyingHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.underlyingHom

#check @TopComb.continuous_underlyingHom
/--
info: 'TopComb.continuous_underlyingHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_underlyingHom

#check @TopComb.reducedContinuousK
/--
info: 'TopComb.reducedContinuousK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedContinuousK

#check @TopComb.mem_reducedContinuousK
/--
info: 'TopComb.mem_reducedContinuousK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_reducedContinuousK

#check @TopComb.reducedKMap
/--
info: 'TopComb.reducedKMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap

#check @TopComb.coe_reducedKMap
/--
info: 'TopComb.coe_reducedKMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_reducedKMap

#check @TopComb.reducedKMap_id
/--
info: 'TopComb.reducedKMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_id

#check @TopComb.reducedKMap_comp
/--
info: 'TopComb.reducedKMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_comp

#check @TopComb.reducedKMap_homotopic
/--
info: 'TopComb.reducedKMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_homotopic

#check @TopComb.GTopPair.quotSpaceMap_homotopic
/--
info: 'TopComb.GTopPair.quotSpaceMap_homotopic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.quotSpaceMap_homotopic

#check @TopComb.PointedGSpace.Homotopic.suspension_map
/--
info: 'TopComb.PointedGSpace.Homotopic.suspension_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.Homotopic.suspension_map

#check @TopComb.t2Space_quotSpace
/--
info: 'TopComb.t2Space_quotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_quotSpace

#check @TopComb.suspendedPair
/--
info: 'TopComb.suspendedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedPair

#check @TopComb.suspendedPairMap
/--
info: 'TopComb.suspendedPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedPairMap

#check @TopComb.t2Space_suspendedPair
/--
info: 'TopComb.t2Space_suspendedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_suspendedPair

#check @TopComb.degreeK
/--
info: 'TopComb.degreeK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeK

#check @TopComb.degreeKMap
/--
info: 'TopComb.degreeKMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKMap

#check @TopComb.degreeKMap_id
/--
info: 'TopComb.degreeKMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKMap_id

#check @TopComb.degreeKMap_comp
/--
info: 'TopComb.degreeKMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKMap_comp

#check @TopComb.degreeKMap_homotopic
/--
info: 'TopComb.degreeKMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKMap_homotopic

#check @TopComb.cartanProductEquiv_map
/--
info: 'TopComb.cartanProductEquiv_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cartanProductEquiv_map

#check @TopComb.degreeKCartanEquiv
/--
info: 'TopComb.degreeKCartanEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKCartanEquiv

#check @TopComb.degreeKCartanEquiv_natural
/--
info: 'TopComb.degreeKCartanEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKCartanEquiv_natural

#check @TopComb.BurnsideRing.fibreMap
/--
info: 'TopComb.BurnsideRing.fibreMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap

#check @TopComb.BurnsideRing.actionHom
/--
info: 'TopComb.BurnsideRing.actionHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom

#check @TopComb.BurnsideRing.fibreMap_naturality
/--
info: 'TopComb.BurnsideRing.fibreMap_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_naturality

#check @TopComb.BurnsideRing.fibreMap_ext
/--
info: 'TopComb.BurnsideRing.fibreMap_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_ext

#check @TopComb.BurnsideRing.fibreMap_comp
/--
info: 'TopComb.BurnsideRing.fibreMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_comp

#check @TopComb.BurnsideRing.extendFun
/--
info: 'TopComb.BurnsideRing.extendFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendFun

#check @TopComb.BurnsideRing.extendFun_of_notMem
/--
info: 'TopComb.BurnsideRing.extendFun_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendFun_of_notMem

#check @TopComb.BurnsideRing.extendFun_apply
/--
info: 'TopComb.BurnsideRing.extendFun_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendFun_apply

#check @TopComb.BurnsideRing.extendFun_naturality
/--
info: 'TopComb.BurnsideRing.extendFun_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendFun_naturality

#check @TopComb.BurnsideRing.extendHom
/--
info: 'TopComb.BurnsideRing.extendHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendHom

#check @TopComb.BurnsideRing.fibreMap_extendHom
/--
info: 'TopComb.BurnsideRing.fibreMap_extendHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_extendHom

#check @TopComb.BurnsideRing.fibreMap_extendHom_of_notMem
/--
info: 'TopComb.BurnsideRing.fibreMap_extendHom_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_extendHom_of_notMem

#check @TopComb.BurnsideRing.extendHom_comp
/--
info: 'TopComb.BurnsideRing.extendHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendHom_comp

#check @TopComb.BurnsideRing.regular_extendHom
/--
info: 'TopComb.BurnsideRing.regular_extendHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regular_extendHom

#check @TopComb.BurnsideRing.IsClopenDecomposition
/--
info: 'TopComb.BurnsideRing.IsClopenDecomposition'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsClopenDecomposition

#check @TopComb.BurnsideRing.IsClopenDecomposition.symm
/--
info: 'TopComb.BurnsideRing.IsClopenDecomposition.symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsClopenDecomposition.symm

#check @TopComb.BurnsideRing.IsClopenDecomposition.isClosed_left
/--
info: 'TopComb.BurnsideRing.IsClopenDecomposition.isClosed_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsClopenDecomposition.isClosed_left

#check @TopComb.BurnsideRing.IsClopenDecomposition.notMem_left
/--
info: 'TopComb.BurnsideRing.IsClopenDecomposition.notMem_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsClopenDecomposition.notMem_left

#check @TopComb.BurnsideRing.IsClopenDecomposition.exists_eq
/--
info: 'TopComb.BurnsideRing.IsClopenDecomposition.exists_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsClopenDecomposition.exists_eq

#check @TopComb.BurnsideRing.hom_ext_of_pull
/--
info: 'TopComb.BurnsideRing.hom_ext_of_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hom_ext_of_pull

#check @TopComb.BurnsideRing.glueAmbient
/--
info: 'TopComb.BurnsideRing.glueAmbient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.glueAmbient

#check @TopComb.BurnsideRing.glueHom
/--
info: 'TopComb.BurnsideRing.glueHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.glueHom

#check @TopComb.BurnsideRing.fibreMap_glueAmbient
/--
info: 'TopComb.BurnsideRing.fibreMap_glueAmbient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_glueAmbient

#check @TopComb.BurnsideRing.pull_glueHom_left
/--
info: 'TopComb.BurnsideRing.pull_glueHom_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_glueHom_left

#check @TopComb.BurnsideRing.glueHom_symm
/--
info: 'TopComb.BurnsideRing.glueHom_symm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.glueHom_symm

#check @TopComb.BurnsideRing.pull_glueHom_right
/--
info: 'TopComb.BurnsideRing.pull_glueHom_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_glueHom_right

#check @TopComb.BurnsideRing.glueIso
/--
info: 'TopComb.BurnsideRing.glueIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.glueIso

#check @TopComb.BurnsideRing.exists_iso_pull_add
/--
info: 'TopComb.BurnsideRing.exists_iso_pull_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_iso_pull_add

#check @TopComb.BurnsideRing.biprodIsoOfIso
/--
info: 'TopComb.BurnsideRing.biprodIsoOfIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.biprodIsoOfIso

#check @TopComb.BurnsideRing.splittingIso
/--
info: 'TopComb.BurnsideRing.splittingIso' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.splittingIso

#check @TopComb.BurnsideRing.map_splitting
/--
info: 'TopComb.BurnsideRing.map_splitting' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.map_splitting

#check @TopComb.BurnsideRing.eq_of_pull_eq
/--
info: 'TopComb.BurnsideRing.eq_of_pull_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eq_of_pull_eq

#check @TopComb.BurnsideRing.exists_extension_by_zero
/--
info: 'TopComb.BurnsideRing.exists_extension_by_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_extension_by_zero

#check @TopComb.reducedKEquiv
/--
info: 'TopComb.reducedKEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKEquiv

#check @TopComb.degreeZeroPairEquiv
/--
info: 'TopComb.degreeZeroPairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroPairEquiv

#check @TopComb.inclQuot
/--
info: 'TopComb.inclQuot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inclQuot

#check @TopComb.isClopenDecomposition_quotSpace
/--
info: 'TopComb.isClopenDecomposition_quotSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopenDecomposition_quotSpace

#check @TopComb.reducedQuotEquiv
/--
info: 'TopComb.reducedQuotEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedQuotEquiv

#check @TopComb.degreeZeroEquiv
/--
info: 'TopComb.degreeZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroEquiv

#check @TopComb.zeroIncl
/--
info: 'TopComb.zeroIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroIncl

#check @TopComb.continuous_zeroIncl
/--
info: 'TopComb.continuous_zeroIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_zeroIncl

#check @TopComb.degreeZeroEquiv_apply
/--
info: 'TopComb.degreeZeroEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroEquiv_apply

#check @TopComb.degreeZeroEquiv_natural
/--
info: 'TopComb.degreeZeroEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeZeroEquiv_natural
