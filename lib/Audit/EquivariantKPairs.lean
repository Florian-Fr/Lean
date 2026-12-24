module

import TopComb.KTheory.EquivariantPairs.BundleMorphisms
import TopComb.KTheory.EquivariantPairs.CofibreSequence
import TopComb.KTheory.EquivariantPairs.CollapseExactness
import TopComb.KTheory.EquivariantPairs.ComplexBundles
import TopComb.KTheory.EquivariantPairs.ConeExactness
import TopComb.KTheory.EquivariantPairs.CyclicDecomposition
import TopComb.KTheory.EquivariantPairs.CyclicElements
import TopComb.KTheory.EquivariantPairs.CyclicLocalization
import TopComb.KTheory.EquivariantPairs.EulerFixedPoints
import TopComb.KTheory.EquivariantPairs.FixedPointTransfer
import TopComb.KTheory.EquivariantPairs.GroupChange
import TopComb.KTheory.EquivariantPairs.InducedSpaces
import TopComb.KTheory.EquivariantPairs.InvariantBundles
import TopComb.KTheory.EquivariantPairs.LongExactSequence
import TopComb.KTheory.EquivariantPairs.NearIdempotents
import TopComb.KTheory.EquivariantPairs.PointClasses
import TopComb.KTheory.EquivariantPairs.ProductTransfer
import TopComb.KTheory.EquivariantPairs.SimpleRepresentations
import TopComb.KTheory.EquivariantPairs.TrivialActions
import TopComb.KTheory.EquivariantPairs.TrivialDecomposition
import TopComb.KTheory.EquivariantPairs.TrivialPeriodicity
import TopComb.KTheory.EquivariantPairs.TwistedBundles
import TopComb.KTheory.EquivariantPairs.ZeroSets

/-! # Axiom audit of exact sequences and fixed points in equivariant K-theory

Prints the definitions and main results of `KTheory/EquivariantPairs/` (the long exact sequence of a
pair, trivial actions, localization at Euler classes, and the comparison with the fixed point sets
of cyclic subgroups after T. tom Dieck, *Transformation Groups*, IV.(10.22), Exercise 10) and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/EquivariantKPairs.lean`.
-/

#check @TopComb.BurnsideRing.actionHom_mul
/--
info: 'TopComb.BurnsideRing.actionHom_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_mul

#check @TopComb.BurnsideRing.actionHom_one
/--
info: 'TopComb.BurnsideRing.actionHom_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_one

#check @TopComb.BurnsideRing.actionHom_inv_comp
/--
info: 'TopComb.BurnsideRing.actionHom_inv_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_inv_comp

#check @TopComb.BurnsideRing.actionHom_comp_inv
/--
info: 'TopComb.BurnsideRing.actionHom_comp_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_comp_inv

#check @TopComb.BurnsideRing.homOfFun
/--
info: 'TopComb.BurnsideRing.homOfFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOfFun

#check @TopComb.BurnsideRing.fibreMap_homOfFun
/--
info: 'TopComb.BurnsideRing.fibreMap_homOfFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreMap_homOfFun

#check @TopComb.BurnsideRing.regular_homOfFun
/--
info: 'TopComb.BurnsideRing.regular_homOfFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regular_homOfFun

#check @TopComb.BurnsideRing.matrixContinuous_fibreMap
/--
info: 'TopComb.BurnsideRing.matrixContinuous_fibreMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_fibreMap

#check @TopComb.BurnsideRing.matrixContinuous_finsetSum
/--
info: 'TopComb.BurnsideRing.matrixContinuous_finsetSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_finsetSum

#check @TopComb.BurnsideRing.averageFun
/--
info: 'TopComb.BurnsideRing.averageFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.averageFun

#check @TopComb.BurnsideRing.averageFun_naturality
/--
info: 'TopComb.BurnsideRing.averageFun_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.averageFun_naturality

#check @TopComb.BurnsideRing.averageFun_eq
/--
info: 'TopComb.BurnsideRing.averageFun_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.averageFun_eq

#check @TopComb.BurnsideRing.matrixContinuous_averageFun
/--
info: 'TopComb.BurnsideRing.matrixContinuous_averageFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_averageFun

#check @TopComb.BurnsideRing.exists_matrixContinuous_extension
/--
info: 'TopComb.BurnsideRing.exists_matrixContinuous_extension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_matrixContinuous_extension

#check @TopComb.BurnsideRing.liftHom
/--
info: 'TopComb.BurnsideRing.liftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.liftHom

#check @TopComb.BurnsideRing.ambientHom
/--
info: 'TopComb.BurnsideRing.ambientHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientHom

#check @TopComb.BurnsideRing.regular_ambientHom
/--
info: 'TopComb.BurnsideRing.regular_ambientHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regular_ambientHom

#check @TopComb.BurnsideRing.incl_ambientHom_proj
/--
info: 'TopComb.BurnsideRing.incl_ambientHom_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.incl_ambientHom_proj

#check @TopComb.BurnsideRing.liftHom_ambientHom
/--
info: 'TopComb.BurnsideRing.liftHom_ambientHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.liftHom_ambientHom

#check @TopComb.BurnsideRing.hom_ext_fibre
/--
info: 'TopComb.BurnsideRing.hom_ext_fibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hom_ext_fibre

#check @TopComb.BurnsideRing.exists_pull_map_eq
/--
info: 'TopComb.BurnsideRing.exists_pull_map_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_pull_map_eq

#check @TopComb.PointedGSpace.suspension_map_smash_mk
/--
info: 'TopComb.PointedGSpace.suspension_map_smash_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspension_map_smash_mk

#check @TopComb.PointedGSpace.suspension_map_injective
/--
info: 'TopComb.PointedGSpace.suspension_map_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.suspension_map_injective

#check @TopComb.PointedGSpace.isClosedEmbedding_suspension
/--
info: 'TopComb.PointedGSpace.isClosedEmbedding_suspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isClosedEmbedding_suspension

#check @TopComb.PointedGSpace.ne_pt_of_isCollapse
/--
info: 'TopComb.PointedGSpace.ne_pt_of_isCollapse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.ne_pt_of_isCollapse

#check @TopComb.PointedGSpace.isCollapse_suspension
/--
info: 'TopComb.PointedGSpace.isCollapse_suspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isCollapse_suspension

#check @TopComb.PointedGSpace.IsContractible
/--
info: 'TopComb.PointedGSpace.IsContractible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsContractible

#check @TopComb.PointedGSpace.isContractible_cone_id
/--
info: 'TopComb.PointedGSpace.isContractible_cone_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isContractible_cone_id

#check @TopComb.eq_zero_of_isContractible
/--
info: 'TopComb.eq_zero_of_isContractible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_isContractible

#check @TopComb.lineToConeOf
/--
info: 'TopComb.lineToConeOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineToConeOf

#check @TopComb.lineToConeOf_mk
/--
info: 'TopComb.lineToConeOf_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineToConeOf_mk

#check @TopComb.bijective_reducedKMap_of_contractible
/--
info: 'TopComb.bijective_reducedKMap_of_contractible'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_reducedKMap_of_contractible

#check @TopComb.exact_coneToLine_coneIncl
/--
info: 'TopComb.exact_coneToLine_coneIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_coneToLine_coneIncl

#check @TopComb.exact_line_coneToLine
/--
info: 'TopComb.exact_line_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_line_coneToLine

#check @TopComb.coneToCofibre
/--
info: 'TopComb.coneToCofibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneToCofibre

#check @TopComb.coneIncl_comp_coneToCofibre
/--
info: 'TopComb.coneIncl_comp_coneToCofibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneIncl_comp_coneToCofibre

#check @TopComb.bijective_coneToCofibre
/--
info: 'TopComb.bijective_coneToCofibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_coneToCofibre

#check @TopComb.cofibreBoundary
/--
info: 'TopComb.cofibreBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cofibreBoundary

#check @TopComb.reducedKMap_cofibreBoundary
/--
info: 'TopComb.reducedKMap_cofibreBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_cofibreBoundary

#check @TopComb.cofibreBoundary_eq_iff
/--
info: 'TopComb.cofibreBoundary_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cofibreBoundary_eq_iff

#check @TopComb.exact_cofibreBoundary_collapse
/--
info: 'TopComb.exact_cofibreBoundary_collapse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_cofibreBoundary_collapse

#check @TopComb.exact_line_cofibreBoundary
/--
info: 'TopComb.exact_line_cofibreBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_line_cofibreBoundary

#check @TopComb.cofibreBoundary_natural
/--
info: 'TopComb.cofibreBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cofibreBoundary_natural

#check @TopComb.BurnsideRing.exists_pull_map_eq_of_quotient
/--
info: 'TopComb.BurnsideRing.exists_pull_map_eq_of_quotient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_pull_map_eq_of_quotient

#check @TopComb.BurnsideRing.pull_map_injective
/--
info: 'TopComb.BurnsideRing.pull_map_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_map_injective

#check @TopComb.BurnsideRing.ambientFun_trivial
/--
info: 'TopComb.BurnsideRing.ambientFun_trivial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_trivial

#check @TopComb.BurnsideRing.exists_bundle_of_collapse
/--
info: 'TopComb.BurnsideRing.exists_bundle_of_collapse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_bundle_of_collapse

#check @TopComb.BurnsideRing.exists_pull_collapse_eq
/--
info: 'TopComb.BurnsideRing.exists_pull_collapse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_pull_collapse_eq

#check @TopComb.BurnsideRing.homMatrix
/--
info: 'TopComb.BurnsideRing.homMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homMatrix

#check @TopComb.BurnsideRing.homMatrix_comp
/--
info: 'TopComb.BurnsideRing.homMatrix_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homMatrix_comp

#check @TopComb.BurnsideRing.homMatrix_id
/--
info: 'TopComb.BurnsideRing.homMatrix_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homMatrix_id

#check @TopComb.BurnsideRing.continuous_homMatrix
/--
info: 'TopComb.BurnsideRing.continuous_homMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_homMatrix

#check @TopComb.BurnsideRing.ofMatrix
/--
info: 'TopComb.BurnsideRing.ofMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofMatrix

#check @TopComb.BurnsideRing.homMatrix_ofMatrix
/--
info: 'TopComb.BurnsideRing.homMatrix_ofMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homMatrix_ofMatrix

#check @TopComb.BurnsideRing.homMatrix_injective
/--
info: 'TopComb.BurnsideRing.homMatrix_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homMatrix_injective

#check @TopComb.BurnsideRing.matrixContinuous_ofMatrix
/--
info: 'TopComb.BurnsideRing.matrixContinuous_ofMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_ofMatrix

#check @TopComb.BurnsideRing.PlainBundle
/--
info: 'TopComb.BurnsideRing.PlainBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.PlainBundle

#check @TopComb.BurnsideRing.ambientFun_comp
/--
info: 'TopComb.BurnsideRing.ambientFun_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_comp

#check @TopComb.BurnsideRing.ambientFun_add
/--
info: 'TopComb.BurnsideRing.ambientFun_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_add

#check @TopComb.BurnsideRing.homFamily
/--
info: 'TopComb.BurnsideRing.homFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homFamily

#check @TopComb.BurnsideRing.homFamily_mul
/--
info: 'TopComb.BurnsideRing.homFamily_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homFamily_mul

#check @TopComb.BurnsideRing.homFamily_add
/--
info: 'TopComb.BurnsideRing.homFamily_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homFamily_add

#check @TopComb.BurnsideRing.homFamily_zero
/--
info: 'TopComb.BurnsideRing.homFamily_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homFamily_zero

#check @TopComb.BurnsideRing.hom_ext_homFamily
/--
info: 'TopComb.BurnsideRing.hom_ext_homFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hom_ext_homFamily

#check @TopComb.BurnsideRing.idemFamily
/--
info: 'TopComb.BurnsideRing.idemFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFamily

#check @TopComb.BurnsideRing.idemFamily_apply
/--
info: 'TopComb.BurnsideRing.idemFamily_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFamily_apply

#check @TopComb.BurnsideRing.equivalent_idemFamily
/--
info: 'TopComb.BurnsideRing.equivalent_idemFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_idemFamily

#check @TopComb.BurnsideRing.comp_regroup
/--
info: 'TopComb.BurnsideRing.comp_regroup' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comp_regroup

#check @TopComb.BurnsideRing.ofFamily
/--
info: 'TopComb.BurnsideRing.ofFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofFamily

#check @TopComb.BurnsideRing.homFamily_ofFamily
/--
info: 'TopComb.BurnsideRing.homFamily_ofFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homFamily_ofFamily

#check @TopComb.BurnsideRing.nonempty_iso_of_equivalent
/--
info: 'TopComb.BurnsideRing.nonempty_iso_of_equivalent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_of_equivalent

#check @TopComb.BurnsideRing.equivalent_blockDiag
/--
info: 'TopComb.BurnsideRing.equivalent_blockDiag'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_blockDiag

#check @TopComb.BurnsideRing.exists_equivalent_idemFamily
/--
info: 'TopComb.BurnsideRing.exists_equivalent_idemFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_equivalent_idemFamily

#check @TopComb.BurnsideRing.tensorBasis
/--
info: 'TopComb.BurnsideRing.tensorBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tensorBasis

#check @TopComb.BurnsideRing.idemFamily_tensor
/--
info: 'TopComb.BurnsideRing.idemFamily_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFamily_tensor

#check @TopComb.BurnsideRing.stdBasis
/--
info: 'TopComb.BurnsideRing.stdBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.stdBasis

#check @TopComb.BurnsideRing.classK
/--
info: 'TopComb.BurnsideRing.classK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classK

#check @TopComb.BurnsideRing.classK_eq
/--
info: 'TopComb.BurnsideRing.classK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classK_eq

#check @TopComb.BurnsideRing.classInvariant
/--
info: 'TopComb.BurnsideRing.classInvariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.classInvariant

#check @TopComb.BurnsideRing.complexKHom
/--
info: 'TopComb.BurnsideRing.complexKHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKHom

#check @TopComb.BurnsideRing.complexKHom_of
/--
info: 'TopComb.BurnsideRing.complexKHom_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKHom_of

#check @TopComb.BurnsideRing.equivalent_of_mvnEquiv
/--
info: 'TopComb.BurnsideRing.equivalent_of_mvnEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_of_mvnEquiv

#check @TopComb.BurnsideRing.equivalent_blockDiag_congr
/--
info: 'TopComb.BurnsideRing.equivalent_blockDiag_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_blockDiag_congr

#check @TopComb.BurnsideRing.equivalent_toProj
/--
info: 'TopComb.BurnsideRing.equivalent_toProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_toProj

#check @TopComb.BurnsideRing.equivalent_blockSum_one
/--
info: 'TopComb.BurnsideRing.equivalent_blockSum_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.equivalent_blockSum_one

#check @TopComb.BurnsideRing.exists_equivalent_of_toK_eq
/--
info: 'TopComb.BurnsideRing.exists_equivalent_of_toK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_equivalent_of_toK_eq

#check @TopComb.BurnsideRing.complexKHom_injective
/--
info: 'TopComb.BurnsideRing.complexKHom_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKHom_injective

#check @TopComb.BurnsideRing.complexKHom_surjective
/--
info: 'TopComb.BurnsideRing.complexKHom_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKHom_surjective

#check @TopComb.BurnsideRing.complexKEquiv
/--
info: 'TopComb.BurnsideRing.complexKEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKEquiv

#check @TopComb.BurnsideRing.complexKEquiv_of
/--
info: 'TopComb.BurnsideRing.complexKEquiv_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKEquiv_of

#check @TopComb.BurnsideRing.complexKEquiv_natural
/--
info: 'TopComb.BurnsideRing.complexKEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKEquiv_natural

#check @TopComb.PointedGSpace.IsCompactT2
/--
info: 'TopComb.PointedGSpace.IsCompactT2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsCompactT2

#check @TopComb.PointedGSpace.smash_mk_eq_pt_iff
/--
info: 'TopComb.PointedGSpace.smash_mk_eq_pt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smash_mk_eq_pt_iff

#check @TopComb.PointedGSpace.smash_mk_eq_iff
/--
info: 'TopComb.PointedGSpace.smash_mk_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.smash_mk_eq_iff

#check @TopComb.PointedGSpace.lineCoord_inj
/--
info: 'TopComb.PointedGSpace.lineCoord_inj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.lineCoord_inj

#check @TopComb.PointedGSpace.lineCoord_ne_infty
/--
info: 'TopComb.PointedGSpace.lineCoord_ne_infty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.lineCoord_ne_infty

#check @TopComb.PointedGSpace.injective_map_coneIncl
/--
info: 'TopComb.PointedGSpace.injective_map_coneIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.injective_map_coneIncl

#check @TopComb.PointedGSpace.conePoint_or_coneIncl
/--
info: 'TopComb.PointedGSpace.conePoint_or_coneIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.conePoint_or_coneIncl

#check @TopComb.PointedGSpace.conePoint_inj_of_ne
/--
info: 'TopComb.PointedGSpace.conePoint_inj_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.conePoint_inj_of_ne

#check @TopComb.PointedGSpace.conePoint_ne_coneIncl_of_ne
/--
info: 'TopComb.PointedGSpace.conePoint_ne_coneIncl_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.conePoint_ne_coneIncl_of_ne

#check @TopComb.PointedGSpace.isCollapse_of_compact
/--
info: 'TopComb.PointedGSpace.isCollapse_of_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.isCollapse_of_compact

#check @TopComb.reducedKMap_constHom
/--
info: 'TopComb.reducedKMap_constHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_constHom

#check @TopComb.exact_reducedKMap_collapse
/--
info: 'TopComb.exact_reducedKMap_collapse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_reducedKMap_collapse

#check @TopComb.coneCylinderTop
/--
info: 'TopComb.coneCylinderTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCylinderTop

#check @TopComb.coneCylinderGlue
/--
info: 'TopComb.coneCylinderGlue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneCylinderGlue

#check @TopComb.isEquivariantGluing_cylinder
/--
info: 'TopComb.isEquivariantGluing_cylinder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEquivariantGluing_cylinder

#check @TopComb.Cylinder
/--
info: 'TopComb.Cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder

#check @TopComb.Cylinder.continuous_coneCylinderGlue
/--
info: 'TopComb.Cylinder.continuous_coneCylinderGlue'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuous_coneCylinderGlue

#check @TopComb.Cylinder.compactSpace
/--
info: 'TopComb.Cylinder.compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.compactSpace

#check @TopComb.Cylinder.t2Space
/--
info: 'TopComb.Cylinder.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.t2Space

#check @TopComb.Cylinder.continuousConstSMul
/--
info: 'TopComb.Cylinder.continuousConstSMul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuousConstSMul

#check @TopComb.Cylinder.incl
/--
info: 'TopComb.Cylinder.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.incl

#check @TopComb.Cylinder.continuous_incl
/--
info: 'TopComb.Cylinder.continuous_incl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuous_incl

#check @TopComb.Cylinder.pt
/--
info: 'TopComb.Cylinder.pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.pt

#check @TopComb.Cylinder.pt_one
/--
info: 'TopComb.Cylinder.pt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.pt_one

#check @TopComb.Cylinder.pt_or_incl
/--
info: 'TopComb.Cylinder.pt_or_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.pt_or_incl

#check @TopComb.Cylinder.proj
/--
info: 'TopComb.Cylinder.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.proj

#check @TopComb.Cylinder.continuous_proj
/--
info: 'TopComb.Cylinder.continuous_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuous_proj

#check @TopComb.Cylinder.toCone
/--
info: 'TopComb.Cylinder.toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.toCone

#check @TopComb.Cylinder.continuous_toCone
/--
info: 'TopComb.Cylinder.continuous_toCone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuous_toCone

#check @TopComb.Cylinder.bottom
/--
info: 'TopComb.Cylinder.bottom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.bottom

#check @TopComb.Cylinder.bottomIncl
/--
info: 'TopComb.Cylinder.bottomIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.bottomIncl

#check @TopComb.Cylinder.continuous_bottomIncl
/--
info: 'TopComb.Cylinder.continuous_bottomIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.continuous_bottomIncl

#check @TopComb.Cylinder.isClosedEmbedding_bottomIncl
/--
info: 'TopComb.Cylinder.isClosedEmbedding_bottomIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.isClosedEmbedding_bottomIncl

#check @TopComb.Cylinder.isCollapse_toCone
/--
info: 'TopComb.Cylinder.isCollapse_toCone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cylinder.isCollapse_toCone

#check @TopComb.exact_coneIncl
/--
info: 'TopComb.exact_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_coneIncl

#check @TopComb.BurnsideRing.resK_pullContinuousK
/--
info: 'TopComb.BurnsideRing.resK_pullContinuousK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_pullContinuousK

#check @TopComb.BurnsideRing.pullContinuousK_resK
/--
info: 'TopComb.BurnsideRing.pullContinuousK_resK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pullContinuousK_resK

#check @TopComb.BurnsideRing.fixedInclC
/--
info: 'TopComb.BurnsideRing.fixedInclC' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedInclC

#check @TopComb.BurnsideRing.range_fixedInclC
/--
info: 'TopComb.BurnsideRing.range_fixedInclC' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.range_fixedInclC

#check @TopComb.BurnsideRing.isClosedEmbedding_fixedInclC
/--
info: 'TopComb.BurnsideRing.isClosedEmbedding_fixedInclC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isClosedEmbedding_fixedInclC

#check @TopComb.BurnsideRing.resSubgroupK
/--
info: 'TopComb.BurnsideRing.resSubgroupK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resSubgroupK

#check @TopComb.BurnsideRing.fixedKC
/--
info: 'TopComb.BurnsideRing.fixedKC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedKC

#check @TopComb.BurnsideRing.fixedKC_resSubgroupK
/--
info: 'TopComb.BurnsideRing.fixedKC_resSubgroupK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedKC_resSubgroupK

#check @TopComb.BurnsideRing.fixedKC_smul
/--
info: 'TopComb.BurnsideRing.fixedKC_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedKC_smul

#check @TopComb.BurnsideRing.coe_toEulerFixed_smul
/--
info: 'TopComb.BurnsideRing.coe_toEulerFixed_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coe_toEulerFixed_smul

#check @TopComb.BurnsideRing.sliceK_sndK
/--
info: 'TopComb.BurnsideRing.sliceK_sndK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sliceK_sndK

#check @TopComb.BurnsideRing.pushK_sndK
/--
info: 'TopComb.BurnsideRing.pushK_sndK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_sndK

#check @TopComb.BurnsideRing.toEulerFixed_pushK
/--
info: 'TopComb.BurnsideRing.toEulerFixed_pushK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.toEulerFixed_pushK

#check @TopComb.BurnsideRing.exists_smul_cyclicElement_eq_zero
/--
info: 'TopComb.BurnsideRing.exists_smul_cyclicElement_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_smul_cyclicElement_eq_zero

#check @TopComb.BurnsideRing.exists_toEulerFixed_eq
/--
info: 'TopComb.BurnsideRing.exists_toEulerFixed_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_toEulerFixed_eq

#check @TopComb.BurnsideRing.eulerRestriction
/--
info: 'TopComb.BurnsideRing.eulerRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerRestriction

#check @TopComb.BurnsideRing.exists_pow_smul_eq_zero
/--
info: 'TopComb.BurnsideRing.exists_pow_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_pow_smul_eq_zero

#check @TopComb.BurnsideRing.exists_eulerRestriction_eq
/--
info: 'TopComb.BurnsideRing.exists_eulerRestriction_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eulerRestriction_eq

#check @TopComb.BurnsideRing.localizedEulerRestriction
/--
info: 'TopComb.BurnsideRing.localizedEulerRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizedEulerRestriction

#check @TopComb.BurnsideRing.localizedEulerRestriction_mk
/--
info: 'TopComb.BurnsideRing.localizedEulerRestriction_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizedEulerRestriction_mk

#check @TopComb.BurnsideRing.bijective_localizedEulerRestriction
/--
info: 'TopComb.BurnsideRing.bijective_localizedEulerRestriction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bijective_localizedEulerRestriction

#check @TopComb.BurnsideRing.eulerSplitting
/--
info: 'TopComb.BurnsideRing.eulerSplitting'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerSplitting

#check @TopComb.BurnsideRing.exists_cyclicElement
/--
info: 'TopComb.BurnsideRing.exists_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_cyclicElement

#check @TopComb.BurnsideRing.cyclicElement
/--
info: 'TopComb.BurnsideRing.cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cyclicElement

#check @TopComb.BurnsideRing.character_cyclicElement
/--
info: 'TopComb.BurnsideRing.character_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_cyclicElement

#check @TopComb.BurnsideRing.sum_cyclicElement
/--
info: 'TopComb.BurnsideRing.sum_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_cyclicElement

#check @TopComb.BurnsideRing.character_res_cyclicElement
/--
info: 'TopComb.BurnsideRing.character_res_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_res_cyclicElement

#check @TopComb.BurnsideRing.algebraMap_res_cyclicElement
/--
info: 'TopComb.BurnsideRing.algebraMap_res_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.algebraMap_res_cyclicElement

#check @TopComb.BurnsideRing.algebraMap_res_cyclicElement_of_ne
/--
info: 'TopComb.BurnsideRing.algebraMap_res_cyclicElement_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.algebraMap_res_cyclicElement_of_ne

#check @TopComb.BurnsideRing.exists_mul_euler_eq
/--
info: 'TopComb.BurnsideRing.exists_mul_euler_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mul_euler_eq

#check @TopComb.BurnsideRing.permClass
/--
info: 'TopComb.BurnsideRing.permClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permClass

#check @TopComb.BurnsideRing.character_permClass
/--
info: 'TopComb.BurnsideRing.character_permClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.character_permClass

#check @TopComb.BurnsideRing.permClass_mul_cyclicElement
/--
info: 'TopComb.BurnsideRing.permClass_mul_cyclicElement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.permClass_mul_cyclicElement

#check @TopComb.BurnsideRing.exists_normalizer_smul_eq
/--
info: 'TopComb.BurnsideRing.exists_normalizer_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_normalizer_smul_eq

#check @TopComb.BurnsideRing.orbit_normalizer
/--
info: 'TopComb.BurnsideRing.orbit_normalizer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.orbit_normalizer

#check @TopComb.BurnsideRing.card_fixedPoints_dvd
/--
info: 'TopComb.BurnsideRing.card_fixedPoints_dvd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.card_fixedPoints_dvd

#check @TopComb.BurnsideRing.exists_transitive_set
/--
info: 'TopComb.BurnsideRing.exists_transitive_set'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_transitive_set

#check @TopComb.BurnsideRing.exists_character_of_ne_top
/--
info: 'TopComb.BurnsideRing.exists_character_of_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_character_of_ne_top

#check @TopComb.BurnsideRing.LineMap
/--
info: 'TopComb.BurnsideRing.LineMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap

#check @TopComb.BurnsideRing.LineMap.euler
/--
info: 'TopComb.BurnsideRing.LineMap.euler'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.euler

#check @TopComb.BurnsideRing.LineMap.apply_eq_zero
/--
info: 'TopComb.BurnsideRing.LineMap.apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.apply_eq_zero

#check @TopComb.BurnsideRing.LineMap.exists_apply_ne_zero
/--
info: 'TopComb.BurnsideRing.LineMap.exists_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.exists_apply_ne_zero

#check @TopComb.BurnsideRing.LineMap.zeroSet
/--
info: 'TopComb.BurnsideRing.LineMap.zeroSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.zeroSet

#check @TopComb.BurnsideRing.LineMap.isClosed_zeroSet
/--
info: 'TopComb.BurnsideRing.LineMap.isClosed_zeroSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.isClosed_zeroSet

#check @TopComb.BurnsideRing.LineMap.zeroIncl
/--
info: 'TopComb.BurnsideRing.LineMap.zeroIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.zeroIncl

#check @TopComb.BurnsideRing.LineMap.isClosedEmbedding_zeroIncl
/--
info: 'TopComb.BurnsideRing.LineMap.isClosedEmbedding_zeroIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.isClosedEmbedding_zeroIncl

#check @TopComb.BurnsideRing.LineMap.eulerProd
/--
info: 'TopComb.BurnsideRing.LineMap.eulerProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.eulerProd

#check @TopComb.BurnsideRing.LineMap.eulerProd_mem
/--
info: 'TopComb.BurnsideRing.LineMap.eulerProd_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.eulerProd_mem

#check @TopComb.BurnsideRing.LineMap.zeroSet_localization
/--
info: 'TopComb.BurnsideRing.LineMap.zeroSet_localization'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.zeroSet_localization

#check @TopComb.BurnsideRing.LineMap.exists_zeroSet_subset
/--
info: 'TopComb.BurnsideRing.LineMap.exists_zeroSet_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.LineMap.exists_zeroSet_subset

#check @TopComb.BurnsideRing.exists_lift_zeroSet
/--
info: 'TopComb.BurnsideRing.exists_lift_zeroSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_lift_zeroSet

#check @TopComb.BurnsideRing.exists_euler_smul_eq_zero
/--
info: 'TopComb.BurnsideRing.exists_euler_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_euler_smul_eq_zero

#check @TopComb.BurnsideRing.exists_euler_smul_eq_pull
/--
info: 'TopComb.BurnsideRing.exists_euler_smul_eq_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_euler_smul_eq_pull

#check @TopComb.BurnsideRing.EulerRing
/--
info: 'TopComb.BurnsideRing.EulerRing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.EulerRing

#check @TopComb.BurnsideRing.EulerK
/--
info: 'TopComb.BurnsideRing.EulerK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.EulerK

#check @TopComb.BurnsideRing.localizeK
/--
info: 'TopComb.BurnsideRing.localizeK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizeK

#check @TopComb.BurnsideRing.localizeK_tmul
/--
info: 'TopComb.BurnsideRing.localizeK_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizeK_tmul

#check @TopComb.BurnsideRing.eulerK
/--
info: 'TopComb.BurnsideRing.eulerK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerK

#check @TopComb.BurnsideRing.eulerK_trivialActionK
/--
info: 'TopComb.BurnsideRing.eulerK_trivialActionK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerK_trivialActionK

#check @TopComb.BurnsideRing.eulerK_smul
/--
info: 'TopComb.BurnsideRing.eulerK_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerK_smul

#check @TopComb.BurnsideRing.isLocalizedModule_localizeK
/--
info: 'TopComb.BurnsideRing.isLocalizedModule_localizeK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isLocalizedModule_localizeK

#check @TopComb.BurnsideRing.localizeK_eq
/--
info: 'TopComb.BurnsideRing.localizeK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.localizeK_eq

#check @TopComb.BurnsideRing.tmul_one_mul_eq_smul
/--
info: 'TopComb.BurnsideRing.tmul_one_mul_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tmul_one_mul_eq_smul

#check @TopComb.BurnsideRing.algebraMap_tmul_one_mul_eq_smul
/--
info: 'TopComb.BurnsideRing.algebraMap_tmul_one_mul_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.algebraMap_tmul_one_mul_eq_smul

#check @TopComb.BurnsideRing.exists_smul_eq_zero_of_eulerK
/--
info: 'TopComb.BurnsideRing.exists_smul_eq_zero_of_eulerK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_smul_eq_zero_of_eulerK

#check @TopComb.BurnsideRing.eulerK_eq_zero_of_smul
/--
info: 'TopComb.BurnsideRing.eulerK_eq_zero_of_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerK_eq_zero_of_smul

#check @TopComb.BurnsideRing.exists_eulerK_eq
/--
info: 'TopComb.BurnsideRing.exists_eulerK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eulerK_eq

#check @TopComb.BurnsideRing.fixedIncl
/--
info: 'TopComb.BurnsideRing.fixedIncl' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedIncl

#check @TopComb.BurnsideRing.continuous_fixedIncl
/--
info: 'TopComb.BurnsideRing.continuous_fixedIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_fixedIncl

#check @TopComb.BurnsideRing.fixedK
/--
info: 'TopComb.BurnsideRing.fixedK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedK

#check @TopComb.BurnsideRing.normalizerTranslation
/--
info: 'TopComb.BurnsideRing.normalizerTranslation' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerTranslation

#check @TopComb.BurnsideRing.continuous_normalizerTranslation
/--
info: 'TopComb.BurnsideRing.continuous_normalizerTranslation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_normalizerTranslation

#check @TopComb.BurnsideRing.conjEulerRing
/--
info: 'TopComb.BurnsideRing.conjEulerRing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conjEulerRing

#check @TopComb.BurnsideRing.conjEulerRing_algebraMap
/--
info: 'TopComb.BurnsideRing.conjEulerRing_algebraMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conjEulerRing_algebraMap

#check @TopComb.BurnsideRing.normalizerAction
/--
info: 'TopComb.BurnsideRing.normalizerAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerAction

#check @TopComb.BurnsideRing.normalizerAction_tmul
/--
info: 'TopComb.BurnsideRing.normalizerAction_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerAction_tmul

#check @TopComb.BurnsideRing.normalizerK
/--
info: 'TopComb.BurnsideRing.normalizerK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerK

#check @TopComb.BurnsideRing.eulerK_normalizerK
/--
info: 'TopComb.BurnsideRing.eulerK_normalizerK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerK_normalizerK

#check @TopComb.BurnsideRing.normalizerAction_of_mem
/--
info: 'TopComb.BurnsideRing.normalizerAction_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerAction_of_mem

#check @TopComb.BurnsideRing.normalizerK_fixedK
/--
info: 'TopComb.BurnsideRing.normalizerK_fixedK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.normalizerK_fixedK

#check @TopComb.BurnsideRing.eulerInvariants
/--
info: 'TopComb.BurnsideRing.eulerInvariants'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.eulerInvariants

#check @TopComb.BurnsideRing.toEulerFixed
/--
info: 'TopComb.BurnsideRing.toEulerFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.toEulerFixed

#check @TopComb.BurnsideRing.coe_toEulerFixed
/--
info: 'TopComb.BurnsideRing.coe_toEulerFixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coe_toEulerFixed

#check @TauCeti.SplitK0.of_eq_sum_of_split
/--
info: 'TauCeti.SplitK0.of_eq_sum_of_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.of_eq_sum_of_split

#check @TopComb.BurnsideRing.pushK_smul
/--
info: 'TopComb.BurnsideRing.pushK_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_smul

#check @TopComb.BurnsideRing.pointIncl
/--
info: 'TopComb.BurnsideRing.pointIncl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pointIncl

#check @TopComb.BurnsideRing.continuous_pointIncl
/--
info: 'TopComb.BurnsideRing.continuous_pointIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_pointIncl

#check @TopComb.BurnsideRing.atPoint
/--
info: 'TopComb.BurnsideRing.atPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.atPoint

#check @TopComb.BurnsideRing.pointClass_mul
/--
info: 'TopComb.BurnsideRing.pointClass_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pointClass_mul

#check @TopComb.BurnsideRing.pushK_pointClass_mul
/--
info: 'TopComb.BurnsideRing.pushK_pointClass_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_pointClass_mul

#check @TopComb.BurnsideRing.fixedFunction
/--
info: 'TopComb.BurnsideRing.fixedFunction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fixedFunction

#check @TopComb.BurnsideRing.cutClass_fixedFunction
/--
info: 'TopComb.BurnsideRing.cutClass_fixedFunction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.cutClass_fixedFunction

#check @TopComb.BurnsideRing.pushK_fixedClass_mul
/--
info: 'TopComb.BurnsideRing.pushK_fixedClass_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_fixedClass_mul

#check @TopComb.BurnsideRing.exists_euler_smul_pushK_eq
/--
info: 'TopComb.BurnsideRing.exists_euler_smul_pushK_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_euler_smul_pushK_eq

#check @TopComb.BurnsideRing.actionMapHom
/--
info: 'TopComb.BurnsideRing.actionMapHom' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionMapHom

#check @TopComb.BurnsideRing.resFamily
/--
info: 'TopComb.BurnsideRing.resFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resFamily

#check @TopComb.BurnsideRing.resPull
/--
info: 'TopComb.BurnsideRing.resPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resPull

#check @TopComb.BurnsideRing.resInvariant
/--
info: 'TopComb.BurnsideRing.resInvariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resInvariant

#check @TopComb.BurnsideRing.resInvariant_tensor
/--
info: 'TopComb.BurnsideRing.resInvariant_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resInvariant_tensor

#check @TopComb.BurnsideRing.resInvariant_one
/--
info: 'TopComb.BurnsideRing.resInvariant_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resInvariant_one

#check @TopComb.BurnsideRing.resK
/--
info: 'TopComb.BurnsideRing.resK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK

#check @TopComb.BurnsideRing.resK_of
/--
info: 'TopComb.BurnsideRing.resK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_of

#check @TopComb.BurnsideRing.resK_productBundleK
/--
info: 'TopComb.BurnsideRing.resK_productBundleK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_productBundleK

#check @TopComb.BurnsideRing.resK_smul
/--
info: 'TopComb.BurnsideRing.resK_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_smul

#check @TopComb.BurnsideRing.resK_resK
/--
info: 'TopComb.BurnsideRing.resK_resK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_resK

#check @TopComb.BurnsideRing.resK_id
/--
info: 'TopComb.BurnsideRing.resK_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_id

#check @TopComb.BurnsideRing.resK_eq_self
/--
info: 'TopComb.BurnsideRing.resK_eq_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_eq_self

#check @TopComb.BurnsideRing.resK_conj
/--
info: 'TopComb.BurnsideRing.resK_conj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_conj

#check @TopComb.BurnsideRing.constRep
/--
info: 'TopComb.BurnsideRing.constRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.constRep

#check @TopComb.BurnsideRing.exists_retract_res
/--
info: 'TopComb.BurnsideRing.exists_retract_res'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_retract_res

#check @TopComb.BurnsideRing.sliceMap
/--
info: 'TopComb.BurnsideRing.sliceMap' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sliceMap

#check @TopComb.BurnsideRing.continuous_sliceMap
/--
info: 'TopComb.BurnsideRing.continuous_sliceMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_sliceMap

#check @TopComb.BurnsideRing.sliceFunctor
/--
info: 'TopComb.BurnsideRing.sliceFunctor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sliceFunctor

#check @TopComb.BurnsideRing.translation
/--
info: 'TopComb.BurnsideRing.translation' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.translation

#check @TopComb.BurnsideRing.onFibre_eq_conj
/--
info: 'TopComb.BurnsideRing.onFibre_eq_conj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_eq_conj

#check @TopComb.BurnsideRing.isEquivalence_sliceFunctor
/--
info: 'TopComb.BurnsideRing.isEquivalence_sliceFunctor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isEquivalence_sliceFunctor

#check @TopComb.BurnsideRing.sliceK
/--
info: 'TopComb.BurnsideRing.sliceK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sliceK

#check @TopComb.BurnsideRing.sliceK_bijective
/--
info: 'TopComb.BurnsideRing.sliceK_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sliceK_bijective

#check @TauCeti.SplitK0.idemImage
/--
info: 'TauCeti.SplitK0.idemImage' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.idemImage

#check @TauCeti.SplitK0.exists_idemImage
/--
info: 'TauCeti.SplitK0.exists_idemImage' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.exists_idemImage

#check @TauCeti.SplitK0.of_idemImage
/--
info: 'TauCeti.SplitK0.of_idemImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.of_idemImage

#check @TauCeti.SplitK0.imageInvariant
/--
info: 'TauCeti.SplitK0.imageInvariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.imageInvariant

#check @TopComb.BurnsideRing.avgEnd
/--
info: 'TopComb.BurnsideRing.avgEnd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd

#check @TopComb.BurnsideRing.avgEnd_hom
/--
info: 'TopComb.BurnsideRing.avgEnd_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_hom

#check @TopComb.BurnsideRing.avgEnd_naturality
/--
info: 'TopComb.BurnsideRing.avgEnd_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_naturality

#check @TopComb.BurnsideRing.avgEnd_hom_actionHom
/--
info: 'TopComb.BurnsideRing.avgEnd_hom_actionHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_hom_actionHom

#check @TopComb.BurnsideRing.comp_avgEnd_hom
/--
info: 'TopComb.BurnsideRing.comp_avgEnd_hom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comp_avgEnd_hom

#check @TopComb.BurnsideRing.avgEnd_idem
/--
info: 'TopComb.BurnsideRing.avgEnd_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_idem

#check @TopComb.BurnsideRing.avgEnd_of_trivial
/--
info: 'TopComb.BurnsideRing.avgEnd_of_trivial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_of_trivial

#check @TopComb.BurnsideRing.avgEnd_tensor
/--
info: 'TopComb.BurnsideRing.avgEnd_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_tensor

#check @TopComb.BurnsideRing.avgEnd_of_simple
/--
info: 'TopComb.BurnsideRing.avgEnd_of_simple'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgEnd_of_simple

#check @TopComb.BurnsideRing.fibreRep
/--
info: 'TopComb.BurnsideRing.fibreRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreRep

#check @TopComb.BurnsideRing.fibreHom
/--
info: 'TopComb.BurnsideRing.fibreHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreHom

#check @TopComb.BurnsideRing.avgBundle
/--
info: 'TopComb.BurnsideRing.avgBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgBundle

#check @TopComb.BurnsideRing.fibreHom_avgBundle
/--
info: 'TopComb.BurnsideRing.fibreHom_avgBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.fibreHom_avgBundle

#check @TopComb.BurnsideRing.avgBundle_naturality
/--
info: 'TopComb.BurnsideRing.avgBundle_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgBundle_naturality

#check @TopComb.BurnsideRing.avgBundle_idem
/--
info: 'TopComb.BurnsideRing.avgBundle_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.avgBundle_idem

#check @TopComb.BurnsideRing.invariantK
/--
info: 'TopComb.BurnsideRing.invariantK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK

#check @TopComb.BurnsideRing.invariantK_of
/--
info: 'TopComb.BurnsideRing.invariantK_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_of

#check @TopComb.BurnsideRing.invariantK_of_id
/--
info: 'TopComb.BurnsideRing.invariantK_of_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_of_id

#check @TopComb.BurnsideRing.invariantK_of_zero
/--
info: 'TopComb.BurnsideRing.invariantK_of_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_of_zero

#check @TopComb.BurnsideRing.smul_inflateK_of
/--
info: 'TopComb.BurnsideRing.smul_inflateK_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.smul_inflateK_of

#check @TopComb.BurnsideRing.onFibre_avgBundle_tensor
/--
info: 'TopComb.BurnsideRing.onFibre_avgBundle_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_avgBundle_tensor

#check @TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_id
/--
info: 'TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_id

#check @TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_zero
/--
info: 'TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_smul_of_avgEnd_eq_zero

#check @TopComb.BurnsideRing.invariantK_smul_inflateK
/--
info: 'TopComb.BurnsideRing.invariantK_smul_inflateK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_smul_inflateK

#check @TopComb.lineSuspension
/--
info: 'TopComb.lineSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension

#check @TopComb.lineSuspensionInv
/--
info: 'TopComb.lineSuspensionInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspensionInv

#check @TopComb.lineSuspension_comp_inv
/--
info: 'TopComb.lineSuspension_comp_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension_comp_inv

#check @TopComb.lineSuspensionInv_comp
/--
info: 'TopComb.lineSuspensionInv_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspensionInv_comp

#check @TopComb.lineSuspension_naturality
/--
info: 'TopComb.lineSuspension_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension_naturality

#check @TopComb.lineSuspensionK
/--
info: 'TopComb.lineSuspensionK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspensionK

#check @TopComb.lineSuspensionK_natural
/--
info: 'TopComb.lineSuspensionK_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspensionK_natural

#check @TopComb.isCompactT2_quotSpace
/--
info: 'TopComb.isCompactT2_quotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_quotSpace

#check @TopComb.isCompactT2_quotSpace_ofSpace
/--
info: 'TopComb.isCompactT2_quotSpace_ofSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_quotSpace_ofSpace

#check @TopComb.isClosedEmbedding_fromSub
/--
info: 'TopComb.isClosedEmbedding_fromSub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_fromSub

#check @TopComb.isCollapse_toPair
/--
info: 'TopComb.isCollapse_toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_toPair

#check @TopComb.isCompactT2_suspendedPair
/--
info: 'TopComb.isCompactT2_suspendedPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_suspendedPair

#check @TopComb.isCompactT2_suspendedPair_sub
/--
info: 'TopComb.isCompactT2_suspendedPair_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_suspendedPair_sub

#check @TopComb.isCompactT2_suspendedPair_space
/--
info: 'TopComb.isCompactT2_suspendedPair_space'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactT2_suspendedPair_space

#check @TopComb.isClosedEmbedding_suspendedPairMap
/--
info: 'TopComb.isClosedEmbedding_suspendedPairMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_suspendedPairMap

#check @TopComb.isCollapse_suspendedPairMap
/--
info: 'TopComb.isCollapse_suspendedPairMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCollapse_suspendedPairMap

#check @TopComb.degreeKBoundary
/--
info: 'TopComb.degreeKBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBoundary

#check @TopComb.exact_degreeK_space
/--
info: 'TopComb.exact_degreeK_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_degreeK_space

#check @TopComb.exact_degreeK_pair
/--
info: 'TopComb.exact_degreeK_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_degreeK_pair

#check @TopComb.exact_degreeK_sub
/--
info: 'TopComb.exact_degreeK_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_degreeK_sub

#check @TopComb.degreeKBoundary_natural
/--
info: 'TopComb.degreeKBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBoundary_natural

#check @TopComb.exact_quotSpace
/--
info: 'TopComb.exact_quotSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_quotSpace

#check @TopComb.nearIdem
/--
info: 'TopComb.nearIdem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearIdem

#check @TopComb.pencilUnitOn_near
/--
info: 'TopComb.pencilUnitOn_near' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pencilUnitOn_near

#check @TopComb.nearIdem_mul_self
/--
info: 'TopComb.nearIdem_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearIdem_mul_self

#check @TopComb.nearIdem_of_idem
/--
info: 'TopComb.nearIdem_of_idem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearIdem_of_idem

#check @TopComb.map_nearIdem
/--
info: 'TopComb.map_nearIdem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_nearIdem

#check @TopComb.nearIdem_conj
/--
info: 'TopComb.nearIdem_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nearIdem_conj

#check @TopComb.continuousOn_nearIdem
/--
info: 'TopComb.continuousOn_nearIdem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_nearIdem

#check @TopComb.BurnsideRing.defect
/--
info: 'TopComb.BurnsideRing.defect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.defect

#check @TopComb.BurnsideRing.defect_eq_zero_iff
/--
info: 'TopComb.BurnsideRing.defect_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.defect_eq_zero_iff

#check @TopComb.BurnsideRing.continuous_defect
/--
info: 'TopComb.BurnsideRing.continuous_defect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_defect

#check @TopComb.BurnsideRing.nearIdemHom
/--
info: 'TopComb.BurnsideRing.nearIdemHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nearIdemHom

#check @TopComb.BurnsideRing.matrix_nearIdemHom
/--
info: 'TopComb.BurnsideRing.matrix_nearIdemHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrix_nearIdemHom

#check @TopComb.BurnsideRing.nearIdemHom_comp_self
/--
info: 'TopComb.BurnsideRing.nearIdemHom_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nearIdemHom_comp_self

#check @TopComb.BurnsideRing.nearIdemHom_of_idem
/--
info: 'TopComb.BurnsideRing.nearIdemHom_of_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nearIdemHom_of_idem

#check @TopComb.BurnsideRing.nearIdemHom_conj
/--
info: 'TopComb.BurnsideRing.nearIdemHom_conj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nearIdemHom_conj

#check @TopComb.BurnsideRing.matrixContinuous_nearIdemHom
/--
info: 'TopComb.BurnsideRing.matrixContinuous_nearIdemHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_nearIdemHom

#check @TopComb.BurnsideRing.actionIso
/--
info: 'TopComb.BurnsideRing.actionIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionIso

#check @TopComb.BurnsideRing.exists_idempotent_of_near
/--
info: 'TopComb.BurnsideRing.exists_idempotent_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_idempotent_of_near

#check @TopComb.BurnsideRing.extendEnd
/--
info: 'TopComb.BurnsideRing.extendEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.extendEnd

#check @TopComb.BurnsideRing.regular_extendEnd
/--
info: 'TopComb.BurnsideRing.regular_extendEnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regular_extendEnd

#check @TopComb.BurnsideRing.endDet
/--
info: 'TopComb.BurnsideRing.endDet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.endDet

#check @TopComb.BurnsideRing.continuous_endDet
/--
info: 'TopComb.BurnsideRing.continuous_endDet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_endDet

#check @TopComb.BurnsideRing.isIso_of_endDet
/--
info: 'TopComb.BurnsideRing.isIso_of_endDet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIso_of_endDet

#check @TopComb.BurnsideRing.endDet_id
/--
info: 'TopComb.BurnsideRing.endDet_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.endDet_id

#check @TopComb.BurnsideRing.endDet_pull
/--
info: 'TopComb.BurnsideRing.endDet_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.endDet_pull

#check @TopComb.BurnsideRing.isIso_of_endDet_comp
/--
info: 'TopComb.BurnsideRing.isIso_of_endDet_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIso_of_endDet_comp

#check @TauCeti.SplitK0.of_eq_of_split
/--
info: 'TauCeti.SplitK0.of_eq_of_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.of_eq_of_split

#check @TopComb.BurnsideRing.CutFunction
/--
info: 'TopComb.BurnsideRing.CutFunction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction

#check @TopComb.BurnsideRing.CutFunction.endo
/--
info: 'TopComb.BurnsideRing.CutFunction.endo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.endo

#check @TopComb.BurnsideRing.CutFunction.onFibre_endo
/--
info: 'TopComb.BurnsideRing.CutFunction.onFibre_endo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.onFibre_endo

#check @TopComb.BurnsideRing.CutFunction.endo_idem
/--
info: 'TopComb.BurnsideRing.CutFunction.endo_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.endo_idem

#check @TopComb.BurnsideRing.CutFunction.cutClass
/--
info: 'TopComb.BurnsideRing.CutFunction.cutClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.cutClass

#check @TopComb.BurnsideRing.CutFunction.of_trivial_unit
/--
info: 'TopComb.BurnsideRing.CutFunction.of_trivial_unit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.of_trivial_unit

#check @TopComb.BurnsideRing.CutFunction.resK_cutClass_of_one
/--
info: 'TopComb.BurnsideRing.CutFunction.resK_cutClass_of_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.resK_cutClass_of_one

#check @TopComb.BurnsideRing.CutFunction.resK_cutClass_of_zero
/--
info: 'TopComb.BurnsideRing.CutFunction.resK_cutClass_of_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CutFunction.resK_cutClass_of_zero

#check @TopComb.BurnsideRing.pointFunction
/--
info: 'TopComb.BurnsideRing.pointFunction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pointFunction

#check @TopComb.BurnsideRing.pushK_pointClass
/--
info: 'TopComb.BurnsideRing.pushK_pointClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_pointClass

#check @TopComb.BurnsideRing.idemAt
/--
info: 'TopComb.BurnsideRing.idemAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemAt

#check @TopComb.BurnsideRing.conj_retract_eq_id
/--
info: 'TopComb.BurnsideRing.conj_retract_eq_id' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conj_retract_eq_id

#check @TopComb.BurnsideRing.isoOfIdempotent
/--
info: 'TopComb.BurnsideRing.isoOfIdempotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isoOfIdempotent

#check @TopComb.BurnsideRing.pushRep
/--
info: 'TopComb.BurnsideRing.pushRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushRep

#check @TopComb.BurnsideRing.pushRep_actionHom_apply
/--
info: 'TopComb.BurnsideRing.pushRep_actionHom_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushRep_actionHom_apply

#check @TopComb.BurnsideRing.blockHom
/--
info: 'TopComb.BurnsideRing.blockHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.blockHom

#check @TopComb.BurnsideRing.blockHom_apply
/--
info: 'TopComb.BurnsideRing.blockHom_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.blockHom_apply

#check @TopComb.BurnsideRing.matrixContinuous_blockHom
/--
info: 'TopComb.BurnsideRing.matrixContinuous_blockHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_blockHom

#check @TopComb.BurnsideRing.pushProductHom
/--
info: 'TopComb.BurnsideRing.pushProductHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushProductHom

#check @TopComb.BurnsideRing.pushFunctor
/--
info: 'TopComb.BurnsideRing.pushFunctor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushFunctor

#check @TopComb.BurnsideRing.pushK
/--
info: 'TopComb.BurnsideRing.pushK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK

#check @TopComb.BurnsideRing.pushK_of
/--
info: 'TopComb.BurnsideRing.pushK_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_of

#check @TopComb.BurnsideRing.idemAt_pushFunctor
/--
info: 'TopComb.BurnsideRing.idemAt_pushFunctor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemAt_pushFunctor

#check @TopComb.BurnsideRing.sndK
/--
info: 'TopComb.BurnsideRing.sndK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sndK

#check @TopComb.BurnsideRing.pushRepTensorIso
/--
info: 'TopComb.BurnsideRing.pushRepTensorIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushRepTensorIso

#check @TopComb.BurnsideRing.pushK_mul
/--
info: 'TopComb.BurnsideRing.pushK_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_mul

#check @TopComb.BurnsideRing.resK_pushK
/--
info: 'TopComb.BurnsideRing.resK_pushK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_pushK

#check @TopComb.BurnsideRing.pushK_productBundleK
/--
info: 'TopComb.BurnsideRing.pushK_productBundleK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_productBundleK

#check @TopComb.BurnsideRing.pushK_one
/--
info: 'TopComb.BurnsideRing.pushK_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pushK_one

#check @TopComb.BurnsideRing.isFiniteSemisimpleCategory_fdRep
/--
info: 'TopComb.BurnsideRing.isFiniteSemisimpleCategory_fdRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isFiniteSemisimpleCategory_fdRep

#check @TopComb.BurnsideRing.regularFDRep
/--
info: 'TopComb.BurnsideRing.regularFDRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.regularFDRep

#check @TopComb.BurnsideRing.trivialActionHom
/--
info: 'TopComb.BurnsideRing.trivialActionHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionHom

#check @TopComb.BurnsideRing.trivialActionHom_tmul
/--
info: 'TopComb.BurnsideRing.trivialActionHom_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionHom_tmul

#check @TopComb.BurnsideRing.unitMultiplicity
/--
info: 'TopComb.BurnsideRing.unitMultiplicity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitMultiplicity

#check @TopComb.BurnsideRing.unitMultiplicity_basis
/--
info: 'TopComb.BurnsideRing.unitMultiplicity_basis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitMultiplicity_basis

#check @TopComb.BurnsideRing.unitMultiplicity_dual_mul
/--
info: 'TopComb.BurnsideRing.unitMultiplicity_dual_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitMultiplicity_dual_mul

#check @TopComb.BurnsideRing.invariantK_smul
/--
info: 'TopComb.BurnsideRing.invariantK_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.invariantK_smul

#check @TopComb.BurnsideRing.trivialActionHom_injective
/--
info: 'TopComb.BurnsideRing.trivialActionHom_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionHom_injective

#check @TopComb.BurnsideRing.trivialActionHom_surjective
/--
info: 'TopComb.BurnsideRing.trivialActionHom_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionHom_surjective

#check @TopComb.BurnsideRing.trivialActionK
/--
info: 'TopComb.BurnsideRing.trivialActionK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionK

#check @TopComb.BurnsideRing.trivialActionK_tmul
/--
info: 'TopComb.BurnsideRing.trivialActionK_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionK_tmul

#check @TopComb.BurnsideRing.trivialActionK_smul
/--
info: 'TopComb.BurnsideRing.trivialActionK_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionK_smul

#check @TopComb.BurnsideRing.trivialMap
/--
info: 'TopComb.BurnsideRing.trivialMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialMap

#check @TopComb.BurnsideRing.continuous_trivialMap
/--
info: 'TopComb.BurnsideRing.continuous_trivialMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_trivialMap

#check @TopComb.BurnsideRing.complexKMap
/--
info: 'TopComb.BurnsideRing.complexKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKMap

#check @TopComb.BurnsideRing.complexKMap_id
/--
info: 'TopComb.BurnsideRing.complexKMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKMap_id

#check @TopComb.BurnsideRing.complexKMap_comp
/--
info: 'TopComb.BurnsideRing.complexKMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKMap_comp

#check @TopComb.BurnsideRing.resK_inflateK
/--
info: 'TopComb.BurnsideRing.resK_inflateK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_inflateK

#check @TopComb.BurnsideRing.resK_trivialActionK
/--
info: 'TopComb.BurnsideRing.resK_trivialActionK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.resK_trivialActionK

#check @TauCeti.SplitK0.of_eq_sum_of_orthogonal
/--
info: 'TauCeti.SplitK0.of_eq_sum_of_orthogonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.of_eq_sum_of_orthogonal

#check @TauCeti.SplitK0.sum_comp_sum
/--
info: 'TauCeti.SplitK0.sum_comp_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.sum_comp_sum

#check @TauCeti.SplitK0.of_eq_sum_tensor
/--
info: 'TauCeti.SplitK0.of_eq_sum_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SplitK0.of_eq_sum_tensor

#check @TopComb.BurnsideRing.TrivialGSpace
/--
info: 'TopComb.BurnsideRing.TrivialGSpace' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.TrivialGSpace

#check @TopComb.BurnsideRing.TrivialGSpace.smul_eq
/--
info: 'TopComb.BurnsideRing.TrivialGSpace.smul_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.TrivialGSpace.smul_eq

#check @TopComb.BurnsideRing.ComplexK
/--
info: 'TopComb.BurnsideRing.ComplexK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ComplexK

#check @TopComb.BurnsideRing.inflateMap
/--
info: 'TopComb.BurnsideRing.inflateMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.inflateMap

#check @TopComb.BurnsideRing.underlyingMap
/--
info: 'TopComb.BurnsideRing.underlyingMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.underlyingMap

#check @TopComb.BurnsideRing.inflateFunctor
/--
info: 'TopComb.BurnsideRing.inflateFunctor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.inflateFunctor

#check @TopComb.BurnsideRing.inflateK
/--
info: 'TopComb.BurnsideRing.inflateK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.inflateK

#check @TopComb.BurnsideRing.underlyingK
/--
info: 'TopComb.BurnsideRing.underlyingK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.underlyingK

#check @TopComb.BurnsideRing.inflateK_of
/--
info: 'TopComb.BurnsideRing.inflateK_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.inflateK_of

#check @TopComb.BurnsideRing.underlyingK_inflateK
/--
info: 'TopComb.BurnsideRing.underlyingK_inflateK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.underlyingK_inflateK

#check @TopComb.BurnsideRing.valueHom
/--
info: 'TopComb.BurnsideRing.valueHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.valueHom

#check @TopComb.BurnsideRing.scalarHom
/--
info: 'TopComb.BurnsideRing.scalarHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.scalarHom

#check @TopComb.BurnsideRing.onFibre_sum
/--
info: 'TopComb.BurnsideRing.onFibre_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_sum

#check @TopComb.BurnsideRing.onFibre_scalarHom
/--
info: 'TopComb.BurnsideRing.onFibre_scalarHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_scalarHom

#check @TopComb.BurnsideRing.smul_id_comp_smul_id
/--
info: 'TopComb.BurnsideRing.smul_id_comp_smul_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.smul_id_comp_smul_id

#check @TopComb.BurnsideRing.sum_scalarHom_comp
/--
info: 'TopComb.BurnsideRing.sum_scalarHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_scalarHom_comp

#check @TopComb.BurnsideRing.scalarHom_aux
/--
info: 'TopComb.BurnsideRing.scalarHom_aux'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.scalarHom_aux

#check @TopComb.BurnsideRing.comp_eq_scalarHom
/--
info: 'TopComb.BurnsideRing.comp_eq_scalarHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comp_eq_scalarHom

#check @TopComb.BurnsideRing.exists_sum_smul_inflateK
/--
info: 'TopComb.BurnsideRing.exists_sum_smul_inflateK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_sum_smul_inflateK

#check @TopComb.BurnsideRing.complexKBott
/--
info: 'TopComb.BurnsideRing.complexKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKBott

#check @TopComb.BurnsideRing.complexKBott_tmul
/--
info: 'TopComb.BurnsideRing.complexKBott_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKBott_tmul

#check @TopComb.BurnsideRing.trivialFst
/--
info: 'TopComb.BurnsideRing.trivialFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialFst

#check @TopComb.BurnsideRing.trivialExternal
/--
info: 'TopComb.BurnsideRing.trivialExternal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialExternal

#check @TopComb.BurnsideRing.trivialExternal_tmul
/--
info: 'TopComb.BurnsideRing.trivialExternal_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialExternal_tmul

#check @TopComb.BurnsideRing.trivialActionLinear
/--
info: 'TopComb.BurnsideRing.trivialActionLinear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionLinear

#check @TopComb.BurnsideRing.complexKBottLinear
/--
info: 'TopComb.BurnsideRing.complexKBottLinear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.complexKBottLinear

#check @TopComb.BurnsideRing.trivialExternal_trivialActionK
/--
info: 'TopComb.BurnsideRing.trivialExternal_trivialActionK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialExternal_trivialActionK

#check @TopComb.BurnsideRing.trivialExternal_bijective
/--
info: 'TopComb.BurnsideRing.trivialExternal_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialExternal_bijective

#check @TopComb.BurnsideRing.trivialActionBott
/--
info: 'TopComb.BurnsideRing.trivialActionBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionBott

#check @TopComb.BurnsideRing.trivialActionBott_tmul
/--
info: 'TopComb.BurnsideRing.trivialActionBott_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialActionBott_tmul

#check @TopComb.BurnsideRing.twistRep
/--
info: 'TopComb.BurnsideRing.twistRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistRep

#check @TopComb.BurnsideRing.actionHom_twistRep
/--
info: 'TopComb.BurnsideRing.actionHom_twistRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_twistRep

#check @TopComb.BurnsideRing.twistFamily
/--
info: 'TopComb.BurnsideRing.twistFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistFamily

#check @TopComb.BurnsideRing.twistFamilyMap
/--
info: 'TopComb.BurnsideRing.twistFamilyMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistFamilyMap

#check @TopComb.BurnsideRing.twist
/--
info: 'TopComb.BurnsideRing.twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twist

#check @TopComb.BurnsideRing.onFibre
/--
info: 'TopComb.BurnsideRing.onFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre

#check @TopComb.BurnsideRing.hom_ext_onFibre
/--
info: 'TopComb.BurnsideRing.hom_ext_onFibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hom_ext_onFibre

#check @TopComb.BurnsideRing.onFibre_comp
/--
info: 'TopComb.BurnsideRing.onFibre_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_comp

#check @TopComb.BurnsideRing.onFibre_id
/--
info: 'TopComb.BurnsideRing.onFibre_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_id

#check @TopComb.BurnsideRing.onFibre_zero
/--
info: 'TopComb.BurnsideRing.onFibre_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_zero

#check @TopComb.BurnsideRing.onFibre_add
/--
info: 'TopComb.BurnsideRing.onFibre_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_add

#check @TopComb.BurnsideRing.onFibre_neg
/--
info: 'TopComb.BurnsideRing.onFibre_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_neg

#check @TopComb.BurnsideRing.onFibre_sub
/--
info: 'TopComb.BurnsideRing.onFibre_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_sub

#check @TopComb.BurnsideRing.twistMap
/--
info: 'TopComb.BurnsideRing.twistMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistMap

#check @TopComb.BurnsideRing.onFibre_twistMap
/--
info: 'TopComb.BurnsideRing.onFibre_twistMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_twistMap

#check @TopComb.BurnsideRing.ambientFun
/--
info: 'TopComb.BurnsideRing.ambientFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun

#check @TopComb.BurnsideRing.matrixContinuous_ambientFun
/--
info: 'TopComb.BurnsideRing.matrixContinuous_ambientFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_ambientFun

#check @TopComb.BurnsideRing.ambientFun_naturality
/--
info: 'TopComb.BurnsideRing.ambientFun_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_naturality

#check @TopComb.BurnsideRing.ambientFun_eq_zero_iff
/--
info: 'TopComb.BurnsideRing.ambientFun_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_eq_zero_iff

#check @TopComb.BurnsideRing.scaleTo
/--
info: 'TopComb.BurnsideRing.scaleTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.scaleTo

#check @TopComb.BurnsideRing.onFibre_scaleTo
/--
info: 'TopComb.BurnsideRing.onFibre_scaleTo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_scaleTo

#check @TopComb.BurnsideRing.scaleFrom
/--
info: 'TopComb.BurnsideRing.scaleFrom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.scaleFrom

#check @TopComb.BurnsideRing.onFibre_scaleFrom
/--
info: 'TopComb.BurnsideRing.onFibre_scaleFrom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.onFibre_scaleFrom

#check @TopComb.BurnsideRing.twistVecIso
/--
info: 'TopComb.BurnsideRing.twistVecIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistVecIso

#check @TopComb.BurnsideRing.twistVecIso_naturality
/--
info: 'TopComb.BurnsideRing.twistVecIso_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistVecIso_naturality

#check @TopComb.BurnsideRing.twistVecIso_action
/--
info: 'TopComb.BurnsideRing.twistVecIso_action'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistVecIso_action

#check @TopComb.BurnsideRing.twistIso
/--
info: 'TopComb.BurnsideRing.twistIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistIso

#check @TopComb.BurnsideRing.of_twist
/--
info: 'TopComb.BurnsideRing.of_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.of_twist

#check @TopComb.BurnsideRing.continuous_of_norm_le
/--
info: 'TopComb.BurnsideRing.continuous_of_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_of_norm_le

#check @TopComb.BurnsideRing.exists_rescaling
/--
info: 'TopComb.BurnsideRing.exists_rescaling'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_rescaling

#check @TopComb.BurnsideRing.MatrixContinuous.smul_fun
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.smul_fun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.smul_fun

#check @TopComb.BurnsideRing.MatrixContinuous.prodMk
/--
info: 'TopComb.BurnsideRing.MatrixContinuous.prodMk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.MatrixContinuous.prodMk

#check @TopComb.BurnsideRing.isoOfComplement
/--
info: 'TopComb.BurnsideRing.isoOfComplement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isoOfComplement

#check @TopComb.BurnsideRing.exists_splitting_sum
/--
info: 'TopComb.BurnsideRing.exists_splitting_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_splitting_sum

#check @TopComb.BurnsideRing.mul_inv_smul
/--
info: 'TopComb.BurnsideRing.mul_inv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mul_inv_smul

#check @TopComb.BurnsideRing.mulMap
/--
info: 'TopComb.BurnsideRing.mulMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulMap

#check @TopComb.BurnsideRing.divMap
/--
info: 'TopComb.BurnsideRing.divMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.divMap

#check @TopComb.BurnsideRing.mulMap_divMap
/--
info: 'TopComb.BurnsideRing.mulMap_divMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulMap_divMap

#check @TopComb.BurnsideRing.divMap_mulMap
/--
info: 'TopComb.BurnsideRing.divMap_mulMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.divMap_mulMap

#check @TopComb.BurnsideRing.mulMap_naturality
/--
info: 'TopComb.BurnsideRing.mulMap_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mulMap_naturality

#check @TopComb.BurnsideRing.divMap_comp_eq
/--
info: 'TopComb.BurnsideRing.divMap_comp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.divMap_comp_eq

#check @TopComb.BurnsideRing.twistMap_comp
/--
info: 'TopComb.BurnsideRing.twistMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistMap_comp

#check @TopComb.BurnsideRing.twistMap_id
/--
info: 'TopComb.BurnsideRing.twistMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistMap_id

#check @TopComb.BurnsideRing.twistMap_add
/--
info: 'TopComb.BurnsideRing.twistMap_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistMap_add

#check @TopComb.BurnsideRing.twistMap_sub
/--
info: 'TopComb.BurnsideRing.twistMap_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.twistMap_sub

#check @TopComb.BurnsideRing.clutchHom
/--
info: 'TopComb.BurnsideRing.clutchHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.clutchHom

#check @TopComb.BurnsideRing.clutchHom_comp
/--
info: 'TopComb.BurnsideRing.clutchHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.clutchHom_comp

#check @TopComb.BurnsideRing.nonempty_iso_twist
/--
info: 'TopComb.BurnsideRing.nonempty_iso_twist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_twist

#check @TopComb.BurnsideRing.lineClass_smul_of_pull_eq_zero
/--
info: 'TopComb.BurnsideRing.lineClass_smul_of_pull_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.lineClass_smul_of_pull_eq_zero

#check @TopComb.BurnsideRing.clutchIdem
/--
info: 'TopComb.BurnsideRing.clutchIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.clutchIdem

#check @TopComb.BurnsideRing.clutchIdem_comp
/--
info: 'TopComb.BurnsideRing.clutchIdem_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.clutchIdem_comp

#check @TopComb.BurnsideRing.exists_pull_eq_sub_lineClass_smul
/--
info: 'TopComb.BurnsideRing.exists_pull_eq_sub_lineClass_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_pull_eq_sub_lineClass_smul
