module

import TopComb.MiddleDimension.BallFunction
import TopComb.MiddleDimension.CapValues
import TopComb.MiddleDimension.CollarDuality
import TopComb.MiddleDimension.CollarPush
import TopComb.MiddleDimension.ContractibleFilling
import TopComb.MiddleDimension.EvenForms
import TopComb.MiddleDimension.FillingForm
import TopComb.MiddleDimension.GluedMaps
import TopComb.MiddleDimension.HasseMinkowski
import TopComb.MiddleDimension.HeightFunction
import TopComb.MiddleDimension.HomotopySpheres
import TopComb.MiddleDimension.IntegralClasses
import TopComb.MiddleDimension.IsotropicSphere
import TopComb.MiddleDimension.IsotropicTube
import TopComb.MiddleDimension.LevelAlgebra
import TopComb.MiddleDimension.LevelEnd
import TopComb.MiddleDimension.LevelFilling
import TopComb.MiddleDimension.LevelHomology
import TopComb.MiddleDimension.LevelManifold
import TopComb.MiddleDimension.LineProduct
import TopComb.MiddleDimension.LocalValue
import TopComb.MiddleDimension.MiddleForm
import TopComb.MiddleDimension.PairDifferences
import TopComb.MiddleDimension.RankReduction
import TopComb.MiddleDimension.SphereClasses
import TopComb.MiddleDimension.SphereProducts
import TopComb.MiddleDimension.SphereRecognition
import TopComb.MiddleDimension.SquareFormula
import TopComb.MiddleDimension.StripTopology
import TopComb.MiddleDimension.TameFlows
import TopComb.MiddleDimension.TubeComplement

/-! # Axiom audit of the library: framed fillings in the middle dimension

Prints the statements on framed fillings of homotopy spheres, on the reduction of their middle
homology groups and on boundaries of contractible manifolds that are used for Section VI.9 of
Bredon's *Introduction to Compact Transformation Groups* and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/MiddleDimension.lean`. -/

#check TopComb.OpenCollar.reparamFun
/-- info: 'TopComb.OpenCollar.reparamFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.reparamFun

#check TopComb.OpenCollar.reparamFun_of_le
/-- info: 'TopComb.OpenCollar.reparamFun_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.reparamFun_of_le

#check TopComb.OpenCollar.dist_reparamFun
/-- info: 'TopComb.OpenCollar.dist_reparamFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.dist_reparamFun

#check TopComb.OpenCollar.continuous_reparamFun
/-- info: 'TopComb.OpenCollar.continuous_reparamFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.continuous_reparamFun

#check TopComb.OpenCollar.exists_reparam
/-- info: 'TopComb.OpenCollar.exists_reparam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_reparam

#check TopComb.OpenCollar.exists_push_out
/-- info: 'TopComb.OpenCollar.exists_push_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_push_out

#check TopComb.OpenCollar.exists_push_in
/-- info: 'TopComb.OpenCollar.exists_push_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.exists_push_in

#check TopComb.MiddleDimension.ballProfile
/-- info: 'TopComb.MiddleDimension.ballProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ballProfile

#check TopComb.MiddleDimension.collarProfile
/-- info: 'TopComb.MiddleDimension.collarProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile

#check TopComb.MiddleDimension.contDiff_ballProfile
/-- info: 'TopComb.MiddleDimension.contDiff_ballProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contDiff_ballProfile

#check TopComb.MiddleDimension.contDiff_collarProfile
/-- info: 'TopComb.MiddleDimension.contDiff_collarProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contDiff_collarProfile

#check TopComb.MiddleDimension.ballProfile_of_le
/-- info: 'TopComb.MiddleDimension.ballProfile_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ballProfile_of_le

#check TopComb.MiddleDimension.ballProfile_of_ge
/-- info: 'TopComb.MiddleDimension.ballProfile_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ballProfile_of_ge

#check TopComb.MiddleDimension.ballProfile_mem
/-- info: 'TopComb.MiddleDimension.ballProfile_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ballProfile_mem

#check TopComb.MiddleDimension.collarProfile_of_le
/-- info: 'TopComb.MiddleDimension.collarProfile_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_of_le

#check TopComb.MiddleDimension.collarProfile_of_ge
/-- info: 'TopComb.MiddleDimension.collarProfile_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_of_ge

#check TopComb.MiddleDimension.collarProfile_mem
/-- info: 'TopComb.MiddleDimension.collarProfile_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_mem

#check TopComb.MiddleDimension.collarProfile_nonneg
/-- info: 'TopComb.MiddleDimension.collarProfile_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_nonneg

#check TopComb.MiddleDimension.collarProfile_le_iff
/-- info: 'TopComb.MiddleDimension.collarProfile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_le_iff

#check TopComb.MiddleDimension.collarProfile_eq_iff
/-- info: 'TopComb.MiddleDimension.collarProfile_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarProfile_eq_iff

#check TopComb.MiddleDimension.exists_ball_chart
/-- info: 'TopComb.MiddleDimension.exists_ball_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_ball_chart

#check TopComb.MiddleDimension.IsBallFunction
/-- info: 'TopComb.MiddleDimension.IsBallFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsBallFunction

#check TopComb.MiddleDimension.exists_isBallFunction
/-- info: 'TopComb.MiddleDimension.exists_isBallFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isBallFunction

#check TopComb.MiddleDimension.cycleValue_of_isCoboundary
/-- info: 'TopComb.MiddleDimension.cycleValue_of_isCoboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cycleValue_of_isCoboundary

#check TopComb.MiddleDimension.cycleValue_add
/-- info: 'TopComb.MiddleDimension.cycleValue_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cycleValue_add

#check TopComb.MiddleDimension.cycleValue_smul
/-- info: 'TopComb.MiddleDimension.cycleValue_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cycleValue_smul

#check TopComb.MiddleDimension.cycleValue_congr
/-- info: 'TopComb.MiddleDimension.cycleValue_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cycleValue_congr

#check TopComb.MiddleDimension.absEval
/-- info: 'TopComb.MiddleDimension.absEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval

#check TopComb.MiddleDimension.absEval_eq
/-- info: 'TopComb.MiddleDimension.absEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_eq

#check TopComb.MiddleDimension.absEval_add
/-- info: 'TopComb.MiddleDimension.absEval_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_add

#check TopComb.MiddleDimension.absEvalHom
/-- info: 'TopComb.MiddleDimension.absEvalHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEvalHom

#check TopComb.MiddleDimension.absEvalHom_apply
/-- info: 'TopComb.MiddleDimension.absEvalHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEvalHom_apply

#check TopComb.MiddleDimension.absEval_absPull
/-- info: 'TopComb.MiddleDimension.absEval_absPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_absPull

#check TopComb.MiddleDimension.simplexChain
/-- info: 'TopComb.MiddleDimension.simplexChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.simplexChain

#check TopComb.MiddleDimension.ιChainComplex_apply
/-- info: 'TopComb.MiddleDimension.ιChainComplex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ιChainComplex_apply

#check TopComb.MiddleDimension.chainValue_simplexChain
/-- info: 'TopComb.MiddleDimension.chainValue_simplexChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.chainValue_simplexChain

#check TopComb.MiddleDimension.chain_hom_ext
/-- info: 'TopComb.MiddleDimension.chain_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.chain_hom_ext

#check TopComb.MiddleDimension.IsIntegralCocycle
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle

#check TopComb.MiddleDimension.exists_isIntegralCocycle
/-- info: 'TopComb.MiddleDimension.exists_isIntegralCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isIntegralCocycle

#check TopComb.MiddleDimension.downIso
/-- info: 'TopComb.MiddleDimension.downIso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.downIso

#check TopComb.MiddleDimension.chainValue_eq_comp
/-- info: 'TopComb.MiddleDimension.chainValue_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.chainValue_eq_comp

#check TopComb.MiddleDimension.vanishesOn_of_comp
/-- info: 'TopComb.MiddleDimension.vanishesOn_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.vanishesOn_of_comp

#check TopComb.MiddleDimension.isCocycle_of_comp
/-- info: 'TopComb.MiddleDimension.isCocycle_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isCocycle_of_comp

#check TopComb.MiddleDimension.IsIntegralCocycle.vanishesOn
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.vanishesOn

#check TopComb.MiddleDimension.IsIntegralCocycle.isCocycle
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.isCocycle

#check TopComb.MiddleDimension.exists_comp_of_vanishesOn
/-- info: 'TopComb.MiddleDimension.exists_comp_of_vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_comp_of_vanishesOn

#check TopComb.MiddleDimension.exists_isIntegralCocycle_of_isCocycle
/-- info: 'TopComb.MiddleDimension.exists_isIntegralCocycle_of_isCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isIntegralCocycle_of_isCocycle

#check TopComb.MiddleDimension.IsIntegralCocycle.cycleValue_cap
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.cycleValue_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.cycleValue_cap

#check TopComb.MiddleDimension.IntegralH
/-- info: 'TopComb.MiddleDimension.IntegralH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IntegralH

#check TopComb.MiddleDimension.capClass
/-- info: 'TopComb.MiddleDimension.capClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.capClass

#check TopComb.MiddleDimension.IsIntegralCocycle.add
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.add

#check TopComb.MiddleDimension.IsIntegralCocycle.sub
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.sub

#check TopComb.MiddleDimension.IsIntegralCocycle.exists_coboundary
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.exists_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.exists_coboundary

#check TopComb.MiddleDimension.coboundary_cast
/-- info: 'TopComb.MiddleDimension.coboundary_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.coboundary_cast

#check TopComb.MiddleDimension.isCocycle_cast
/-- info: 'TopComb.MiddleDimension.isCocycle_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isCocycle_cast

#check TopComb.MiddleDimension.vanishesOn_cast
/-- info: 'TopComb.MiddleDimension.vanishesOn_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.vanishesOn_cast

#check TopComb.MiddleDimension.chainValue_cast
/-- info: 'TopComb.MiddleDimension.chainValue_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.chainValue_cast

#check TopComb.MiddleDimension.exists_castClass
/-- info: 'TopComb.MiddleDimension.exists_castClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_castClass

#check TopComb.MiddleDimension.castClass_unique
/-- info: 'TopComb.MiddleDimension.castClass_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.castClass_unique

#check TopComb.MiddleDimension.castClass
/-- info: 'TopComb.MiddleDimension.castClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.castClass

#check TopComb.MiddleDimension.IsIntegralCocycle.relRepresents
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.relRepresents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.relRepresents

#check TopComb.MiddleDimension.absEval_cap
/-- info: 'TopComb.MiddleDimension.absEval_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_cap

#check TopComb.MiddleDimension.absEval_castClass
/-- info: 'TopComb.MiddleDimension.absEval_castClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_castClass

#check TopComb.MiddleDimension.leftCup_toAbs_of_even
/-- info: 'TopComb.MiddleDimension.leftCup_toAbs_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.leftCup_toAbs_of_even

#check TopComb.MiddleDimension.exists_chainValue_eq
/-- info: 'TopComb.MiddleDimension.exists_chainValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_chainValue_eq

#check TopComb.MiddleDimension.surjective_kronecker
/-- info: 'TopComb.MiddleDimension.surjective_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.surjective_kronecker

#check TopComb.MiddleDimension.injective_kronecker
/-- info: 'TopComb.MiddleDimension.injective_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.injective_kronecker

#check TopComb.MiddleDimension.exists_absEval_eq
/-- info: 'TopComb.MiddleDimension.exists_absEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_absEval_eq

#check TopComb.MiddleDimension.eq_zero_of_absEval
/-- info: 'TopComb.MiddleDimension.eq_zero_of_absEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_zero_of_absEval

#check TopComb.MiddleDimension.surjective_capFundamentalClassOn
/-- info: 'TopComb.MiddleDimension.surjective_capFundamentalClassOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.surjective_capFundamentalClassOn

#check TopComb.MiddleDimension.exists_dualityClass
/-- info: 'TopComb.MiddleDimension.exists_dualityClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_dualityClass

#check TopComb.MiddleDimension.isSubmanifoldAt_level
/-- info: 'TopComb.MiddleDimension.isSubmanifoldAt_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isSubmanifoldAt_level

#check TopComb.MiddleDimension.exists_levelManifold
/-- info: 'TopComb.MiddleDimension.exists_levelManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_levelManifold

#check TopComb.MiddleDimension.injective_mfderiv_level
/-- info: 'TopComb.MiddleDimension.injective_mfderiv_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.injective_mfderiv_level

#check TopComb.MiddleDimension.mfderiv_level_eq_zero
/-- info: 'TopComb.MiddleDimension.mfderiv_level_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mfderiv_level_eq_zero

#check TopComb.MiddleDimension.conormal
/-- info: 'TopComb.MiddleDimension.conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.conormal

#check TopComb.MiddleDimension.conormal_apply
/-- info: 'TopComb.MiddleDimension.conormal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.conormal_apply

#check TopComb.MiddleDimension.continuous_conormal
/-- info: 'TopComb.MiddleDimension.continuous_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.continuous_conormal

#check TopComb.MiddleDimension.normalVector
/-- info: 'TopComb.MiddleDimension.normalVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.normalVector

#check TopComb.MiddleDimension.conormal_normalVector_ne_zero
/-- info: 'TopComb.MiddleDimension.conormal_normalVector_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.conormal_normalVector_ne_zero

#check TopComb.MiddleDimension.levelFraming
/-- info: 'TopComb.MiddleDimension.levelFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.levelFraming

#check TopComb.MiddleDimension.isFraming_level
/-- info: 'TopComb.MiddleDimension.isFraming_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isFraming_level

#check TopComb.MiddleDimension.stabilize
/-- info: 'TopComb.MiddleDimension.stabilize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.stabilize

#check TopComb.MiddleDimension.stabilize_framing
/-- info: 'TopComb.MiddleDimension.stabilize_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.stabilize_framing

#check TopComb.MiddleDimension.index_stabilize
/-- info: 'TopComb.MiddleDimension.index_stabilize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.index_stabilize

#check TopComb.MiddleDimension.IsLevelEnd
/-- info: 'TopComb.MiddleDimension.IsLevelEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsLevelEnd

#check TopComb.MiddleDimension.IsLevelEnd.exists_collar
/-- info: 'TopComb.MiddleDimension.IsLevelEnd.exists_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsLevelEnd.exists_collar

#check TopComb.MiddleDimension.IsLevelEnd.exists_filling
/-- info: 'TopComb.MiddleDimension.IsLevelEnd.exists_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsLevelEnd.exists_filling

#check TopComb.MiddleDimension.lineCharts
/-- info: 'TopComb.MiddleDimension.lineCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.lineCharts

#check TopComb.MiddleDimension.isManifold_line
/-- info: 'TopComb.MiddleDimension.isManifold_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isManifold_line

#check TopComb.MiddleDimension.contMDiffAt_line_iff
/-- info: 'TopComb.MiddleDimension.contMDiffAt_line_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiffAt_line_iff

#check TopComb.MiddleDimension.contMDiffAt_to_line_iff
/-- info: 'TopComb.MiddleDimension.contMDiffAt_to_line_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiffAt_to_line_iff

#check TopComb.MiddleDimension.contMDiff_line_fst
/-- info: 'TopComb.MiddleDimension.contMDiff_line_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiff_line_fst

#check TopComb.MiddleDimension.contMDiff_line_snd
/-- info: 'TopComb.MiddleDimension.contMDiff_line_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiff_line_snd

#check TopComb.MiddleDimension.mfderiv_line_fst
/-- info: 'TopComb.MiddleDimension.mfderiv_line_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mfderiv_line_fst

#check TopComb.MiddleDimension.mfderiv_line_snd
/-- info: 'TopComb.MiddleDimension.mfderiv_line_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mfderiv_line_snd

#check TopComb.MiddleDimension.contMDiff_line_slice
/-- info: 'TopComb.MiddleDimension.contMDiff_line_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiff_line_slice

#check TopComb.MiddleDimension.mfderiv_line_slice
/-- info: 'TopComb.MiddleDimension.mfderiv_line_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mfderiv_line_slice

#check TopComb.MiddleDimension.lineFraming
/-- info: 'TopComb.MiddleDimension.lineFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.lineFraming

#check TopComb.MiddleDimension.lineFraming_apply
/-- info: 'TopComb.MiddleDimension.lineFraming_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.lineFraming_apply

#check TopComb.MiddleDimension.isFraming_line
/-- info: 'TopComb.MiddleDimension.isFraming_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isFraming_line

#check TopComb.MiddleDimension.IsConstantOnTube
/-- info: 'TopComb.MiddleDimension.IsConstantOnTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsConstantOnTube

#check TopComb.MiddleDimension.IsConstantOnTube.apply_of_mem
/-- info: 'TopComb.MiddleDimension.IsConstantOnTube.apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsConstantOnTube.apply_of_mem

#check TopComb.MiddleDimension.IsConstantOnTube.mem_compl
/-- info: 'TopComb.MiddleDimension.IsConstantOnTube.mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsConstantOnTube.mem_compl

#check TopComb.MiddleDimension.glue
/-- info: 'TopComb.MiddleDimension.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.glue

#check TopComb.MiddleDimension.glue_left
/-- info: 'TopComb.MiddleDimension.glue_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.glue_left

#check TopComb.MiddleDimension.glue_right
/-- info: 'TopComb.MiddleDimension.glue_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.glue_right

#check TopComb.MiddleDimension.continuous_glue
/-- info: 'TopComb.MiddleDimension.continuous_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.continuous_glue

#check TopComb.MiddleDimension.contMDiff_glue
/-- info: 'TopComb.MiddleDimension.contMDiff_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiff_glue

#check TopComb.MiddleDimension.tameStrip_of_flow
/-- info: 'TopComb.MiddleDimension.tameStrip_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.tameStrip_of_flow

#check TopComb.MiddleDimension.IsHeight
/-- info: 'TopComb.MiddleDimension.IsHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight

#check TopComb.MiddleDimension.exists_isHeight
/-- info: 'TopComb.MiddleDimension.exists_isHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isHeight

#check TopComb.MiddleDimension.IsHeight.exists_left
/-- info: 'TopComb.MiddleDimension.IsHeight.exists_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.exists_left

#check TopComb.MiddleDimension.mem_compl_of_height
/-- info: 'TopComb.MiddleDimension.mem_compl_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mem_compl_of_height

#check TopComb.MiddleDimension.heightSlice
/-- info: 'TopComb.MiddleDimension.heightSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.heightSlice

#check TopComb.MiddleDimension.IsHeight.height_slice
/-- info: 'TopComb.MiddleDimension.IsHeight.height_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.height_slice

#check TopComb.MiddleDimension.isEmbedding_heightSlice
/-- info: 'TopComb.MiddleDimension.isEmbedding_heightSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isEmbedding_heightSlice

#check TopComb.MiddleDimension.IsHeight.range_slice
/-- info: 'TopComb.MiddleDimension.IsHeight.range_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.range_slice

#check TopComb.MiddleDimension.IsHeight.levelHomeomorph
/-- info: 'TopComb.MiddleDimension.IsHeight.levelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.levelHomeomorph

#check TopComb.MiddleDimension.IsHeight.coe_levelHomeomorph
/-- info: 'TopComb.MiddleDimension.IsHeight.coe_levelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.coe_levelHomeomorph

#check TopComb.MiddleDimension.IsHeight.mfderiv_left
/-- info: 'TopComb.MiddleDimension.IsHeight.mfderiv_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.mfderiv_left

#check TopComb.MiddleDimension.IsHeight.notMem_tube
/-- info: 'TopComb.MiddleDimension.IsHeight.notMem_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.notMem_tube

#check TopComb.MiddleDimension.IsHeight.mfderiv_ne_zero
/-- info: 'TopComb.MiddleDimension.IsHeight.mfderiv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.mfderiv_ne_zero

#check TopComb.MiddleDimension.isConstantOnTube_flow
/-- info: 'TopComb.MiddleDimension.isConstantOnTube_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isConstantOnTube_flow

#check TopComb.MiddleDimension.IsHeight.tameStrip
/-- info: 'TopComb.MiddleDimension.IsHeight.tameStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.tameStrip

#check TopComb.MiddleDimension.isConstantOnTube_clamp
/-- info: 'TopComb.MiddleDimension.isConstantOnTube_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isConstantOnTube_clamp

#check TopComb.MiddleDimension.IsHeight.exists_retraction
/-- info: 'TopComb.MiddleDimension.IsHeight.exists_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.exists_retraction

#check TopComb.MiddleDimension.endDist
/-- info: 'TopComb.MiddleDimension.endDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endDist

#check TopComb.MiddleDimension.endDist_left
/-- info: 'TopComb.MiddleDimension.endDist_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endDist_left

#check TopComb.MiddleDimension.endDist_right
/-- info: 'TopComb.MiddleDimension.endDist_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endDist_right

#check TopComb.MiddleDimension.continuous_endDist
/-- info: 'TopComb.MiddleDimension.continuous_endDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.continuous_endDist

#check TopComb.MiddleDimension.exists_left_of_endDist
/-- info: 'TopComb.MiddleDimension.exists_left_of_endDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_left_of_endDist

#check TopComb.MiddleDimension.intoCompl
/-- info: 'TopComb.MiddleDimension.intoCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.intoCompl

#check TopComb.MiddleDimension.coe_intoCompl
/-- info: 'TopComb.MiddleDimension.coe_intoCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.coe_intoCompl

#check TopComb.MiddleDimension.intoCompl_coe
/-- info: 'TopComb.MiddleDimension.intoCompl_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.intoCompl_coe

#check TopComb.MiddleDimension.endMap
/-- info: 'TopComb.MiddleDimension.endMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endMap

#check TopComb.MiddleDimension.endProj
/-- info: 'TopComb.MiddleDimension.endProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endProj

#check TopComb.MiddleDimension.endProj_left
/-- info: 'TopComb.MiddleDimension.endProj_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.endProj_left

#check TopComb.MiddleDimension.contMDiffAt_endProj
/-- info: 'TopComb.MiddleDimension.contMDiffAt_endProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiffAt_endProj

#check TopComb.MiddleDimension.contMDiffAt_intoCompl
/-- info: 'TopComb.MiddleDimension.contMDiffAt_intoCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiffAt_intoCompl

#check TopComb.MiddleDimension.contMDiffAt_endMap
/-- info: 'TopComb.MiddleDimension.contMDiffAt_endMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contMDiffAt_endMap

#check TopComb.MiddleDimension.mfderiv_endMap
/-- info: 'TopComb.MiddleDimension.mfderiv_endMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mfderiv_endMap

#check TopComb.MiddleDimension.ExtendsFraming
/-- info: 'TopComb.MiddleDimension.ExtendsFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ExtendsFraming

#check TopComb.MiddleDimension.ExtendsFraming.apply
/-- info: 'TopComb.MiddleDimension.ExtendsFraming.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ExtendsFraming.apply

#check TopComb.MiddleDimension.ExtendsFraming.apply_endMap
/-- info: 'TopComb.MiddleDimension.ExtendsFraming.apply_endMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ExtendsFraming.apply_endMap

#check TopComb.MiddleDimension.ExtendsFraming.apply_snd
/-- info: 'TopComb.MiddleDimension.ExtendsFraming.apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ExtendsFraming.apply_snd

#check TopComb.MiddleDimension.IsHeight.exists_isLevelEnd
/-- info: 'TopComb.MiddleDimension.IsHeight.exists_isLevelEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.exists_isLevelEnd

#check TopComb.MiddleDimension.IsIntegralCocycle.eq_zero_of_coboundary
/-- info: 'TopComb.MiddleDimension.IsIntegralCocycle.eq_zero_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsIntegralCocycle.eq_zero_of_coboundary

#check TopComb.MiddleDimension.bijective_castClass_int
/-- info: 'TopComb.MiddleDimension.bijective_castClass_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.bijective_castClass_int

#check TopComb.MiddleDimension.leftCup_toAbs
/-- info: 'TopComb.MiddleDimension.leftCup_toAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.leftCup_toAbs

#check TopComb.MiddleDimension.IsMiddlePair
/-- info: 'TopComb.MiddleDimension.IsMiddlePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair

#check TopComb.MiddleDimension.map_int_smul
/-- info: 'TopComb.MiddleDimension.map_int_smul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.map_int_smul

#check TopComb.MiddleDimension.projective_of_subsingleton
/-- info: 'TopComb.MiddleDimension.projective_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.projective_of_subsingleton

#check TopComb.MiddleDimension.subsingleton_absH
/-- info: 'TopComb.MiddleDimension.subsingleton_absH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_absH

#check TopComb.MiddleDimension.IsMiddlePair.bijective_toAbs
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.bijective_toAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.bijective_toAbs

#check TopComb.MiddleDimension.IsMiddlePair.subsingleton_succ
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.subsingleton_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.subsingleton_succ

#check TopComb.MiddleDimension.IsMiddlePair.dual
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.dual

#check TopComb.MiddleDimension.IsMiddlePair.capClass_dual
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.capClass_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.capClass_dual

#check TopComb.MiddleDimension.IsMiddlePair.dualClass
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.dualClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.dualClass

#check TopComb.MiddleDimension.IsMiddlePair.absEval_eq_pairEval
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.absEval_eq_pairEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.absEval_eq_pairEval

#check TopComb.MiddleDimension.IsMiddlePair.form
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.form

#check TopComb.MiddleDimension.IsMiddlePair.form_apply
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.form_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.form_apply

#check TopComb.MiddleDimension.IsMiddlePair.cast_form
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.cast_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.cast_form

#check TopComb.MiddleDimension.IsMiddlePair.cast_form_eq_pairEval
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.cast_form_eq_pairEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.cast_form_eq_pairEval

#check TopComb.MiddleDimension.IsMiddlePair.form_symm
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.form_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.form_symm

#check TopComb.MiddleDimension.IsMiddlePair.pairForm_eq
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.pairForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.pairForm_eq

#check TopComb.MiddleDimension.IsMiddlePair.exists_form_eq
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.exists_form_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.exists_form_eq

#check TopComb.MiddleDimension.IsMiddlePair.eq_zero_of_form
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.eq_zero_of_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.eq_zero_of_form

#check TopComb.MiddleDimension.IsMiddlePair.isTorsionFree
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.isTorsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.isTorsionFree

#check TopComb.MiddleDimension.IsMiddlePair.exists_basis
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.exists_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.exists_basis

#check TopComb.MiddleDimension.toPair
/-- info: 'TopComb.MiddleDimension.toPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.toPair

#check TopComb.MiddleDimension.pairEval_toPair
/-- info: 'TopComb.MiddleDimension.pairEval_toPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairEval_toPair

#check TopComb.MiddleDimension.pairEval_sub
/-- info: 'TopComb.MiddleDimension.pairEval_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairEval_sub

#check TopComb.MiddleDimension.exists_toPair_eq_sub
/-- info: 'TopComb.MiddleDimension.exists_toPair_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_toPair_eq_sub

#check TopComb.MiddleDimension.homMap_const
/-- info: 'TopComb.MiddleDimension.homMap_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_const

#check TopComb.MiddleDimension.homMap_id
/-- info: 'TopComb.MiddleDimension.homMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_id

#check TopComb.MiddleDimension.absIso
/-- info: 'TopComb.MiddleDimension.absIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absIso

#check TopComb.MiddleDimension.absIso_inv_naturality
/-- info: 'TopComb.MiddleDimension.absIso_inv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absIso_inv_naturality

#check TopComb.MiddleDimension.hur
/-- info: 'TopComb.MiddleDimension.hur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.hur

#check TopComb.MiddleDimension.homMap_hur
/-- info: 'TopComb.MiddleDimension.homMap_hur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_hur

#check TopComb.MiddleDimension.hur_transport
/-- info: 'TopComb.MiddleDimension.hur_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.hur_transport

#check TopComb.MiddleDimension.sphereGen
/-- info: 'TopComb.MiddleDimension.sphereGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.sphereGen

#check TopComb.MiddleDimension.exists_zsmul_sphereGen
/-- info: 'TopComb.MiddleDimension.exists_zsmul_sphereGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_zsmul_sphereGen

#check TopComb.MiddleDimension.homMap_toSphere_sphereGen
/-- info: 'TopComb.MiddleDimension.homMap_toSphere_sphereGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_toSphere_sphereGen

#check TopComb.MiddleDimension.exists_toSphere_eq
/-- info: 'TopComb.MiddleDimension.exists_toSphere_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_toSphere_eq

#check TopComb.MiddleDimension.subsingleton_homotopyGroup
/-- info: 'TopComb.MiddleDimension.subsingleton_homotopyGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_homotopyGroup

#check TopComb.MiddleDimension.bijective_hur
/-- info: 'TopComb.MiddleDimension.bijective_hur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.bijective_hur

#check TopComb.MiddleDimension.exists_homMap_sphereGen
/-- info: 'TopComb.MiddleDimension.exists_homMap_sphereGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_homMap_sphereGen

#check TopComb.MiddleDimension.homotopic_of_homMap_sphereGen
/-- info: 'TopComb.MiddleDimension.homotopic_of_homMap_sphereGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homotopic_of_homMap_sphereGen

#check TopComb.MiddleDimension.homotopyGroup_prod_ext
/-- info: 'TopComb.MiddleDimension.homotopyGroup_prod_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homotopyGroup_prod_ext

#check TopComb.MiddleDimension.map_const_eq_one
/-- info: 'TopComb.MiddleDimension.map_const_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.map_const_eq_one

#check TopComb.MiddleDimension.map_id_eq
/-- info: 'TopComb.MiddleDimension.map_id_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.map_id_eq

#check TopComb.MiddleDimension.isNConnected_prod
/-- info: 'TopComb.MiddleDimension.isNConnected_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isNConnected_prod

#check TopComb.MiddleDimension.homMap_prod
/-- info: 'TopComb.MiddleDimension.homMap_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_prod

#check TopComb.MiddleDimension.IsReduction
/-- info: 'TopComb.MiddleDimension.IsReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsReduction

#check TopComb.MiddleDimension.exists_isReduction
/-- info: 'TopComb.MiddleDimension.exists_isReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isReduction

#check TopComb.MiddleDimension.IsReduction.absEval_eq_cast
/-- info: 'TopComb.MiddleDimension.IsReduction.absEval_eq_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsReduction.absEval_eq_cast

#check TopComb.MiddleDimension.IsReduction.absPull
/-- info: 'TopComb.MiddleDimension.IsReduction.absPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsReduction.absPull

#check TopComb.MiddleDimension.IsReduction.cup
/-- info: 'TopComb.MiddleDimension.IsReduction.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsReduction.cup

#check TopComb.MiddleDimension.isNConnected_unitSphere
/-- info: 'TopComb.MiddleDimension.isNConnected_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isNConnected_unitSphere

#check TopComb.MiddleDimension.subsingleton_homology_unitSphere
/-- info: 'TopComb.MiddleDimension.subsingleton_homology_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_homology_unitSphere

#check TopComb.MiddleDimension.exists_generator_value
/-- info: 'TopComb.MiddleDimension.exists_generator_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_generator_value

#check TopComb.MiddleDimension.zsmul_sphereGen_eq_zero
/-- info: 'TopComb.MiddleDimension.zsmul_sphereGen_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.zsmul_sphereGen_eq_zero

#check TopComb.MiddleDimension.pole
/-- info: 'TopComb.MiddleDimension.pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pole

#check TopComb.MiddleDimension.firstSphere
/-- info: 'TopComb.MiddleDimension.firstSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.firstSphere

#check TopComb.MiddleDimension.secondSphere
/-- info: 'TopComb.MiddleDimension.secondSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.secondSphere

#check TopComb.MiddleDimension.homMap_fst_firstSphere
/-- info: 'TopComb.MiddleDimension.homMap_fst_firstSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_fst_firstSphere

#check TopComb.MiddleDimension.homMap_snd_secondSphere
/-- info: 'TopComb.MiddleDimension.homMap_snd_secondSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_snd_secondSphere

#check TopComb.MiddleDimension.homMap_snd_firstSphere
/-- info: 'TopComb.MiddleDimension.homMap_snd_firstSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_snd_firstSphere

#check TopComb.MiddleDimension.homMap_fst_secondSphere
/-- info: 'TopComb.MiddleDimension.homMap_fst_secondSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_fst_secondSphere

#check TopComb.MiddleDimension.exists_eq_add
/-- info: 'TopComb.MiddleDimension.exists_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_eq_add

#check TopComb.MiddleDimension.absEval_homMap
/-- info: 'TopComb.MiddleDimension.absEval_homMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_homMap

#check TopComb.MiddleDimension.subsingleton_homology_prod
/-- info: 'TopComb.MiddleDimension.subsingleton_homology_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_homology_prod

#check TopComb.MiddleDimension.eq_smul_add_smul
/-- info: 'TopComb.MiddleDimension.eq_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_smul_add_smul

#check TopComb.MiddleDimension.absEval_cup_eq
/-- info: 'TopComb.MiddleDimension.absEval_cup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_cup_eq

#check TopComb.MiddleDimension.exists_cup_eq
/-- info: 'TopComb.MiddleDimension.exists_cup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_cup_eq

#check TopComb.MiddleDimension.two_mul_add_two
/-- info: 'TopComb.MiddleDimension.two_mul_add_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.two_mul_add_two

#check TopComb.MiddleDimension.exists_sphere_prod_form
/-- info: 'TopComb.MiddleDimension.exists_sphere_prod_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_sphere_prod_form

#check TopComb.MiddleDimension.biprod_apply_eq_zero
/-- info: 'TopComb.MiddleDimension.biprod_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.biprod_apply_eq_zero

#check TopComb.MiddleDimension.eq_zero_of_cover
/-- info: 'TopComb.MiddleDimension.eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_zero_of_cover

#check TopComb.MiddleDimension.link
/-- info: 'TopComb.MiddleDimension.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.link

#check TopComb.MiddleDimension.compl_union_range
/-- info: 'TopComb.MiddleDimension.compl_union_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.compl_union_range

#check TopComb.MiddleDimension.tubeCoord
/-- info: 'TopComb.MiddleDimension.tubeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.tubeCoord

#check TopComb.MiddleDimension.continuous_tubeCoord
/-- info: 'TopComb.MiddleDimension.continuous_tubeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.continuous_tubeCoord

#check TopComb.MiddleDimension.apply_tubeCoord
/-- info: 'TopComb.MiddleDimension.apply_tubeCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.apply_tubeCoord

#check TopComb.MiddleDimension.tubeCoord_snd_ne
/-- info: 'TopComb.MiddleDimension.tubeCoord_snd_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.tubeCoord_snd_ne

#check TopComb.MiddleDimension.tubeRetraction
/-- info: 'TopComb.MiddleDimension.tubeRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.tubeRetraction

#check TopComb.MiddleDimension.homotopic_link_tubeRetraction
/-- info: 'TopComb.MiddleDimension.homotopic_link_tubeRetraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homotopic_link_tubeRetraction

#check TopComb.MiddleDimension.exists_homMap_link
/-- info: 'TopComb.MiddleDimension.exists_homMap_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_homMap_link

#check TopComb.MiddleDimension.eq_zero_of_homMap_link
/-- info: 'TopComb.MiddleDimension.eq_zero_of_homMap_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_zero_of_homMap_link

#check TopComb.MiddleDimension.absEval_leftCup
/-- info: 'TopComb.MiddleDimension.absEval_leftCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.absEval_leftCup

#check TopComb.MiddleDimension.pairPull_leftCup
/-- info: 'TopComb.MiddleDimension.pairPull_leftCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairPull_leftCup

#check TopComb.MiddleDimension.cupEval
/-- info: 'TopComb.MiddleDimension.cupEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cupEval

#check TopComb.MiddleDimension.slice
/-- info: 'TopComb.MiddleDimension.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.slice

#check TopComb.MiddleDimension.proj
/-- info: 'TopComb.MiddleDimension.proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.proj

#check TopComb.MiddleDimension.over
/-- info: 'TopComb.MiddleDimension.over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.over

#check TopComb.MiddleDimension.proj_slice
/-- info: 'TopComb.MiddleDimension.proj_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.proj_slice

#check TopComb.MiddleDimension.mapsTo_slice
/-- info: 'TopComb.MiddleDimension.mapsTo_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mapsTo_slice

#check TopComb.MiddleDimension.mem_compl_of_fst
/-- info: 'TopComb.MiddleDimension.mem_compl_of_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mem_compl_of_fst

#check TopComb.MiddleDimension.sliceOver
/-- info: 'TopComb.MiddleDimension.sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.sliceOver

#check TopComb.MiddleDimension.homotopic_sliceOver
/-- info: 'TopComb.MiddleDimension.homotopic_sliceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homotopic_sliceOver

#check TopComb.MiddleDimension.subsingleton_over
/-- info: 'TopComb.MiddleDimension.subsingleton_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_over

#check TopComb.MiddleDimension.parallelClass
/-- info: 'TopComb.MiddleDimension.parallelClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.parallelClass

#check TopComb.MiddleDimension.linkClass
/-- info: 'TopComb.MiddleDimension.linkClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.linkClass

#check TopComb.MiddleDimension.homMap_proj_linkClass
/-- info: 'TopComb.MiddleDimension.homMap_proj_linkClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_proj_linkClass

#check TopComb.MiddleDimension.subsingleton_homology_prod_real
/-- info: 'TopComb.MiddleDimension.subsingleton_homology_prod_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_homology_prod_real

#check TopComb.MiddleDimension.exists_slice_sub
/-- info: 'TopComb.MiddleDimension.exists_slice_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_slice_sub

#check TopComb.MiddleDimension.surjective_pairKronecker
/-- info: 'TopComb.MiddleDimension.surjective_pairKronecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.surjective_pairKronecker

#check TopComb.MiddleDimension.exists_pairEval_eq
/-- info: 'TopComb.MiddleDimension.exists_pairEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_pairEval_eq

#check TopComb.MiddleDimension.exists_pairEval_ne_zero
/-- info: 'TopComb.MiddleDimension.exists_pairEval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_pairEval_ne_zero

#check TopComb.MiddleDimension.pairH_univ_eq_zero
/-- info: 'TopComb.MiddleDimension.pairH_univ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairH_univ_eq_zero

#check TopComb.MiddleDimension.exists_pairEval_slice_ne
/-- info: 'TopComb.MiddleDimension.exists_pairEval_slice_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_pairEval_slice_ne

#check TopComb.MiddleDimension.sphereClass
/-- info: 'TopComb.MiddleDimension.sphereClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.sphereClass

#check TopComb.MiddleDimension.eq_zero_of_zsmul_linkClass
/-- info: 'TopComb.MiddleDimension.eq_zero_of_zsmul_linkClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_zero_of_zsmul_linkClass

#check TopComb.MiddleDimension.exists_sub_slice_eq
/-- info: 'TopComb.MiddleDimension.exists_sub_slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_sub_slice_eq

#check TopComb.MiddleDimension.exists_linkCoefficient
/-- info: 'TopComb.MiddleDimension.exists_linkCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_linkCoefficient

#check TopComb.MiddleDimension.even_form_and_parallelClass_eq
/-- info: 'TopComb.MiddleDimension.even_form_and_parallelClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.even_form_and_parallelClass_eq

#check TopComb.OpenCollar.homotopyEquivCollarSet
/-- info: 'TopComb.OpenCollar.homotopyEquivCollarSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCollar.homotopyEquivCollarSet

#check TopComb.MiddleDimension.bijective_homMap
/-- info: 'TopComb.MiddleDimension.bijective_homMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.bijective_homMap

#check TopComb.MiddleDimension.exists_finiteCWType_retract
/-- info: 'TopComb.MiddleDimension.exists_finiteCWType_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_finiteCWType_retract

#check TopComb.MiddleDimension.finite_absHomology
/-- info: 'TopComb.MiddleDimension.finite_absHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.finite_absHomology

#check TopComb.MiddleDimension.IsHomologySphere
/-- info: 'TopComb.MiddleDimension.IsHomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHomologySphere

#check TopComb.FramedManifolds.HasBoundaryValue.smul
/-- info: 'TopComb.FramedManifolds.HasBoundaryValue.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FramedManifolds.HasBoundaryValue.smul

#check TopComb.MiddleDimension.pairIndex_smul_eq_zero
/-- info: 'TopComb.MiddleDimension.pairIndex_smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairIndex_smul_eq_zero

#check TopComb.MiddleDimension.cycleValue_zsmul
/-- info: 'TopComb.MiddleDimension.cycleValue_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.cycleValue_zsmul

#check TopComb.MiddleDimension.mid_add
/-- info: 'TopComb.MiddleDimension.mid_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.mid_add

#check TopComb.MiddleDimension.exists_isMiddlePair
/-- info: 'TopComb.MiddleDimension.exists_isMiddlePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isMiddlePair

#check TopComb.MiddleDimension.exists_sq_sub_of_zero
/-- info: 'TopComb.MiddleDimension.exists_sq_sub_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_sq_sub_of_zero

#check TopComb.MiddleDimension.exists_zero_of_not_anisotropic_baseChange
/-- info: 'TopComb.MiddleDimension.exists_zero_of_not_anisotropic_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_zero_of_not_anisotropic_baseChange

#check TopComb.MiddleDimension.exists_sq_sub_of_ternary_zero
/-- info: 'TopComb.MiddleDimension.exists_sq_sub_of_ternary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_sq_sub_of_ternary_zero

#check TopComb.MiddleDimension.not_anisotropic_ternary
/-- info: 'TopComb.MiddleDimension.not_anisotropic_ternary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_anisotropic_ternary

#check TopComb.MiddleDimension.not_anisotropic_presentedForm
/-- info: 'TopComb.MiddleDimension.not_anisotropic_presentedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_anisotropic_presentedForm

#check TopComb.MiddleDimension.not_anisotropic_of_isLocallyIsotropic
/-- info: 'TopComb.MiddleDimension.not_anisotropic_of_isLocallyIsotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_anisotropic_of_isLocallyIsotropic

#check TopComb.MiddleDimension.not_anisotropic_baseChange_real
/-- info: 'TopComb.MiddleDimension.not_anisotropic_baseChange_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_anisotropic_baseChange_real

#check TopComb.MiddleDimension.not_anisotropic_of_indefinite
/-- info: 'TopComb.MiddleDimension.not_anisotropic_of_indefinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_anisotropic_of_indefinite

#check TopComb.MiddleDimension.matrixForm
/-- info: 'TopComb.MiddleDimension.matrixForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.matrixForm

#check TopComb.MiddleDimension.matrixForm_apply
/-- info: 'TopComb.MiddleDimension.matrixForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.matrixForm_apply

#check TopComb.MiddleDimension.matrixForm_map
/-- info: 'TopComb.MiddleDimension.matrixForm_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.matrixForm_map

#check TopComb.MiddleDimension.matrixForm_intCast
/-- info: 'TopComb.MiddleDimension.matrixForm_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.matrixForm_intCast

#check TopComb.MiddleDimension.associated_toQuadraticForm'
/-- info: 'TopComb.MiddleDimension.associated_toQuadraticForm'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.associated_toQuadraticForm'

#check TopComb.MiddleDimension.discr'_toQuadraticForm'
/-- info: 'TopComb.MiddleDimension.discr'_toQuadraticForm'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.discr'_toQuadraticForm'

#check TopComb.MiddleDimension.discr'_weightedSumSquares
/-- info: 'TopComb.MiddleDimension.discr'_weightedSumSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.discr'_weightedSumSquares

#check TopComb.MiddleDimension.discr'_matrixForm
/-- info: 'TopComb.MiddleDimension.discr'_matrixForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.discr'_matrixForm

#check TopComb.MiddleDimension.nondegenerate_matrixForm
/-- info: 'TopComb.MiddleDimension.nondegenerate_matrixForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.nondegenerate_matrixForm

#check TopComb.MiddleDimension.exists_abs_lt_two
/-- info: 'TopComb.MiddleDimension.exists_abs_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_abs_lt_two

#check TopComb.MiddleDimension.exists_isotropic_matrix
/-- info: 'TopComb.MiddleDimension.exists_isotropic_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isotropic_matrix

#check TopComb.MiddleDimension.exists_primitive_isotropic
/-- info: 'TopComb.MiddleDimension.exists_primitive_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_primitive_isotropic

#check TopComb.MiddleDimension.sphereClass_eq
/-- info: 'TopComb.MiddleDimension.sphereClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.sphereClass_eq

#check TopComb.MiddleDimension.exists_tube_of_class
/-- info: 'TopComb.MiddleDimension.exists_tube_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_tube_of_class

#check TopComb.MiddleDimension.subsingleton_absHomology_iff
/-- info: 'TopComb.MiddleDimension.subsingleton_absHomology_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_absHomology_iff

#check TopComb.MiddleDimension.isNConnected_iff_subsingleton
/-- info: 'TopComb.MiddleDimension.isNConnected_iff_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isNConnected_iff_subsingleton

#check TopComb.MiddleDimension.exists_primitive_isotropic_module
/-- info: 'TopComb.MiddleDimension.exists_primitive_isotropic_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_primitive_isotropic_module

#check TopComb.MiddleDimension.IsMiddlePair.exists_primitive
/-- info: 'TopComb.MiddleDimension.IsMiddlePair.exists_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsMiddlePair.exists_primitive

#check TopComb.MiddleDimension.noncompactSpace_of_collar
/-- info: 'TopComb.MiddleDimension.noncompactSpace_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.noncompactSpace_of_collar

#check TopComb.MiddleDimension.subsingleton_top
/-- info: 'TopComb.MiddleDimension.subsingleton_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_top

#check TopComb.MiddleDimension.exists_isotropic_tube
/-- info: 'TopComb.MiddleDimension.exists_isotropic_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_isotropic_tube

#check TopComb.MiddleDimension.exists_eq_zsmul_of_primitive
/-- info: 'TopComb.MiddleDimension.exists_eq_zsmul_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_eq_zsmul_of_primitive

#check TopComb.MiddleDimension.isTorsionFree_and_finrank_lt
/-- info: 'TopComb.MiddleDimension.isTorsionFree_and_finrank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isTorsionFree_and_finrank_lt

#check TopComb.MiddleDimension.eq_zero_of_boundary
/-- info: 'TopComb.MiddleDimension.eq_zero_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.eq_zero_of_boundary

#check TopComb.MiddleDimension.incl
/-- info: 'TopComb.MiddleDimension.incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.incl

#check TopComb.MiddleDimension.pairBoundary
/-- info: 'TopComb.MiddleDimension.pairBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.pairBoundary

#check TopComb.MiddleDimension.homMap_pairBoundary
/-- info: 'TopComb.MiddleDimension.homMap_pairBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_pairBoundary

#check TopComb.MiddleDimension.exists_pairBoundary_eq
/-- info: 'TopComb.MiddleDimension.exists_pairBoundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_pairBoundary_eq

#check TopComb.MiddleDimension.exists_homMap_incl_eq
/-- info: 'TopComb.MiddleDimension.exists_homMap_incl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_homMap_incl_eq

#check TopComb.MiddleDimension.exists_toPair_eq
/-- info: 'TopComb.MiddleDimension.exists_toPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_toPair_eq

#check TopComb.MiddleDimension.homMap_incl_eq_zero
/-- info: 'TopComb.MiddleDimension.homMap_incl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_incl_eq_zero

#check TopComb.MiddleDimension.subsingleton_of_pair
/-- info: 'TopComb.MiddleDimension.subsingleton_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_of_pair

#check TopComb.MiddleDimension.insideHomeo
/-- info: 'TopComb.MiddleDimension.insideHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.insideHomeo

#check TopComb.MiddleDimension.homMap_inclusion
/-- info: 'TopComb.MiddleDimension.homMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homMap_inclusion

#check TopComb.MiddleDimension.bijective_homMap_homeo
/-- info: 'TopComb.MiddleDimension.bijective_homMap_homeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.bijective_homMap_homeo

#check TopComb.MiddleDimension.injective_homMap_inclusion
/-- info: 'TopComb.MiddleDimension.injective_homMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.injective_homMap_inclusion

#check TopComb.MiddleDimension.surjective_homMap_inclusion
/-- info: 'TopComb.MiddleDimension.surjective_homMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.surjective_homMap_inclusion

#check TopComb.MiddleDimension.subsingleton_of_kernel
/-- info: 'TopComb.MiddleDimension.subsingleton_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_of_kernel

#check TopComb.MiddleDimension.level_subset
/-- info: 'TopComb.MiddleDimension.level_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.level_subset

#check TopComb.MiddleDimension.level_subset'
/-- info: 'TopComb.MiddleDimension.level_subset'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.level_subset'

#check TopComb.MiddleDimension.injective_level
/-- info: 'TopComb.MiddleDimension.injective_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.injective_level

#check TopComb.MiddleDimension.subsingleton_level
/-- info: 'TopComb.MiddleDimension.subsingleton_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_level

#check TopComb.MiddleDimension.ne_zero_of_primitive
/-- info: 'TopComb.MiddleDimension.ne_zero_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.ne_zero_of_primitive

#check TopComb.MiddleDimension.subsingleton_level_succ
/-- info: 'TopComb.MiddleDimension.subsingleton_level_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_level_succ

#check TopComb.MiddleDimension.isTorsionFree_level
/-- info: 'TopComb.MiddleDimension.isTorsionFree_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isTorsionFree_level

#check TopComb.MiddleDimension.isZero_pairHomology
/-- info: 'TopComb.MiddleDimension.isZero_pairHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isZero_pairHomology

#check TopComb.MiddleDimension.isNConnected_line
/-- info: 'TopComb.MiddleDimension.isNConnected_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isNConnected_line

#check TopComb.MiddleDimension.one_le_abs_neg_one
/-- info: 'TopComb.MiddleDimension.one_le_abs_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.one_le_abs_neg_one

#check TopComb.MiddleDimension.lowerHomeo
/-- info: 'TopComb.MiddleDimension.lowerHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.lowerHomeo

#check TopComb.MiddleDimension.IsHeight.exists_level
/-- info: 'TopComb.MiddleDimension.IsHeight.exists_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.IsHeight.exists_level

#check TopComb.MiddleDimension.sigmaCompactSpace_carrier
/-- info: 'TopComb.MiddleDimension.sigmaCompactSpace_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.sigmaCompactSpace_carrier

#check TopComb.MiddleDimension.finite_filling
/-- info: 'TopComb.MiddleDimension.finite_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.finite_filling

#check TopComb.MiddleDimension.projective_filling
/-- info: 'TopComb.MiddleDimension.projective_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.projective_filling

#check TopComb.MiddleDimension.subsingleton_below_middle
/-- info: 'TopComb.MiddleDimension.subsingleton_below_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_below_middle

#check TopComb.MiddleDimension.homologyEquiv
/-- info: 'TopComb.MiddleDimension.homologyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.homologyEquiv

#check TopComb.MiddleDimension.isTorsionFree_of_equiv
/-- info: 'TopComb.MiddleDimension.isTorsionFree_of_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isTorsionFree_of_equiv

#check TopComb.MiddleDimension.exists_filling_lower_rank
/-- info: 'TopComb.MiddleDimension.exists_filling_lower_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_filling_lower_rank

#check TopComb.MiddleDimension.subsingleton_absH_of_pathConnected
/-- info: 'TopComb.MiddleDimension.subsingleton_absH_of_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_absH_of_pathConnected

#check TopComb.MiddleDimension.surjective_absPull_zero
/-- info: 'TopComb.MiddleDimension.surjective_absPull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.surjective_absPull_zero

#check TopComb.MiddleDimension.subsingleton_pairH
/-- info: 'TopComb.MiddleDimension.subsingleton_pairH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_pairH

#check TopComb.MiddleDimension.subsingleton_of_duality
/-- info: 'TopComb.MiddleDimension.subsingleton_of_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.subsingleton_of_duality

#check TopComb.MiddleDimension.contractibleSpace_filling
/-- info: 'TopComb.MiddleDimension.contractibleSpace_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contractibleSpace_filling

#check TopComb.MiddleDimension.exists_contractible_filling
/-- info: 'TopComb.MiddleDimension.exists_contractible_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_contractible_filling

#check TopComb.MiddleDimension.not_isCriticalPointAt_of_curve
/-- info: 'TopComb.MiddleDimension.not_isCriticalPointAt_of_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.not_isCriticalPointAt_of_curve

#check TopComb.MiddleDimension.exists_diffeomorph_of_strip
/-- info: 'TopComb.MiddleDimension.exists_diffeomorph_of_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_diffeomorph_of_strip

#check TopComb.MiddleDimension.contractibleSpace_le_dist
/-- info: 'TopComb.MiddleDimension.contractibleSpace_le_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.contractibleSpace_le_dist

#check TopComb.MiddleDimension.collarLevelHomeomorph
/-- info: 'TopComb.MiddleDimension.collarLevelHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.collarLevelHomeomorph

#check TopComb.MiddleDimension.nonempty_diffeomorph_sphere_of_contractible
/-- info: 'TopComb.MiddleDimension.nonempty_diffeomorph_sphere_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.nonempty_diffeomorph_sphere_of_contractible

#check TopComb.MiddleDimension.isHomologySphere_of_homotopyEquiv
/-- info: 'TopComb.MiddleDimension.isHomologySphere_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.isHomologySphere_of_homotopyEquiv

#check TopComb.MiddleDimension.simplyConnectedSpace_of_homotopyEquiv
/-- info: 'TopComb.MiddleDimension.simplyConnectedSpace_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.simplyConnectedSpace_of_homotopyEquiv

#check TopComb.MiddleDimension.exists_contractible_filling_of_homotopyEquiv
/-- info: 'TopComb.MiddleDimension.exists_contractible_filling_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.exists_contractible_filling_of_homotopyEquiv

#check TopComb.MiddleDimension.nonempty_diffeomorph_sphere
/-- info: 'TopComb.MiddleDimension.nonempty_diffeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MiddleDimension.nonempty_diffeomorph_sphere
