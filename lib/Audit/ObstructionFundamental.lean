module

import TopComb.GCW.FundamentalDegree
import TopComb.GCW.FundamentalSigned

/-! Axiom audit for the fundamental class formulas and degree criterion in tom Dieck II.3. -/

#check @TopComb.Fundamental.Z
/--
info: 'TopComb.Fundamental.Z' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.Z

#check @TopComb.Fundamental.kronecker_δ
/--
info: 'TopComb.Fundamental.kronecker_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.kronecker_δ

#check @TopComb.Fundamental.pair_δ
/--
info: 'TopComb.Fundamental.pair_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.pair_δ

#check @TopComb.Fundamental.triple_δ
/--
info: 'TopComb.Fundamental.triple_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.triple_δ

#check @TopComb.Fundamental.evaluation
/--
info: 'TopComb.Fundamental.evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.evaluation

#check @TopComb.Fundamental.evaluation_apply
/--
info: 'TopComb.Fundamental.evaluation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.evaluation_apply

#check @TopComb.Fundamental.onSkeleton
/--
info: 'TopComb.Fundamental.onSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton

#check @TopComb.Fundamental.onSkeleton_sub
/--
info: 'TopComb.Fundamental.onSkeleton_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_sub

#check @TopComb.Fundamental.extend_cycles
/--
info: 'TopComb.Fundamental.extend_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.extend_cycles

#check @TopComb.Fundamental.onSkeleton_boundary
/--
info: 'TopComb.Fundamental.onSkeleton_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_boundary

#check @TopComb.Fundamental.boundary_of_onSkeleton_zero
/--
info: 'TopComb.Fundamental.boundary_of_onSkeleton_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.boundary_of_onSkeleton_zero

#check @TopComb.RelGCWComplex.forgetCochain
/--
info: 'TopComb.RelGCWComplex.forgetCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain

#check @TopComb.RelGCWComplex.forgetCochain_sub
/--
info: 'TopComb.RelGCWComplex.forgetCochain_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain_sub

#check @TopComb.RelGCWComplex.forgetCochain_injective
/--
info: 'TopComb.RelGCWComplex.forgetCochain_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain_injective

#check @TopComb.RelGCWComplex.forgetCochain_surjective
/--
info: 'TopComb.RelGCWComplex.forgetCochain_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain_surjective

#check @TopComb.RelGCWComplex.forgetCochain_d
/--
info: 'TopComb.RelGCWComplex.forgetCochain_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.forgetCochain_d

#check @TopComb.RelGCWComplex.singularOfCycle
/--
info: 'TopComb.RelGCWComplex.singularOfCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularOfCycle

#check @TopComb.RelGCWComplex.singularOfCycle_eq_of_same_class
/--
info: 'TopComb.RelGCWComplex.singularOfCycle_eq_of_same_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularOfCycle_eq_of_same_class

#check @TopComb.RelGCWComplex.cellularComparison
/--
info: 'TopComb.RelGCWComplex.cellularComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularComparison

#check @TopComb.RelGCWComplex.cellularComparison_apply
/--
info: 'TopComb.RelGCWComplex.cellularComparison_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularComparison_apply

#check @TopComb.RelGCWComplex.cellularComparison_injective
/--
info: 'TopComb.RelGCWComplex.cellularComparison_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularComparison_injective

#check @TopComb.RelGCWComplex.cellularComparison_zero
/--
info: 'TopComb.RelGCWComplex.cellularComparison_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularComparison_zero

#check @TopComb.Fundamental.homology
/--
info: 'TopComb.Fundamental.homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.homology

#check @TopComb.Fundamental.classOf
/--
info: 'TopComb.Fundamental.classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.classOf

#check @TopComb.Fundamental.eval_classOf
/--
info: 'TopComb.Fundamental.eval_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.eval_classOf

#check @TopComb.Fundamental.pull
/--
info: 'TopComb.Fundamental.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.pull

#check @TopComb.Fundamental.eval_pull
/--
info: 'TopComb.Fundamental.eval_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.eval_pull

#check @TopComb.Fundamental.pull_comp
/--
info: 'TopComb.Fundamental.pull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.pull_comp

#check @TopComb.Fundamental.pull_eq_of_homotopy
/--
info: 'TopComb.Fundamental.pull_eq_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.pull_eq_of_homotopy

#check @TopComb.Fundamental.piModule
/--
info: 'TopComb.Fundamental.piModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.piModule

#check @TopComb.Fundamental.inverseHurewicz
/--
info: 'TopComb.Fundamental.inverseHurewicz' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.inverseHurewicz

#check @TopComb.Fundamental.fundamentalClass
/--
info: 'TopComb.Fundamental.fundamentalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.fundamentalClass

#check @TopComb.Fundamental.eval_fundamentalClass
/--
info: 'TopComb.Fundamental.eval_fundamentalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.eval_fundamentalClass

#check @TopComb.Fundamental.classOf_unique
/--
info: 'TopComb.Fundamental.classOf_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.classOf_unique

#check @TopComb.Fundamental.fundamentalClass_unique
/--
info: 'TopComb.Fundamental.fundamentalClass_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.fundamentalClass_unique

#check @TopComb.Fundamental.degreeIso
/--
info: 'TopComb.Fundamental.degreeIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.degreeIso

#check @TopComb.Fundamental.degree
/--
info: 'TopComb.Fundamental.degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.degree

#check @TopComb.Fundamental.onSkeleton_connecting
/--
info: 'TopComb.Fundamental.onSkeleton_connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_connecting

#check @TopComb.RelGCWComplex.baseTop
/--
info: 'TopComb.RelGCWComplex.baseTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.baseTop

#check @TopComb.RelGCWComplex.baseTop_restriction
/--
info: 'TopComb.RelGCWComplex.baseTop_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.baseTop_restriction

#check @TopComb.RelGCWComplex.obstructionClass_comparison
/--
info: 'TopComb.RelGCWComplex.obstructionClass_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_comparison

#check @TopComb.RelGCWComplex.primaryObstruction_fundamental
/--
info: 'TopComb.RelGCWComplex.primaryObstruction_fundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction_fundamental

#check @TopComb.Fundamental.relativePull
/--
info: 'TopComb.Fundamental.relativePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.relativePull

#check @TopComb.Fundamental.eval_relativePull
/--
info: 'TopComb.Fundamental.eval_relativePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.eval_relativePull

#check @TopComb.Fundamental.difference_cochains
/--
info: 'TopComb.Fundamental.difference_cochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.difference_cochains

#check @TopComb.Fundamental.π_relativePull
/--
info: 'TopComb.Fundamental.π_relativePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.π_relativePull

#check @TopComb.Fundamental.onSkeleton_difference
/--
info: 'TopComb.Fundamental.onSkeleton_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_difference

#check @TopComb.RelGCWComplex.absoluteComparison
/--
info: 'TopComb.RelGCWComplex.absoluteComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteComparison

#check @TopComb.RelGCWComplex.absoluteComparison_zero
/--
info: 'TopComb.RelGCWComplex.absoluteComparison_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteComparison_zero

#check @TopComb.RelGCWComplex.absoluteComparison_injective
/--
info: 'TopComb.RelGCWComplex.absoluteComparison_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteComparison_injective

#check @TopComb.RelGCWComplex.SkeletonGMap.difference_pull
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.difference_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.difference_pull

#check @TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_pull
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_pull

#check @TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_fundamental
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_fundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaExtended_fundamental

#check @TopComb.RelGCWComplex.homotopic_iff_eq_pull
/--
info: 'TopComb.RelGCWComplex.homotopic_iff_eq_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.homotopic_iff_eq_pull

#check @TopComb.Fundamental.continuousSMul_unit
/--
info: 'TopComb.Fundamental.continuousSMul_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.continuousSMul_unit

#check @TopComb.Fundamental.trivialComplex
/--
info: 'TopComb.Fundamental.trivialComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.trivialComplex

#check @TopComb.Fundamental.restrictMap
/--
info: 'TopComb.Fundamental.restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.restrictMap

#check @TopComb.Fundamental.restrictMap_extendable
/--
info: 'TopComb.Fundamental.restrictMap_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.restrictMap_extendable

#check @TopComb.Fundamental.homotopic_iff_pull
/--
info: 'TopComb.Fundamental.homotopic_iff_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.homotopic_iff_pull

#check @TopComb.Fundamental.homotopic_iff_fundamental
/--
info: 'TopComb.Fundamental.homotopic_iff_fundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.homotopic_iff_fundamental

#check @TopComb.Fundamental.homotopic_iff_degree
/--
info: 'TopComb.Fundamental.homotopic_iff_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.homotopic_iff_degree

#check @TopComb.RelGCWComplex.isEmpty_cell_relSkeletonLT
/--
info: 'TopComb.RelGCWComplex.isEmpty_cell_relSkeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isEmpty_cell_relSkeletonLT

#check @TopComb.RelGCWComplex.isZero_above_skeleton
/--
info: 'TopComb.RelGCWComplex.isZero_above_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_above_skeleton

#check @TopComb.RelGCWComplex.singularRestriction_injective
/--
info: 'TopComb.RelGCWComplex.singularRestriction_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularRestriction_injective

#check @TopComb.Fundamental.wholeTriple
/--
info: 'TopComb.Fundamental.wholeTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.wholeTriple

#check @TopComb.Fundamental.innerToTotal_whole
/--
info: 'TopComb.Fundamental.innerToTotal_whole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.innerToTotal_whole

#check @TopComb.Fundamental.includeTriple
/--
info: 'TopComb.Fundamental.includeTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.includeTriple

#check @TopComb.Fundamental.includeTriple_inner
/--
info: 'TopComb.Fundamental.includeTriple_inner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.includeTriple_inner

#check @TopComb.Fundamental.eval_whole_boundary
/--
info: 'TopComb.Fundamental.eval_whole_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.eval_whole_boundary

#check @TopComb.RelGCWComplex.isZero_homology_above_skeleton
/--
info: 'TopComb.RelGCWComplex.isZero_homology_above_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isZero_homology_above_skeleton

#check @TopComb.RelGCWComplex.epi_includeTriple
/--
info: 'TopComb.RelGCWComplex.epi_includeTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.epi_includeTriple

#check @TopComb.RelGCWComplex.exists_on_whole
/--
info: 'TopComb.RelGCWComplex.exists_on_whole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_on_whole

#check @TopComb.RelGCWComplex.exists_comparison
/--
info: 'TopComb.RelGCWComplex.exists_comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_comparison

#check @TopComb.RelGCWComplex.singularComparison
/--
info: 'TopComb.RelGCWComplex.singularComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison

#check @TopComb.RelGCWComplex.singularComparison_restrict
/--
info: 'TopComb.RelGCWComplex.singularComparison_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison_restrict

#check @TopComb.RelGCWComplex.singularComparison_injective
/--
info: 'TopComb.RelGCWComplex.singularComparison_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison_injective

#check @TopComb.RelGCWComplex.singularComparison_zero
/--
info: 'TopComb.RelGCWComplex.singularComparison_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison_zero

#check @TopComb.RelGCWComplex.primaryObstruction_eq_δ
/--
info: 'TopComb.RelGCWComplex.primaryObstruction_eq_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.primaryObstruction_eq_δ

#check @TopComb.Fundamental.onSkeleton_surjective
/--
info: 'TopComb.Fundamental.onSkeleton_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.onSkeleton_surjective

#check @TopComb.Fundamental.closed_of_extends
/--
info: 'TopComb.Fundamental.closed_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Fundamental.closed_of_extends

#check @TopComb.RelGCWComplex.singularComparison_bijective
/--
info: 'TopComb.RelGCWComplex.singularComparison_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison_bijective

#check @TopComb.RelGCWComplex.absoluteRestriction_injective
/--
info: 'TopComb.RelGCWComplex.absoluteRestriction_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.absoluteRestriction_injective

#check @TopComb.RelGCWComplex.wholeRestriction
/--
info: 'TopComb.RelGCWComplex.wholeRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.wholeRestriction

#check @TopComb.RelGCWComplex.wholeRestriction_extendable
/--
info: 'TopComb.RelGCWComplex.wholeRestriction_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.wholeRestriction_extendable

#check @TopComb.RelGCWComplex.comparison_restrict_absolute
/--
info: 'TopComb.RelGCWComplex.comparison_restrict_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.comparison_restrict_absolute

#check @TopComb.RelGCWComplex.gammaWhole_fundamental
/--
info: 'TopComb.RelGCWComplex.gammaWhole_fundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.gammaWhole_fundamental

#check @TopComb.RelGCWComplex.extension_iff_δ_eq_zero
/--
info: 'TopComb.RelGCWComplex.extension_iff_δ_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.extension_iff_δ_eq_zero

#check @TopComb.RelGCWComplex.singularComparison_sub
/--
info: 'TopComb.RelGCWComplex.singularComparison_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.singularComparison_sub

#check @TopComb.RelGCWComplex.comparisonHom
/--
info: 'TopComb.RelGCWComplex.comparisonHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.comparisonHom

#check @TopComb.RelGCWComplex.comparisonEquiv
/--
info: 'TopComb.RelGCWComplex.comparisonEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.comparisonEquiv

#check @TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned

#check @TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_signed
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_signed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.difference_signed

#check @TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned_cylinder
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned_cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.gammaSigned_cylinder

#check @TopComb.RelGCWComplex.gammaSigned_fundamental
/--
info: 'TopComb.RelGCWComplex.gammaSigned_fundamental' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.gammaSigned_fundamental
