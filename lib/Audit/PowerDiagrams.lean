module

import TopComb.PowerDiagrams.Overview

/-!
# Axiom audit: power diagrams and convex partitions with parts of equal measure

The statements of the main results on power diagrams with prescribed measures of the cells, on the
space of convex partitions with parts of equal measure, and on the convergence of convex bodies in
measure and in the Hausdorff distance, and a check that they depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
-/

#check TopComb.PowerDiagrams.powerCell_comp_equiv
/--
info: 'TopComb.PowerDiagrams.powerCell_comp_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.powerCell_comp_equiv

#check TopComb.PowerDiagrams.iUnion_powerCell
/--
info: 'TopComb.PowerDiagrams.iUnion_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.iUnion_powerCell

#check TopComb.PowerDiagrams.measure_powerCell_inter
/--
info: 'TopComb.PowerDiagrams.measure_powerCell_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.measure_powerCell_inter

#check TopComb.PowerDiagrams.disjoint_interior_powerCell
/--
info: 'TopComb.PowerDiagrams.disjoint_interior_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.disjoint_interior_powerCell

#check TopComb.PowerDiagrams.measure_frontier_powerCell
/--
info: 'TopComb.PowerDiagrams.measure_frontier_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.measure_frontier_powerCell

#check TopComb.PowerDiagrams.sum_measure_powerCell
/--
info: 'TopComb.PowerDiagrams.sum_measure_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.sum_measure_powerCell

#check TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell
/--
info: 'TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell

#check TopComb.PowerDiagrams.exists_measure_powerCell_eq
/--
info: 'TopComb.PowerDiagrams.exists_measure_powerCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.exists_measure_powerCell_eq

#check TopComb.PowerDiagrams.exists_measure_powerCell_eq_div
/--
info: 'TopComb.PowerDiagrams.exists_measure_powerCell_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.exists_measure_powerCell_eq_div

#check TopComb.PowerDiagrams.measure_symmDiff_powerCell_eq_zero
/--
info: 'TopComb.PowerDiagrams.measure_symmDiff_powerCell_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.measure_symmDiff_powerCell_eq_zero

#check TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_tendsto
/--
info: 'TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_tendsto

#check TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_etvDist
/--
info: 'TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_etvDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.tendsto_measure_symmDiff_powerCell_of_etvDist

#check TopComb.PowerDiagrams.tendsto_measure_symmDiff_inter_powerCell
/--
info: 'TopComb.PowerDiagrams.tendsto_measure_symmDiff_inter_powerCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.tendsto_measure_symmDiff_inter_powerCell

#check TopComb.PowerDiagrams.weight_sub_eq_weight_sub
/--
info: 'TopComb.PowerDiagrams.weight_sub_eq_weight_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.weight_sub_eq_weight_sub

#check TopComb.PowerDiagrams.tendsto_weight_sub
/--
info: 'TopComb.PowerDiagrams.tendsto_weight_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.tendsto_weight_sub

#check TopComb.PowerDiagrams.existsUnique_weights
/--
info: 'TopComb.PowerDiagrams.existsUnique_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.existsUnique_weights

#check TopComb.PowerDiagrams.exists_continuous_weights
/--
info: 'TopComb.PowerDiagrams.exists_continuous_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.exists_continuous_weights

#check TopComb.PowerDiagrams.exists_equivariant_weights
/--
info: 'TopComb.PowerDiagrams.exists_equivariant_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.exists_equivariant_weights

#check TopComb.PowerDiagrams.measure_powerCell_equalWeights
/--
info: 'TopComb.PowerDiagrams.measure_powerCell_equalWeights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.measure_powerCell_equalWeights

#check TopComb.PowerDiagrams.equalWeights_comp
/--
info: 'TopComb.PowerDiagrams.equalWeights_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PowerDiagrams.equalWeights_comp

#check TopComb.EqualMeasurePartition.dist_eq_zero_iff
/--
info: 'TopComb.EqualMeasurePartition.dist_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.dist_eq_zero_iff

#check TopComb.EqualMeasurePartition.dist_smul
/--
info: 'TopComb.EqualMeasurePartition.dist_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.dist_smul

#check TopComb.EqualMeasurePartition.tendsto_iff
/--
info: 'TopComb.EqualMeasurePartition.tendsto_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.tendsto_iff

#check TopComb.EqualMeasurePartition.ofSites_permuteSites
/--
info: 'TopComb.EqualMeasurePartition.ofSites_permuteSites' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.ofSites_permuteSites

#check TopComb.EqualMeasurePartition.continuous_ofSites
/--
info: 'TopComb.EqualMeasurePartition.continuous_ofSites' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.continuous_ofSites

#check TopComb.EqualMeasurePartition.barycenter_injective
/--
info: 'TopComb.EqualMeasurePartition.barycenter_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.barycenter_injective

#check TopComb.EqualMeasurePartition.toSites_smul
/--
info: 'TopComb.EqualMeasurePartition.toSites_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.toSites_smul

#check TopComb.EqualMeasurePartition.continuous_toSites
/--
info: 'TopComb.EqualMeasurePartition.continuous_toSites' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.continuous_toSites

#check TopComb.EqualMeasurePartition.exists_equivariant_iff
/--
info: 'TopComb.EqualMeasurePartition.exists_equivariant_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.exists_equivariant_iff

#check TopComb.EqualMeasurePartition.interior_interBody_nonempty
/--
info: 'TopComb.EqualMeasurePartition.interior_interBody_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.interior_interBody_nonempty

#check TopComb.EqualMeasurePartition.continuous_interBody
/--
info: 'TopComb.EqualMeasurePartition.continuous_interBody' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EqualMeasurePartition.continuous_interBody

#check TopComb.ConvexConvergence.tendsto_hausdorffDist
/--
info: 'TopComb.ConvexConvergence.tendsto_hausdorffDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.tendsto_hausdorffDist

#check TopComb.ConvexConvergence.tendsto_hausdorffDist_of_convex
/--
info: 'TopComb.ConvexConvergence.tendsto_hausdorffDist_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.tendsto_hausdorffDist_of_convex

#check TopComb.ConvexConvergence.tendsto_measure_symmDiff
/--
info: 'TopComb.ConvexConvergence.tendsto_measure_symmDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.tendsto_measure_symmDiff

#check TopComb.ConvexConvergence.tendsto_convexBody_iff
/--
info: 'TopComb.ConvexConvergence.tendsto_convexBody_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.tendsto_convexBody_iff

#check TopComb.ConvexConvergence.convexBody_eq_of_measure_symmDiff_eq_zero
/--
info: 'TopComb.ConvexConvergence.convexBody_eq_of_measure_symmDiff_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.convexBody_eq_of_measure_symmDiff_eq_zero

#check TopComb.ConvexConvergence.subset_support_of_absolutelyContinuous
/--
info: 'TopComb.ConvexConvergence.subset_support_of_absolutelyContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexConvergence.subset_support_of_absolutelyContinuous

#check TopComb.FullBody.measure_equalPart
/--
info: 'TopComb.FullBody.measure_equalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.measure_equalPart

#check TopComb.FullBody.iUnion_equalPart
/--
info: 'TopComb.FullBody.iUnion_equalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.iUnion_equalPart

#check TopComb.FullBody.disjoint_interior_equalPart
/--
info: 'TopComb.FullBody.disjoint_interior_equalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.disjoint_interior_equalPart

#check TopComb.FullBody.equalPart_permuteSites
/--
info: 'TopComb.FullBody.equalPart_permuteSites' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.equalPart_permuteSites

#check TopComb.FullBody.continuous_equalPart
/--
info: 'TopComb.FullBody.continuous_equalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.continuous_equalPart

#check TopComb.FullBody.eq_equalPart
/--
info: 'TopComb.FullBody.eq_equalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FullBody.eq_equalPart
