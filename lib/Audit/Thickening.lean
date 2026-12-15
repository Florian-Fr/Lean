module

import TopComb.MetricThickening.Positive
import TopComb.MetricThickening.Realization
import TopComb.MetricThickening.SphereCover
import TopComb.MetricThickening.Isometry
import TopComb.MetricThickening.SphereCircle

/-!
# Axiom audit of finite transport and metric thickenings

Checks the Wasserstein metric, continuity, equivariant realization comparison, and
positive-test and covering theorems used in Theorems 2–4 of arXiv:2106.14677, the antipodal
involution of the sphere thickenings, and Lemma 2.2 there.
-/

#check TopComb.FiniteProbability.wasserstein1_triangle
/-- info: 'TopComb.FiniteProbability.wasserstein1_triangle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.wasserstein1_triangle

#check TopComb.FiniteProbability.eq_of_wasserstein1_eq_zero
/-- info: 'TopComb.FiniteProbability.eq_of_wasserstein1_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.eq_of_wasserstein1_eq_zero

#check TopComb.FiniteProbability.wasserstein1_le_mul_sum_abs
/-- info: 'TopComb.FiniteProbability.wasserstein1_le_mul_sum_abs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.wasserstein1_le_mul_sum_abs

#check TopComb.FiniteProbability.continuous_linearExt
/-- info: 'TopComb.FiniteProbability.continuous_linearExt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.continuous_linearExt

#check TopComb.FiniteProbability.isometry_map
/-- info: 'TopComb.FiniteProbability.isometry_map'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteProbability.isometry_map

#check TopComb.MetricThickening.isEmpty_of_neg
/-- info: 'TopComb.MetricThickening.isEmpty_of_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.isEmpty_of_neg

#check TopComb.MetricThickening.isometry_dirac
/-- info: 'TopComb.MetricThickening.isometry_dirac'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.isometry_dirac

#check TopComb.MetricThickening.isometry_map
/-- info: 'TopComb.MetricThickening.isometry_map'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.isometry_map

#check TopComb.MetricThickening.map_ne_self
/-- info: 'TopComb.MetricThickening.map_ne_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.map_ne_self

#check TopComb.MetricThickening.linearExt_sub_le_dist
/-- info: 'TopComb.MetricThickening.linearExt_sub_le_dist'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.linearExt_sub_le_dist

#check TopComb.MetricThickening.dist_le_mul_sum_abs
/-- info: 'TopComb.MetricThickening.dist_le_mul_sum_abs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.dist_le_mul_sum_abs

#check TopComb.MetricThickening.continuous_linearExt
/-- info: 'TopComb.MetricThickening.continuous_linearExt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_linearExt

#check TopComb.MetricThickening.exists_mem_support_dist_lt
/-- info: 'TopComb.MetricThickening.exists_mem_support_dist_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.exists_mem_support_dist_lt

#check TopComb.MetricThickening.isClosed_support_avoid_ball
/-- info: 'TopComb.MetricThickening.isClosed_support_avoid_ball'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.isClosed_support_avoid_ball

#check TopComb.oddSphereMap_of_nonzero
/-- info: 'TopComb.oddSphereMap_of_nonzero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oddSphereMap_of_nonzero

#check TopComb.OddSphereMap.index_le
/-- info: 'TopComb.OddSphereMap.index_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddSphereMap.index_le

#check TopComb.MetricThickening.oddSphereMap_of_positive
/-- info: 'TopComb.MetricThickening.oddSphereMap_of_positive'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.oddSphereMap_of_positive

#check TopComb.MetricThickening.oddSphereMap_of_positiveSubmodule
/-- info: 'TopComb.MetricThickening.oddSphereMap_of_positiveSubmodule'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.oddSphereMap_of_positiveSubmodule

#check TopComb.MetricThickening.oddSphereMap_of_zero_notMem_convexHull
/-- info: 'TopComb.MetricThickening.oddSphereMap_of_zero_notMem_convexHull'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.oddSphereMap_of_zero_notMem_convexHull

#check TopComb.FlagComplex.toThickening_action
/-- info: 'TopComb.FlagComplex.toThickening_action'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagComplex.toThickening_action

#check TopComb.Rips.toThickening_bijective
/-- info: 'TopComb.Rips.toThickening_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.toThickening_bijective

#check TopComb.Rips.toThickening_action
/-- info: 'TopComb.Rips.toThickening_action'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.toThickening_action

#check TopComb.Rips.coindexGE_thickening
/-- info: 'TopComb.Rips.coindexGE_thickening'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.coindexGE_thickening

#check TopComb.Rips.indexLE_of_thickening
/-- info: 'TopComb.Rips.indexLE_of_thickening'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.indexLE_of_thickening

#check TopComb.Rips.thickening_oddSphereMap_of_cover
/-- info: 'TopComb.Rips.thickening_oddSphereMap_of_cover'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.thickening_oddSphereMap_of_cover

#check TopComb.MetricThickening.sphereInv_involutive
/-- info: 'TopComb.MetricThickening.sphereInv_involutive'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.sphereInv_involutive

#check TopComb.MetricThickening.continuous_sphereInv
/-- info: 'TopComb.MetricThickening.continuous_sphereInv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.continuous_sphereInv

#check TopComb.MetricThickening.oddSphereMap_circle
/-- info: 'TopComb.MetricThickening.oddSphereMap_circle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.oddSphereMap_circle

#check TopComb.MetricThickening.coindexGE_circle
/-- info: 'TopComb.MetricThickening.coindexGE_circle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MetricThickening.coindexGE_circle
