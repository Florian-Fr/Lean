module

import TopComb.Cech.SmithGysinRank
import TopComb.Cech.RationalSpheres
import TopComb.Cech.ToralIteration
import TopComb.Cech.FloydCircle
import TopComb.Cech.FloydTorus

/-! # Axiom audit of the library: rational Floyd theorems and toral actions

Prints the statements on ranks in the Smith–Gysin sequence (Floyd's descending induction in steps
of two, sums from short exact sequences, Euler characteristics, vanishing in one parity, and the
semifree cases of Theorem III.10.9 and Corollary III.10.11 of Bredon, *Introduction to Compact
Transformation Groups*), on rational Čech cohomology spheres and disks (the semifree circle case
of Corollary III.10.10), and on toral actions through the coordinate circles (`Tᵏ`-finitistic
spaces and the iteration over the coordinate circles); Theorem III.10.9 and Corollaries III.10.10,
III.10.11 for the circle with finitely many orbit types and for `Tᵏ`, and Corollary III.10.14;
and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CechToralRational.lean`. -/

#check @TopComb.shiftRank

/--
info: 'TopComb.shiftRank' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shiftRank

#check @TopComb.tsum_Ici_zero

/--
info: 'TopComb.tsum_Ici_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsum_Ici_zero

#check @TopComb.exists_forall_ge_eq_zero_of_tsum_lt_top

/--
info: 'TopComb.exists_forall_ge_eq_zero_of_tsum_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_ge_eq_zero_of_tsum_lt_top

#check @TopComb.floyd_engine_two

/--
info: 'TopComb.floyd_engine_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.floyd_engine_two

#check @TopComb.eq_zero_of_add_eq_self

/--
info: 'TopComb.eq_zero_of_add_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_add_eq_self

#check @TopComb.sum_add_eq_sum_of_rank_triangle

/--
info: 'TopComb.sum_add_eq_sum_of_rank_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_add_eq_sum_of_rank_triangle

#check @TopComb.exists_forall_ge_eq_zero_of_rank_triangle

/--
info: 'TopComb.exists_forall_ge_eq_zero_of_rank_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_ge_eq_zero_of_rank_triangle

#check @TopComb.tsum_eq_tsum_of_rank_triangle

/--
info: 'TopComb.tsum_eq_tsum_of_rank_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsum_eq_tsum_of_rank_triangle

#check @TopComb.rankENat_eq_add_of_shortExact

/--
info: 'TopComb.rankENat_eq_add_of_shortExact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rankENat_eq_add_of_shortExact

#check @TopComb.gradedEulerChar_eq_of_smithGysin

/--
info: 'TopComb.gradedEulerChar_eq_of_smithGysin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_eq_of_smithGysin

#check @TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero_of_parity

/--
info: 'TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero_of_parity

#check @TopComb.Cech.subsingleton_cohomology_orbit_of_injective_of_parity

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbit_of_injective_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbit_of_injective_of_parity

#check @TopComb.Cech.subsingleton_cohomology_orbit_of_parity

/--
info: 'TopComb.Cech.subsingleton_cohomology_orbit_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_orbit_of_parity

#check @TopComb.Cech.orbitUnionRank

/--
info: 'TopComb.Cech.orbitUnionRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitUnionRank

#check @TopComb.Cech.fixedRank

/--
info: 'TopComb.Cech.fixedRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedRank

#check @TopComb.Cech.pairRank

/--
info: 'TopComb.Cech.pairRank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairRank

#check @TopComb.Cech.shiftRank_add_fixedRank_le

/--
info: 'TopComb.Cech.shiftRank_add_fixedRank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shiftRank_add_fixedRank_le

#check @TopComb.Cech.shiftRank_add_tsum_fixed_le

/--
info: 'TopComb.Cech.shiftRank_add_tsum_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shiftRank_add_tsum_fixed_le

#check @TopComb.Cech.tsum_fixed_even_le

/--
info: 'TopComb.Cech.tsum_fixed_even_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_fixed_even_le

#check @TopComb.Cech.gradedEulerChar_eq_of_semifree

/--
info: 'TopComb.Cech.gradedEulerChar_eq_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_of_semifree

#check @TopComb.Cech.fixed_odd_of_semifree

/--
info: 'TopComb.Cech.fixed_odd_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_odd_of_semifree

#check @TopComb.Cech.fixed_even_of_semifree

/--
info: 'TopComb.Cech.fixed_even_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_even_of_semifree

#check @TopComb.Cech.one_le_rankENat_cohomology_point_field

/--
info: 'TopComb.Cech.one_le_rankENat_cohomology_point_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_cohomology_point_field

#check @TopComb.Cech.one_le_rankENat_cohomology_zero_field

/--
info: 'TopComb.Cech.one_le_rankENat_cohomology_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.one_le_rankENat_cohomology_zero_field

#check @TopComb.Cech.rankENat_cohomology_of_isEmpty_field

/--
info: 'TopComb.Cech.rankENat_cohomology_of_isEmpty_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rankENat_cohomology_of_isEmpty_field

#check @TopComb.Cech.IsRatCohomologySphere

/--
info: 'TopComb.Cech.IsRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologySphere

#check @TopComb.Cech.IsRatCohomologyDisk

/--
info: 'TopComb.Cech.IsRatCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologyDisk

#check @TopComb.Cech.IsRatCohomologySphere.of_homeomorph

/--
info: 'TopComb.Cech.IsRatCohomologySphere.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologySphere.of_homeomorph

#check @TopComb.Cech.IsRatCohomologyDisk.of_homeomorph

/--
info: 'TopComb.Cech.IsRatCohomologyDisk.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologyDisk.of_homeomorph

#check @TopComb.Cech.nonempty_of_isRatCohomologySphere

/--
info: 'TopComb.Cech.nonempty_of_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_of_isRatCohomologySphere

#check @TopComb.Cech.IsRatCohomologySphere.eq

/--
info: 'TopComb.Cech.IsRatCohomologySphere.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologySphere.eq

#check @TopComb.Cech.IsRatCohomologyDisk.eq

/--
info: 'TopComb.Cech.IsRatCohomologyDisk.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRatCohomologyDisk.eq

#check @TopComb.Cech.tsum_eq_tsum_even_add_tsum_odd

/--
info: 'TopComb.Cech.tsum_eq_tsum_even_add_tsum_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_eq_tsum_even_add_tsum_odd

#check @TopComb.Cech.exists_ranks_of_parity_le

/--
info: 'TopComb.Cech.exists_ranks_of_parity_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_ranks_of_parity_le

#check @TopComb.Cech.isRatCohomologySphere_of_parity_le

/--
info: 'TopComb.Cech.isRatCohomologySphere_of_parity_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRatCohomologySphere_of_parity_le

#check @TopComb.Cech.isRatCohomologyDisk_of_parity_le

/--
info: 'TopComb.Cech.isRatCohomologyDisk_of_parity_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRatCohomologyDisk_of_parity_le

#check @TopComb.Cech.circle_fixed_isRatCohomologySphere_of_semifree

/--
info: 'TopComb.Cech.circle_fixed_isRatCohomologySphere_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circle_fixed_isRatCohomologySphere_of_semifree

#check @TopComb.Cech.circle_fixed_isRatCohomologyDisk_of_semifree

/--
info: 'TopComb.Cech.circle_fixed_isRatCohomologyDisk_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circle_fixed_isRatCohomologyDisk_of_semifree

#check @TopComb.Cech.coordCircle

/--
info: 'TopComb.Cech.coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coordCircle

#check @TopComb.Cech.continuous_mulSingle_coord

/--
info: 'TopComb.Cech.continuous_mulSingle_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_mulSingle_coord

#check @TopComb.Cech.mulSingle_mem_coordCircle

/--
info: 'TopComb.Cech.mulSingle_mem_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mulSingle_mem_coordCircle

#check @TopComb.Cech.coe_coordCircle

/--
info: 'TopComb.Cech.coe_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.coe_coordCircle

#check @TopComb.Cech.isCompact_coordCircle

/--
info: 'TopComb.Cech.isCompact_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCompact_coordCircle

#check @TopComb.Cech.isClosed_coordCircle

/--
info: 'TopComb.Cech.isClosed_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_coordCircle

#check @TopComb.Cech.isConnected_coordCircle

/--
info: 'TopComb.Cech.isConnected_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isConnected_coordCircle

#check @TopComb.Cech.TorusFinitistic

/--
info: 'TopComb.Cech.TorusFinitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TorusFinitistic

#check @TopComb.Cech.TorusFinitistic.finitistic

/--
info: 'TopComb.Cech.TorusFinitistic.finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TorusFinitistic.finitistic

#check @TopComb.Cech.TorusFinitistic.finitistic_coordCircle

/--
info: 'TopComb.Cech.TorusFinitistic.finitistic_coordCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TorusFinitistic.finitistic_coordCircle

#check @TopComb.Cech.torusPart

/--
info: 'TopComb.Cech.torusPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusPart

#check @TopComb.Cech.smul_mem_torusPart

/--
info: 'TopComb.Cech.smul_mem_torusPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smul_mem_torusPart

#check @TopComb.Cech.isClosed_torusPart

/--
info: 'TopComb.Cech.isClosed_torusPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosed_torusPart

#check @TopComb.Cech.torusPartAction

/--
info: 'TopComb.Cech.torusPartAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusPartAction

#check @TopComb.Cech.torusPartEmptyHomeomorph

/--
info: 'TopComb.Cech.torusPartEmptyHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusPartEmptyHomeomorph

#check @TopComb.Cech.torusPartFixedHomeomorph

/--
info: 'TopComb.Cech.torusPartFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusPartFixedHomeomorph

#check @TopComb.Cech.torusPartInsertHomeomorph

/--
info: 'TopComb.Cech.torusPartInsertHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torusPartInsertHomeomorph

#check @TopComb.Cech.stabilizer_coord

/--
info: 'TopComb.Cech.stabilizer_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.stabilizer_coord

#check @TopComb.Cech.finite_range_stabilizer_of_coord

/--
info: 'TopComb.Cech.finite_range_stabilizer_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_range_stabilizer_of_coord

#check @TopComb.Cech.continuousSMul_of_coord

/--
info: 'TopComb.Cech.continuousSMul_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuousSMul_of_coord

#check @TopComb.Cech.orbitCoordMap

/--
info: 'TopComb.Cech.orbitCoordMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCoordMap

#check @TopComb.Cech.continuous_orbitCoordMap

/--
info: 'TopComb.Cech.continuous_orbitCoordMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_orbitCoordMap

#check @TopComb.Cech.injective_orbitCoordMap

/--
info: 'TopComb.Cech.injective_orbitCoordMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_orbitCoordMap

#check @TopComb.Cech.isClosedMap_orbitCoordMap

/--
info: 'TopComb.Cech.isClosedMap_orbitCoordMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_orbitCoordMap

#check @TopComb.Cech.finitistic_orbit_of_coord

/--
info: 'TopComb.Cech.finitistic_orbit_of_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_orbit_of_coord

#check @TopComb.Cech.torus_fixed_induction

/--
info: 'TopComb.Cech.torus_fixed_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_induction

#check @TopComb.Cech.torus_fixed_induction_of_torusFinitistic

/--
info: 'TopComb.Cech.torus_fixed_induction_of_torusFinitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_induction_of_torusFinitistic

#check @TopComb.gradedEulerChar_congr

/--
info: 'TopComb.gradedEulerChar_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_congr

#check @TopComb.Cech.orbitUnionRank_rootsQuot

/--
info: 'TopComb.Cech.orbitUnionRank_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitUnionRank_rootsQuot

#check @TopComb.Cech.fixedRank_rootsQuot

/--
info: 'TopComb.Cech.fixedRank_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedRank_rootsQuot

#check @TopComb.Cech.pairRank_rootsQuot

/--
info: 'TopComb.Cech.pairRank_rootsQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pairRank_rootsQuot

#check @TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite

/--
info: 'TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite

#check @TopComb.Cech.tsum_fixed_even_le_of_finite

/--
info: 'TopComb.Cech.tsum_fixed_even_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tsum_fixed_even_le_of_finite

#check @TopComb.Cech.cohomologyFG_fixed_orbit_of_rational

/--
info: 'TopComb.Cech.cohomologyFG_fixed_orbit_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyFG_fixed_orbit_of_rational

#check @TopComb.Cech.gradedEulerChar_eq_of_finite

/--
info: 'TopComb.Cech.gradedEulerChar_eq_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.gradedEulerChar_eq_of_finite

#check @TopComb.Cech.fixed_odd_of_finite

/--
info: 'TopComb.Cech.fixed_odd_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_odd_of_finite

#check @TopComb.Cech.fixed_even_of_finite

/--
info: 'TopComb.Cech.fixed_even_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixed_even_of_finite

#check @TopComb.Cech.circle_fixed_isRatCohomologySphere

/--
info: 'TopComb.Cech.circle_fixed_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circle_fixed_isRatCohomologySphere

#check @TopComb.Cech.circle_fixed_isRatCohomologyDisk

/--
info: 'TopComb.Cech.circle_fixed_isRatCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circle_fixed_isRatCohomologyDisk

#check @TopComb.Cech.IsIntCohomologySphere.cohomologyFG

/--
info: 'TopComb.Cech.IsIntCohomologySphere.cohomologyFG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologySphere.cohomologyFG

#check @TopComb.Cech.IsIntCohomologyDisk.cohomologyFG

/--
info: 'TopComb.Cech.IsIntCohomologyDisk.cohomologyFG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyDisk.cohomologyFG

#check @TopComb.Cech.CohomologyFG.of_homeomorph

/--
info: 'TopComb.Cech.CohomologyFG.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CohomologyFG.of_homeomorph

#check @TopComb.Cech.odd_of_odd_of_even_sub

/--
info: 'TopComb.Cech.odd_of_odd_of_even_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.odd_of_odd_of_even_sub

#check @TopComb.Cech.even_sub_of_even_sub

/--
info: 'TopComb.Cech.even_sub_of_even_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.even_sub_of_even_sub

#check @TopComb.Cech.torus_fixed_isRatCohomologySphere

/--
info: 'TopComb.Cech.torus_fixed_isRatCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isRatCohomologySphere

#check @TopComb.Cech.torus_fixed_isRatCohomologyDisk

/--
info: 'TopComb.Cech.torus_fixed_isRatCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isRatCohomologyDisk

#check @TopComb.Cech.torus_fixed_odd

/--
info: 'TopComb.Cech.torus_fixed_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_odd

#check @TopComb.Cech.torus_fixed_even

/--
info: 'TopComb.Cech.torus_fixed_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_even

#check @TopComb.Cech.torus_cohomologyFG_fixed_int

/--
info: 'TopComb.Cech.torus_cohomologyFG_fixed_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_cohomologyFG_fixed_int

#check @TopComb.Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic

/--
info: 'TopComb.Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isIntCohomologySphere_of_torusFinitistic

#check @TopComb.Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic

/--
info: 'TopComb.Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic
