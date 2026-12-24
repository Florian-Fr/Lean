module

import TopComb.TransformationGroups.RepresentationObstruction.SkeletonHomotopy
import TopComb.TransformationGroups.RepresentationObstruction.TangentRepresentations
import TopComb.TransformationGroups.RepresentationObstruction.FiniteGroups
import TopComb.TransformationGroups.RepresentationObstruction.CyclicFiveExample

/-! # Axiom audit of the library: representations at two fixed points for compact Lie groups

Prints the statements used for Theorem VI.10.2 of Bredon's *Introduction to Compact Transformation
Groups* for compact Lie groups and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RepresentationObstruction.lean`. -/

#check TopComb.isNSimple_of_simplyConnected
/-- info: 'TopComb.isNSimple_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNSimple_of_simplyConnected

#check TopComb.SimpleTarget.homotopyRep_ρ_fixed
/-- info: 'TopComb.SimpleTarget.homotopyRep_ρ_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.homotopyRep_ρ_fixed

#check TopComb.homotopyCoefficients_ρ_fixed
/-- info: 'TopComb.homotopyCoefficients_ρ_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyCoefficients_ρ_fixed

#check TopComb.RelGCWComplex.exists_cylinder_extension
/-- info: 'TopComb.RelGCWComplex.exists_cylinder_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_cylinder_extension

#check TopComb.RelGCWComplex.skeletonAction
/-- info: 'TopComb.RelGCWComplex.skeletonAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.skeletonAction

#check TopComb.RelGCWComplex.coe_skeletonAction
/-- info: 'TopComb.RelGCWComplex.coe_skeletonAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.coe_skeletonAction

#check TopComb.RelGCWComplex.isCompact_skeletonLT_of_finite
/-- info: 'TopComb.RelGCWComplex.isCompact_skeletonLT_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isCompact_skeletonLT_of_finite

#check TopComb.RelGCWComplex.exists_homotopy_skeleton
/-- info: 'TopComb.RelGCWComplex.exists_homotopy_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_skeleton

#check TopComb.RelGCWComplex.exists_map_of_contractible
/-- info: 'TopComb.RelGCWComplex.exists_map_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_map_of_contractible

#check TopComb.RelGCWComplex.exists_homotopy_skeleton_of_contractible
/-- info: 'TopComb.RelGCWComplex.exists_homotopy_skeleton_of_contractible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_skeleton_of_contractible

#check TopComb.RelGCWComplex.homotopyCohomology
/-- info: 'TopComb.RelGCWComplex.homotopyCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.homotopyCohomology

#check TopComb.RelGCWComplex.exists_homotopy_of_homotopyCohomology
/-- info: 'TopComb.RelGCWComplex.exists_homotopy_of_homotopyCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_homotopy_of_homotopyCohomology

#check TopComb.RelGCWComplex.t2Space_skeletonAction
/-- info: 'TopComb.RelGCWComplex.t2Space_skeletonAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.t2Space_skeletonAction

#check TopComb.RelGCWComplex.compactSpace_skeletonAction
/-- info: 'TopComb.RelGCWComplex.compactSpace_skeletonAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.compactSpace_skeletonAction

#check TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_cohomology
/-- info: 'TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_cohomology

#check TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology
/-- info: 'TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology

#check TopComb.RelGCWComplex.nonempty_cell_zero
/-- info: 'TopComb.RelGCWComplex.nonempty_cell_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.nonempty_cell_zero

#check TopComb.RelGCWComplex.exists_projectiveResolution
/-- info: 'TopComb.RelGCWComplex.exists_projectiveResolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_projectiveResolution

#check TopComb.RelGCWComplex.nonempty_cellularCohomology_iso
/-- info: 'TopComb.RelGCWComplex.nonempty_cellularCohomology_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.nonempty_cellularCohomology_iso

#check TopComb.inflateHomotopyCoefficientsIso
/-- info: 'TopComb.inflateHomotopyCoefficientsIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflateHomotopyCoefficientsIso

#check TopComb.nonempty_homotopyCohomology_iso
/-- info: 'TopComb.nonempty_homotopyCohomology_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyCohomology_iso

#check TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_finite
/-- info: 'TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_finite

#check TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_finite
/-- info: 'TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_finite

#check TopComb.KTheory.CyclicRepRing.five_eq_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.five_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.five_eq_mul

#check TopComb.KTheory.CyclicRepRing.five_eq_sq_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.five_eq_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.five_eq_sq_mul

#check TopComb.KTheory.CyclicRepRing.five_sq_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.five_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.five_sq_mul

#check TopComb.KTheory.CyclicRepRing.five_cube_mul
/-- info: 'TopComb.KTheory.CyclicRepRing.five_cube_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.five_cube_mul

#check TopComb.KTheory.CyclicRepRing.not_five_cube_dvd
/-- info: 'TopComb.KTheory.CyclicRepRing.not_five_cube_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.not_five_cube_dvd

#check TopComb.KTheory.CyclicRepRing.not_five_dvd
/-- info: 'TopComb.KTheory.CyclicRepRing.not_five_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.CyclicRepRing.not_five_dvd

#check TopComb.subsingleton_groupCohomology_of_subsingleton
/-- info: 'TopComb.subsingleton_groupCohomology_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_groupCohomology_of_subsingleton

#check TopComb.tangentDifference_ne_of_card_eq_five
/-- info: 'TopComb.tangentDifference_ne_of_card_eq_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentDifference_ne_of_card_eq_five
