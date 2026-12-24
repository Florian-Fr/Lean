import TopComb.EquivariantHopf.OrientedEquivalences.Cancellation
import TopComb.EquivariantHopf.OrientedEquivalences.UnitaryHopf
import TopComb.EquivariantHopf.OrientedEquivalences.Universes
import TopComb.EquivariantHopf.ZeroDimensional.Assumptions
import TopComb.EquivariantHopf.ZeroDimensional.Classification
import TopComb.EquivariantHopf.ZeroDimensional.Orientations
import TopComb.EquivariantHopf.ZeroDimensional.ReducedCohomology
import TopComb.EquivariantHopf.ZeroDimensional.Suspension
import TopComb.EquivariantHopf.ZeroDimensional.SuspensionIso

/-!
Axioms of the library modules on oriented homotopy equivalences of unit spheres and on the
equivariant theorem of Hopf for groups `K` with `n(K) = 0`.
-/

/--
info: 'TopComb.UnitaryRep.fixedDegree_idMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_idMap

/--
info: 'TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one

/--
info: 'TopComb.UnitaryRep.isGHomotopic_of_fixedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isGHomotopic_of_fixedDegree_eq

/--
info: 'TopComb.UnitaryRep.exists_oriented_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_oriented_inverse

/--
info: 'TopComb.UnitaryRep.isotropyTypes_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isotropyTypes_sumRep

/--
info: 'TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_forall_fixedDegree_eq_one_of_sum

/--
info: 'TopComb.UnitaryRep.fixedDegree_mapConjSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_mapConjSubgroup

/--
info: 'TopComb.UnitaryRep.fixedDegree_eq_of_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_eq_of_fixed_eq

/--
info: 'TopComb.UnitaryRep.fixed_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixed_antitone

/--
info: 'TopComb.UnitaryRep.fixedDegree_eq_of_finrank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_eq_of_finrank_eq

/--
info: 'TopComb.UnitaryRep.fixedDegree_of_finrank_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_of_finrank_eq_zero

/--
info: 'TopComb.UnitaryRep.fixedDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_congr

/--
info: 'TopComb.UnitaryRep.realDim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realDim_eq

/--
info: 'TopComb.UnitaryRep.realDim_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realDim_congr

/--
info: 'TopComb.UnitaryRep.exists_complexOrientation_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_complexOrientation_one

/--
info: 'TopComb.UnitaryRep.geometric_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.geometric_sphere

/--
info: 'TopComb.UnitaryRep.hopfAssumptions_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.hopfAssumptions_sphere

/--
info: 'TopComb.UnitaryRep.exists_complexOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_complexOrientation

/--
info: 'TopComb.UnitaryRep.realDim_add_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.realDim_add_two_le

/--
info: 'TopComb.UnitaryRep.two_le_realDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.two_le_realDim

/--
info: 'TopComb.UnitaryRep.fixedAbove_subset_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedAbove_subset_skeletonLT

/--
info: 'TopComb.UnitaryRep.fixedDegree_modEq_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_modEq_of_family

/--
info: 'TopComb.UnitaryRep.exists_fixedDegree_eq_of_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_fixedDegree_eq_of_family

/--
info: 'TopComb.UnitaryRep.nonempty_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.nonempty_equivariantMap

/--
info: 'TopComb.UnitaryRep.exists_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_transport

/--
info: 'TopComb.UnitaryRep.coordRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coordRep_apply

/--
info: 'TopComb.UnitaryRep.coordRep_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coordRep_symm_apply

/--
info: 'TopComb.UnitaryRep.sumRep_coordRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.sumRep_coordRep

/--
info: 'TopComb.UnitaryRep.fixedDegree_joinMap_idMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_joinMap_idMap

/--
info: 'TopComb.UnitaryRep.exists_oriented_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_oriented_of_sum

/--
info: 'TopComb.ZeroHopfOrientation.degree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfOrientation.degree_spec

/--
info: 'TopComb.ZeroHopfOrientation.degree_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfOrientation.degree_mem

/--
info: 'TopComb.joined_fixed_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joined_fixed_of_isGHomotopic

/--
info: 'TopComb.ZeroHopfOrientation.degree_eq_of_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfOrientation.degree_eq_of_isGHomotopic

/--
info: 'TopComb.discreteTopology_of_subset_skeletonLT_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteTopology_of_subset_skeletonLT_one

/--
info: 'TopComb.HopfAssumptions.discreteTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.discreteTopology

/--
info: 'TopComb.ZeroHopfAssumptions.nonempty_target_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.nonempty_target_zero

/--
info: 'TopComb.ZeroHopfAssumptions.nonempty_zeroHopfOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.nonempty_zeroHopfOrientation

/--
info: 'TopComb.ZeroHopfAssumptions.exists_eq_or_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.exists_eq_or_eq

/--
info: 'TopComb.ZeroHopfAssumptions.card_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.card_fixedPoints

/--
info: 'TopComb.smul_ne_of_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_ne_of_stabilizer_eq

/--
info: 'TopComb.ZeroHopfAssumptions.smul_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.smul_ne

/--
info: 'TopComb.ZeroHopfAssumptions.card_normalizerQuotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.card_normalizerQuotient_le

/--
info: 'TopComb.ZeroHopfAssumptions.not_joined_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.not_joined_smul

/--
info: 'TopComb.ZeroHopfAssumptions.degree_eq_one_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.degree_eq_one_or

/--
info: 'TopComb.ZeroHopfAssumptions.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.degree_modEq

/--
info: 'TopComb.HopfAssumptions.exists_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_fixed_eq

/--
info: 'TopComb.ZeroHopfAssumptions.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.exists_degree_eq

/--
info: 'TopComb.exists_homotopy_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopy_of_discrete

/--
info: 'TopComb.IsGHomotopyOn.exists_addClass_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHomotopyOn.exists_addClass_of_discrete

/--
info: 'TopComb.HopfAssumptions.isGHomotopic_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_of_joined

/--
info: 'TopComb.HopfAssumptions.isGHomotopic_iff_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_iff_joined

/--
info: 'TopComb.ZeroHopfAssumptions.isGHomotopic_iff_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.isGHomotopic_iff_degree

/--
info: 'TopComb.reducedPullback_homeomorph_comp_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedPullback_homeomorph_comp_symm

/--
info: 'TopComb.reducedPullback_homeomorph_symm_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedPullback_homeomorph_symm_comp

/--
info: 'TopComb.reducedDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_congr

/--
info: 'TopComb.ZeroHopfOrientation.exists_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfOrientation.exists_transport

/--
info: 'TopComb.ZeroHopfOrientation.exists_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfOrientation.exists_invariant

/--
info: 'TopComb.TwoPoints.not_joined_pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoPoints.not_joined_pole

/--
info: 'TopComb.TwoPoints.joined_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoPoints.joined_or

/--
info: 'TopComb.TwoPoints.assumptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoPoints.assumptions

/--
info: 'TopComb.TwoPoints.top_mem_hopfSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoPoints.top_mem_hopfSupport

/--
info: 'TopComb.TwoPoints.exists_not_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwoPoints.exists_not_isGHomotopic

/--
info: 'TopComb.pointValue_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointValue_ext

/--
info: 'TopComb.pointValue_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointValue_pullback

/--
info: 'TopComb.pointValue_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointValue_eq_of_joined

/--
info: 'TopComb.exists_pointValue_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pointValue_eq

/--
info: 'TopComb.mem_constantClasses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_constantClasses_iff

/--
info: 'TopComb.reducedClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedClass_surjective

/--
info: 'TopComb.reducedClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedClass_eq_iff

/--
info: 'TopComb.valueDifference_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueDifference_mk

/--
info: 'TopComb.valueDifference_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueDifference_pullback

/--
info: 'TopComb.reducedCohomologyZero_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedCohomologyZero_ext

/--
info: 'TopComb.valueDifference_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueDifference_eq_of_joined

/--
info: 'TopComb.valueDifference_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueDifference_self

/--
info: 'TopComb.valueDifference_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.valueDifference_swap

/--
info: 'TopComb.exists_valueDifference_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_valueDifference_eq

/--
info: 'TopComb.reducedPullback_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedPullback_id

/--
info: 'TopComb.reducedPullback_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedPullback_comp

/--
info: 'TopComb.reducedPullback_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedPullback_eq_of_joined

/--
info: 'TopComb.card_zerothHomotopy_eq_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_zerothHomotopy_eq_two_iff

/--
info: 'TopComb.ReducedOrientation.exists_points' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.exists_points

/--
info: 'TopComb.nonempty_reducedOrientation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedOrientation_iff

/--
info: 'TopComb.ReducedOrientation.eq_smul_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.eq_smul_generator

/--
info: 'TopComb.ReducedOrientation.valueDifference_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.valueDifference_eq

/--
info: 'TopComb.ReducedOrientation.valueDifference_generator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.valueDifference_generator

/--
info: 'TopComb.ReducedOrientation.valueDifference_generator_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.valueDifference_generator_eq_zero_iff

/--
info: 'TopComb.ReducedOrientation.joined_of_valueDifference_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ReducedOrientation.joined_of_valueDifference_eq

/--
info: 'TopComb.reducedDegree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_spec

/--
info: 'TopComb.reducedDegree_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_mul

/--
info: 'TopComb.reducedDegree_eq_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_eq_of_joined

/--
info: 'TopComb.reducedDegree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_eq_of_homotopic

/--
info: 'TopComb.reducedDegree_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_eq_zero_iff

/--
info: 'TopComb.reducedDegree_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_mem

/--
info: 'TopComb.joined_of_reducedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joined_of_reducedDegree_eq

/--
info: 'TopComb.reducedDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_comp

/--
info: 'TopComb.reducedDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_id

/--
info: 'TopComb.reducedDegree_eq_of_commute' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedDegree_eq_of_commute

/--
info: 'TopComb.suspendedDimension_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedDimension_pos

/--
info: 'TopComb.ZeroHopfAssumptions.iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.iteratedSuspension

/--
info: 'TopComb.ZeroHopfAssumptions.mem_hopfSupport_iteratedSuspension_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ZeroHopfAssumptions.mem_hopfSupport_iteratedSuspension_iff

/--
info: 'TopComb.GUSuspension.surjective_fixedSuspensionHom_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.surjective_fixedSuspensionHom_zero

/--
info: 'TopComb.GUSuspension.ker_fixedSuspensionHom_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.ker_fixedSuspensionHom_zero

/--
info: 'TopComb.GUSuspension.reducedSuspensionHom_reducedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.reducedSuspensionHom_reducedClass

/--
info: 'TopComb.GUSuspension.bijective_reducedSuspensionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.bijective_reducedSuspensionHom

/--
info: 'TopComb.GUSuspension.reducedSuspensionIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.reducedSuspensionIso_natural

/--
info: 'TopComb.reducedIteratedIso_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedIteratedIso_translation

/--
info: 'TopComb.reducedIteratedIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedIteratedIso_natural

/--
info: 'TopComb.mapDegree_reducedIterated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_reducedIterated

/--
info: 'TopComb.nonempty_homologyIso_of_card_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologyIso_of_card_components

/--
info: 'TopComb.nonempty_iterated_homologyIso_of_card_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_iterated_homologyIso_of_card_components

/--
info: 'TopComb.nonempty_homotopyEquiv_of_card_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_of_card_components
