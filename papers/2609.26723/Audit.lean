module

import RamosCounterexamples

/-!
# Statements and axioms for the Ramos counterexamples

The statement of every formalized result of arXiv:2609.26723 (Theorem 1.1, Corollary 1.2,
Propositions 2.1 and 3.1, Lemmas 3.2 and 4.1, Theorem 3.3 with (4) and (5), Corollary 5.1 with
`p₊(4) = 6`, the genericity assertion in its proof, the smooth densities and the ellipsoid variant
of the counterexamples with the center and covariance of the ellipsoid measures, `Δ(2,2) = 3`, and
the negation of Ramos' conjecture for two hyperplanes), with a guard on the axioms of each. The
conjecture itself is the proposition `RamosCounterexamples.RamosConjectureTwo`, and `Δ(m,2)` is
`RamosCounterexamples.Delta2`.
-/

#check RamosCounterexamples.theorem_1_1
/-- info: 'RamosCounterexamples.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_1_1

#check RamosCounterexamples.theorem_1_1_delta
/-- info: 'RamosCounterexamples.theorem_1_1_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_1_1_delta

#check RamosCounterexamples.six_gaussian_counterexample
/-- info: 'RamosCounterexamples.six_gaussian_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.six_gaussian_counterexample

#check RamosCounterexamples.six_measure_threshold_lower
/-- info: 'RamosCounterexamples.six_measure_threshold_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.six_measure_threshold_lower

#check RamosCounterexamples.corollary_1_2_lower
/-- info: 'RamosCounterexamples.corollary_1_2_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_1_2_lower

#check RamosCounterexamples.proposition_2_1
/-- info: 'RamosCounterexamples.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.proposition_2_1

#check RamosCounterexamples.proposition_3_1
/-- info: 'RamosCounterexamples.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.proposition_3_1

#check RamosCounterexamples.commonEquipartition_iff_normal_pair
/-- info: 'RamosCounterexamples.commonEquipartition_iff_normal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.commonEquipartition_iff_normal_pair

#check RamosCounterexamples.lemma_3_2
/-- info: 'RamosCounterexamples.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.lemma_3_2

#check RamosCounterexamples.not_equipartProp_of_prpsd
/-- info: 'RamosCounterexamples.not_equipartProp_of_prpsd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.not_equipartProp_of_prpsd

#check RamosCounterexamples.gaussian_counterexample_of_nonsingular
/-- info: 'RamosCounterexamples.gaussian_counterexample_of_nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.gaussian_counterexample_of_nonsingular

#check RamosCounterexamples.theorem_3_3
/-- info: 'RamosCounterexamples.theorem_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_3_3

#check RamosCounterexamples.gaussEquipartProp_of_threshold_le
/-- info: 'RamosCounterexamples.gaussEquipartProp_of_threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.gaussEquipartProp_of_threshold_le

#check RamosCounterexamples.gaussEquipartProp_iff_threshold_le
/-- info: 'RamosCounterexamples.gaussEquipartProp_iff_threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.gaussEquipartProp_iff_threshold_le

#check RamosCounterexamples.equation_4
/-- info: 'RamosCounterexamples.equation_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.equation_4

#check RamosCounterexamples.equation_5
/-- info: 'RamosCounterexamples.equation_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.equation_5

#check RamosCounterexamples.lemma_4_1
/-- info: 'RamosCounterexamples.lemma_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.lemma_4_1

#check RamosCounterexamples.prpsd_even
/-- info: 'RamosCounterexamples.prpsd_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.prpsd_even

#check RamosCounterexamples.pPlus_even_le
/-- info: 'RamosCounterexamples.pPlus_even_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.pPlus_even_le

#check RamosCounterexamples.corollary_5_1_even_upper
/-- info: 'RamosCounterexamples.corollary_5_1_even_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_even_upper

#check RamosCounterexamples.corollary_5_1_even_posDef
/-- info: 'RamosCounterexamples.corollary_5_1_even_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_even_posDef

#check RamosCounterexamples.pPlus_four_le_six
/-- info: 'RamosCounterexamples.pPlus_four_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.pPlus_four_le_six

#check RamosCounterexamples.Delta2

#check RamosCounterexamples.RamosConjectureTwo

#check RamosCounterexamples.equipartProp_delta2
/-- info: 'RamosCounterexamples.equipartProp_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.equipartProp_delta2

#check RamosCounterexamples.equipartProp_iff_delta2_le
/-- info: 'RamosCounterexamples.equipartProp_iff_delta2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.equipartProp_iff_delta2_le

#check RamosCounterexamples.delta2_le_mlvz
/-- info: 'RamosCounterexamples.delta2_le_mlvz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.delta2_le_mlvz

#check RamosCounterexamples.corollary_1_2_upper
/-- info: 'RamosCounterexamples.corollary_1_2_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_1_2_upper

#check RamosCounterexamples.corollary_1_2
/-- info: 'RamosCounterexamples.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_1_2

#check RamosCounterexamples.delta2_six
/-- info: 'RamosCounterexamples.delta2_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.delta2_six

#check RamosCounterexamples.theorem_1_1_delta2
/-- info: 'RamosCounterexamples.theorem_1_1_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_1_1_delta2

#check RamosCounterexamples.delta2_ne_ramos
/-- info: 'RamosCounterexamples.delta2_ne_ramos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.delta2_ne_ramos

#check RamosCounterexamples.not_ramosConjectureTwo
/-- info: 'RamosCounterexamples.not_ramosConjectureTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.not_ramosConjectureTwo

#check RamosCounterexamples.corollary_5_1_odd_upper
/-- info: 'RamosCounterexamples.corollary_5_1_odd_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_odd_upper

#check RamosCounterexamples.corollary_5_1_odd_posDef
/-- info: 'RamosCounterexamples.corollary_5_1_odd_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_odd_posDef

#check RamosCounterexamples.theorem_1_1_smooth_densities
/-- info: 'RamosCounterexamples.theorem_1_1_smooth_densities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_1_1_smooth_densities

#check RamosCounterexamples.lemma_3_2_ellipsoids
/-- info: 'RamosCounterexamples.lemma_3_2_ellipsoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.lemma_3_2_ellipsoids

#check RamosCounterexamples.theorem_1_1_ellipsoids
/-- info: 'RamosCounterexamples.theorem_1_1_ellipsoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.theorem_1_1_ellipsoids

#check RamosCounterexamples.ellipsoid_center_covariance
/-- info: 'RamosCounterexamples.ellipsoid_center_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.ellipsoid_center_covariance

#check RamosCounterexamples.delta2_two
/-- info: 'RamosCounterexamples.delta2_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.delta2_two

#check RamosCounterexamples.corollary_5_1_odd_lower
/-- info: 'RamosCounterexamples.corollary_5_1_odd_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_odd_lower

#check RamosCounterexamples.corollary_5_1_even_lower
/-- info: 'RamosCounterexamples.corollary_5_1_even_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_even_lower

#check RamosCounterexamples.corollary_5_1_odd
/-- info: 'RamosCounterexamples.corollary_5_1_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_odd

#check RamosCounterexamples.corollary_5_1_even
/-- info: 'RamosCounterexamples.corollary_5_1_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_even

#check RamosCounterexamples.corollary_5_1
/-- info: 'RamosCounterexamples.corollary_5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1

#check RamosCounterexamples.pPlus_four
/-- info: 'RamosCounterexamples.pPlus_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.pPlus_four

#check RamosCounterexamples.corollary_5_1_generic
/--
info: 'RamosCounterexamples.corollary_5_1_generic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RamosCounterexamples.corollary_5_1_generic
