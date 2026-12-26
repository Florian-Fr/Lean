import AffineTverbergType

/-! # Axiom audit

Prints the statements of the formalized results of arXiv:1702.05466 and checks that each of them
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit.lean`.

To read the statements one needs the definitions in `AffineTverbergType/Defs.lean` (`TvAdmissible`,
`APConj`, `AffAPConjEq`, `TopOccurs`, `TopBLN`, `tup123`) and, in the library (`../../lib`,
namespace `TopComb`), `TopComb/Prescribable/Exact.lean` (`TopPrescribableEq`, `AffPrescribableEq`,
`DisjFacesEq`), `TopComb/Prescribable/Defs.lean` (`face`, `ImagesMeet`, `affMap`, `Balanced`, the
`≤`-forms), `TopComb/Basic/Defs.lean` (`Simplex`, `J`, `W`, `SW`, `tupAct`, `IsSrMap`),
`TopComb/Spaces/Deleted.lean` (`SigmaSet`), `TopComb/Spaces/Chessboard.lean` (`sigmaCx`) and
`TopComb/Prescribable/Inputs.lean` (`Colorful`, `Occurs`, `PorStatement`), `TopComb/Por/Defs.lean`
(`GP`, `lift`), `TopComb/Decomp/Superlevel.lean` (`lam`) and `TopComb/Spaces/CycleJoin.lean`
(`CycleJoin`); in the package of arXiv:2612.02152 (`../2612.02152`), `Results/OrbitCollapse.lean`
(`joinAff`, `CollapsesOrbit`).

Theorem 4.5 is stated in a corrected form (`d ≥ 3`), confirmed by the author; see the
README. -/

-- Definitions.
#check AffineTverbergType.TvAdmissible
#check AffineTverbergType.APConj
#check AffineTverbergType.AffAPConjEq
#check AffineTverbergType.TopOccurs
#check AffineTverbergType.TopBLN
#check AffineTverbergType.tup123
#check AffineTverbergType.Conjecture_2_3
#check AffineTverbergType.Problem_2_6

-- Theorem 2.7: the first half of Conjecture 2.3 implies the affine AP conjecture; with Pór's
-- theorem, the affine AP conjecture holds; Theorem 2.5 (d ≤ 3).
#check AffineTverbergType.theorem_2_7
#check AffineTverbergType.affAPConjEq
#check AffineTverbergType.affPrescribableEq_of_bounds
#check AffineTverbergType.theorem_2_5

/-- info: 'AffineTverbergType.theorem_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_7

/-- info: 'AffineTverbergType.affAPConjEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.affAPConjEq

/-- info: 'AffineTverbergType.affPrescribableEq_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.affPrescribableEq_of_bounds

/-- info: 'AffineTverbergType.theorem_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_5

-- Theorem 2.8.
#check AffineTverbergType.theorem_2_8

/-- info: 'AffineTverbergType.theorem_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_8

-- Corollary 2.9: (1, 2, 3, …, 3); the AP conjecture and the continuous relaxation of Conjecture 2.3
-- fail; the affine form of the latter holds.
#check AffineTverbergType.corollary_2_9
#check AffineTverbergType.corollary_2_9_tup123
#check AffineTverbergType.corollary_2_9_not_APConj
#check AffineTverbergType.corollary_2_9_not_topBLN
#check AffineTverbergType.topBLN_affine

/-- info: 'AffineTverbergType.corollary_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_9

/-- info: 'AffineTverbergType.corollary_2_9_tup123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_9_tup123

/-- info: 'AffineTverbergType.corollary_2_9_not_APConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_9_not_APConj

/-- info: 'AffineTverbergType.corollary_2_9_not_topBLN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_9_not_topBLN

/-- info: 'AffineTverbergType.topBLN_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.topBLN_affine

-- Lemma 2.10 (constraint map, every balanced tuple), Lemma 2.11 (Özaydin, N ≥ (r-1)(d+2)),
-- Theorem 2.12 (balanced AP, exact dimensions), Corollary 2.13.
#check AffineTverbergType.lemma_2_10
#check AffineTverbergType.lemma_2_11
#check AffineTverbergType.theorem_2_12
#check AffineTverbergType.theorem_2_12_prescribable
#check AffineTverbergType.corollary_2_13

/-- info: 'AffineTverbergType.lemma_2_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.lemma_2_10

/-- info: 'AffineTverbergType.lemma_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.lemma_2_11

/-- info: 'AffineTverbergType.theorem_2_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_12

/-- info: 'AffineTverbergType.theorem_2_12_prescribable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_12_prescribable

/-- info: 'AffineTverbergType.corollary_2_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_13

-- Theorems 3.1, 3.2 and 3.4.
#check AffineTverbergType.theorem_3_1

/--
info: 'AffineTverbergType.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_3_1

#check AffineTverbergType.theorem_3_2
#check AffineTverbergType.theorem_3_2_sigmaCx

/--
info: 'AffineTverbergType.theorem_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_3_2

/--
info: 'AffineTverbergType.theorem_3_2_sigmaCx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_3_2_sigmaCx

#check AffineTverbergType.theorem_3_4

/-- info: 'AffineTverbergType.theorem_3_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_3_4

-- Theorems 4.1 (Soberón), 4.2, 4.4, and 4.5 (corrected: d ≥ 3).
#check AffineTverbergType.theorem_4_1
#check AffineTverbergType.theorem_4_2
#check AffineTverbergType.theorem_4_4
#check AffineTverbergType.theorem_4_5
#check AffineTverbergType.theorem_4_5_le

/-- info: 'AffineTverbergType.theorem_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_1

/-- info: 'AffineTverbergType.theorem_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_2

/-- info: 'AffineTverbergType.theorem_4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_4

/-- info: 'AffineTverbergType.theorem_4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_5

/-- info: 'AffineTverbergType.theorem_4_5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_5_le

-- Conjecture 2.3 (Pór), Theorem 2.4, Problem 2.6, Lemmas 3.3 and 4.3 in general form, and the
-- remarks of §§2 and 4 (`AffineTverbergType/Remarks.lean`).
#check AffineTverbergType.half_le_of_affPrescribableEq
#check AffineTverbergType.half_le_of_topPrescribableEq
#check AffineTverbergType.apConj_two
#check AffineTverbergType.conjecture_2_3
#check AffineTverbergType.theorem_2_4
#check AffineTverbergType.exists_colorful_tup123
#check AffineTverbergType.problem_2_6_of_balanced
#check AffineTverbergType.problem_2_6_two
#check AffineTverbergType.problem_2_6_balanced_optimal
#check AffineTverbergType.theorem_2_8_tame
#check AffineTverbergType.corollary_2_13_not_isPrimePow
#check AffineTverbergType.lemma_3_3_cohomologySphere

/--
info: 'AffineTverbergType.lemma_3_3_cohomologySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.lemma_3_3_cohomologySphere

#check AffineTverbergType.lemma_3_3
#check AffineTverbergType.lemma_4_3
#check AffineTverbergType.theorem_4_4_cycleJoin
#check AffineTverbergType.theorem_4_5_basuGhosh

/-- info: 'AffineTverbergType.half_le_of_affPrescribableEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.half_le_of_affPrescribableEq

/-- info: 'AffineTverbergType.half_le_of_topPrescribableEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.half_le_of_topPrescribableEq

/-- info: 'AffineTverbergType.apConj_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.apConj_two

/-- info: 'AffineTverbergType.conjecture_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.conjecture_2_3

/-- info: 'AffineTverbergType.theorem_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_4

/-- info: 'AffineTverbergType.exists_colorful_tup123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.exists_colorful_tup123

/-- info: 'AffineTverbergType.problem_2_6_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.problem_2_6_of_balanced

/-- info: 'AffineTverbergType.problem_2_6_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.problem_2_6_two

/-- info: 'AffineTverbergType.problem_2_6_balanced_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.problem_2_6_balanced_optimal

/-- info: 'AffineTverbergType.theorem_2_8_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_2_8_tame

/-- info: 'AffineTverbergType.corollary_2_13_not_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.corollary_2_13_not_isPrimePow

/-- info: 'AffineTverbergType.lemma_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.lemma_3_3

/-- info: 'AffineTverbergType.lemma_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.lemma_4_3

/-- info: 'AffineTverbergType.theorem_4_4_cycleJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_4_cycleJoin

/-- info: 'AffineTverbergType.theorem_4_5_basuGhosh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AffineTverbergType.theorem_4_5_basuGhosh

#check AffineTverbergType.not_collapsesOrbit_of_equivariant

/--
info: 'AffineTverbergType.not_collapsesOrbit_of_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.not_collapsesOrbit_of_equivariant

#check AffineTverbergType.theorem_4_5_all_dims_le

/--
info: 'AffineTverbergType.theorem_4_5_all_dims_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_4_5_all_dims_le

#check AffineTverbergType.theorem_4_5_all_dims

/--
info: 'AffineTverbergType.theorem_4_5_all_dims' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_4_5_all_dims

#check AffineTverbergType.theorem_4_5_dim_one

/--
info: 'AffineTverbergType.theorem_4_5_dim_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_4_5_dim_one

#check AffineTverbergType.collapsesOrbit_of_orbitCoeff

/--
info: 'AffineTverbergType.collapsesOrbit_of_orbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.collapsesOrbit_of_orbitCoeff

#check AffineTverbergType.exists_not_collapsesOrbit_join

/--
info: 'AffineTverbergType.exists_not_collapsesOrbit_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.exists_not_collapsesOrbit_join

#check AffineTverbergType.exists_collapsesOrbit_nine_one

/--
info: 'AffineTverbergType.exists_collapsesOrbit_nine_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.exists_collapsesOrbit_nine_one

#check AffineTverbergType.exists_collapsesOrbit_four_two

/--
info: 'AffineTverbergType.exists_collapsesOrbit_four_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.exists_collapsesOrbit_four_two

#check AffineTverbergType.exists_collapsesOrbit_four_one

/--
info: 'AffineTverbergType.exists_collapsesOrbit_four_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.exists_collapsesOrbit_four_one

#check AffineTverbergType.theorem_4_5_iff

/--
info: 'AffineTverbergType.theorem_4_5_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineTverbergType.theorem_4_5_iff
