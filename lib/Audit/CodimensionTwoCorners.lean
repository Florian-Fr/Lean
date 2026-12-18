module

import TopComb.TransformationGroups.CodimensionTwoCorners

/-! # Axiom audit of the library: corners of the orbit space in codimension two

Prints the results of `TopComb.TransformationGroups.CodimensionTwoCorners` (the set `C*` of the
boundary of the orbit space in codimension two is discrete, and Lemma IV.8.4 of Bredon's
*Introduction to Compact Transformation Groups*) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CodimensionTwoCorners.lean`. -/

#check TopComb.exists_ne_zero_inner_eq_zero
/-- info: 'TopComb.exists_ne_zero_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_zero_inner_eq_zero

#check TopComb.infinite_setOf_inner_eq_zero_norm_eq
/-- info: 'TopComb.infinite_setOf_inner_eq_zero_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_setOf_inner_eq_zero_norm_eq

#check TopComb.coveringDim_quotient_lt_of_not_finiteIndex
/-- info: 'TopComb.coveringDim_quotient_lt_of_not_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_lt_of_not_finiteIndex

#check TopComb.orthogonal_codimTwo_boundary
/-- info: 'TopComb.orthogonal_codimTwo_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonal_codimTwo_boundary

#check TopComb.stabilizer_orthogonal_smul
/-- info: 'TopComb.stabilizer_orthogonal_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_orthogonal_smul

#check TopComb.orthogonal_fixed_line
/-- info: 'TopComb.orthogonal_fixed_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonal_fixed_line

#check TopComb.orbitTypeCorners
/-- info: 'TopComb.orbitTypeCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeCorners

#check TopComb.exists_mem_nhds_inter_orbitTypeCorners_subset
/-- info: 'TopComb.exists_mem_nhds_inter_orbitTypeCorners_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_nhds_inter_orbitTypeCorners_subset

#check TopComb.discreteTopology_orbitTypeCorners
/-- info: 'TopComb.discreteTopology_orbitTypeCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteTopology_orbitTypeCorners

#check TopComb.not_finiteIndex_of_mem_orbitTypeCorners
/-- info: 'TopComb.not_finiteIndex_of_mem_orbitTypeCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_finiteIndex_of_mem_orbitTypeCorners

#check TopComb.coveringDim_orbit_lt_of_mem_orbitTypeCorners
/-- info: 'TopComb.coveringDim_orbit_lt_of_mem_orbitTypeCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbit_lt_of_mem_orbitTypeCorners
