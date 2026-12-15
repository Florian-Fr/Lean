module

import TopComb.OddMaps.ProjCode
import TopComb.OddMaps.Balanced
import TopComb.OddMaps.Caratheodory
import TopComb.OddMaps.CaratheodoryRips
import TopComb.OddMaps.AntipodalCover
import TopComb.OddMaps.Icosahedron
import TopComb.OddMaps.RipsUpper
import TopComb.OddMaps.LatticeCodes
import TopComb.OddMaps.ProjCodeDimension
import TopComb.OddMaps.BlockSimplex

/-! # Axiom audit of the library: projective codes and odd maps

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OddMaps.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`), Theorem 1, Corollaries 3.2,
4.1 and 4.4, Example 4.5, Remark 4.2, and Theorems 4, 10 and 15. -/

#check TopComb.OddMaps.projCode_nonneg
/-- info: 'TopComb.OddMaps.projCode_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_nonneg

#check TopComb.OddMaps.projCode_le_pi_div_two
/-- info: 'TopComb.OddMaps.projCode_le_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_le_pi_div_two

#check TopComb.OddMaps.le_projCode_of_lifted_code
/-- info: 'TopComb.OddMaps.le_projCode_of_lifted_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.le_projCode_of_lifted_code

#check TopComb.OddMaps.exists_lifted_code
/-- info: 'TopComb.OddMaps.exists_lifted_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_lifted_code

#check TopComb.OddMaps.le_packing_of_le_projCode
/-- info: 'TopComb.OddMaps.le_packing_of_le_projCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.le_packing_of_le_projCode

#check TopComb.OddMaps.le_projCode_of_le_packing
/-- info: 'TopComb.OddMaps.le_projCode_of_le_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.le_projCode_of_le_packing

#check TopComb.OddMaps.exists_finset_weights
/-- info: 'TopComb.OddMaps.exists_finset_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_finset_weights

#check TopComb.OddMaps.exists_signed_balance
/-- info: 'TopComb.OddMaps.exists_signed_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_signed_balance

#check TopComb.OddMaps.exists_indexed_balanced_of_code
/-- info: 'TopComb.OddMaps.exists_indexed_balanced_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_indexed_balanced_of_code

#check TopComb.OddMaps.exists_balanced_of_code
/-- info: 'TopComb.OddMaps.exists_balanced_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_balanced_of_code

#check TopComb.OddMaps.exists_balanced_of_code_antipodal_free
/-- info: 'TopComb.OddMaps.exists_balanced_of_code_antipodal_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_balanced_of_code_antipodal_free

#check TopComb.OddMaps.exists_balanced
/-- info: 'TopComb.OddMaps.exists_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_balanced

#check TopComb.OddMaps.exists_indexed_balanced
/-- info: 'TopComb.OddMaps.exists_indexed_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_indexed_balanced

#check TopComb.OddMaps.exists_tuple_of_mem_convexHull
/-- info: 'TopComb.OddMaps.exists_tuple_of_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_tuple_of_mem_convexHull

#check TopComb.OddMaps.caraNum_nonneg
/-- info: 'TopComb.OddMaps.caraNum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_nonneg

#check TopComb.OddMaps.caraNum_le_pi
/-- info: 'TopComb.OddMaps.caraNum_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_le_pi

#check TopComb.OddMaps.caraNum_le_of_code
/-- info: 'TopComb.OddMaps.caraNum_le_of_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_le_of_code

#check TopComb.OddMaps.caraProperty_caraNum
/-- info: 'TopComb.OddMaps.caraProperty_caraNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraProperty_caraNum

#check TopComb.OddMaps.exists_at_caraNum
/-- info: 'TopComb.OddMaps.exists_at_caraNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_at_caraNum

#check TopComb.OddMaps.antipodal_pair_of_distance_balance
/-- info: 'TopComb.OddMaps.antipodal_pair_of_distance_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.antipodal_pair_of_distance_balance

#check TopComb.OddMaps.icosahedronLines_inner
/-- info: 'TopComb.OddMaps.icosahedronLines_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.icosahedronLines_inner

#check TopComb.OddMaps.icosahedronLines_separation
/-- info: 'TopComb.OddMaps.icosahedronLines_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.icosahedronLines_separation

#check TopComb.OddMaps.icosahedron_projCode
/-- info: 'TopComb.OddMaps.icosahedron_projCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.icosahedron_projCode

#check TopComb.OddMaps.affineExtension
/-- info: 'TopComb.OddMaps.affineExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.affineExtension

#check TopComb.OddMaps.affineExtension_odd
/-- info: 'TopComb.OddMaps.affineExtension_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.affineExtension_odd

#check TopComb.OddMaps.rips_indexLE_of_positive
/-- info: 'TopComb.OddMaps.rips_indexLE_of_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.rips_indexLE_of_positive

#check TopComb.OddMaps.arccos_le_projCode_of_intVectors
/-- info: 'TopComb.OddMaps.arccos_le_projCode_of_intVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.arccos_le_projCode_of_intVectors

#check TopComb.OddMaps.arccos_le_projCode_cube
/-- info: 'TopComb.OddMaps.arccos_le_projCode_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.arccos_le_projCode_cube

#check TopComb.OddMaps.lattice_count
/-- info: 'TopComb.OddMaps.lattice_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.lattice_count

#check TopComb.OddMaps.arccos_le_projCode_lattice
/-- info: 'TopComb.OddMaps.arccos_le_projCode_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.arccos_le_projCode_lattice

#check TopComb.OddMaps.le_arccos_one_sub
/-- info: 'TopComb.OddMaps.le_arccos_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.le_arccos_one_sub

#check TopComb.OddMaps.caraNum_le_caraNum_succ
/-- info: 'TopComb.OddMaps.caraNum_le_caraNum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_le_caraNum_succ

#check TopComb.OddMaps.projCode_circle
/-- info: 'TopComb.OddMaps.projCode_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_circle

#check TopComb.OddMaps.projCode_mono_dim
/-- info: 'TopComb.OddMaps.projCode_mono_dim'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_mono_dim

#check TopComb.OddMaps.pi_div_le_projCode
/-- info: 'TopComb.OddMaps.pi_div_le_projCode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.pi_div_le_projCode

#check TopComb.OddMaps.projCode_pos
/-- info: 'TopComb.OddMaps.projCode_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_pos

#check TopComb.OddMaps.projCode_zero_dim
/-- info: 'TopComb.OddMaps.projCode_zero_dim'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.projCode_zero_dim

#check TopComb.OddMaps.exists_code_orthogonal_append
/-- info: 'TopComb.OddMaps.exists_code_orthogonal_append'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_code_orthogonal_append

#check TopComb.OddMaps.exists_blockSimplex_code
/-- info: 'TopComb.OddMaps.exists_blockSimplex_code'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.exists_blockSimplex_code

#check TopComb.OddMaps.arccos_inv_le_projCode
/-- info: 'TopComb.OddMaps.arccos_inv_le_projCode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.arccos_inv_le_projCode

#check TopComb.OddMaps.caraNum_le_cnk
/-- info: 'TopComb.OddMaps.caraNum_le_cnk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_le_cnk

#check TopComb.OddMaps.caraNum_circle_odd_le
/-- info: 'TopComb.OddMaps.caraNum_circle_odd_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OddMaps.caraNum_circle_odd_le
