module

import TopComb.ComplexPolytopes.Overview

/-! # Axiom audit of the library: regular complex polytopes

Prints the statements of `TopComb/ComplexPolytopes` (the definition and the case of dimension two,
graded families of affine subspaces, partial transversals, generalized cubes and cross polytopes,
complexifications of convex polytopes, the great dodecahedron) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/ComplexPolytopes.lean`. -/

#check @TopComb.ComplexPolytopes.reachable_hasse_of_le
/--
info: 'TopComb.ComplexPolytopes.reachable_hasse_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.reachable_hasse_of_le

#check @TopComb.ComplexPolytopes.isConnBelow_one_orderComplex_iff
/--
info: 'TopComb.ComplexPolytopes.isConnBelow_one_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isConnBelow_one_orderComplex_iff

#check @TopComb.ComplexPolytopes.affineRank_bot
/--
info: 'TopComb.ComplexPolytopes.affineRank_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineRank_bot

#check @TopComb.ComplexPolytopes.affineRank_of_ne_bot
/--
info: 'TopComb.ComplexPolytopes.affineRank_of_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineRank_of_ne_bot

#check @TopComb.ComplexPolytopes.affineRank_top
/--
info: 'TopComb.ComplexPolytopes.affineRank_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineRank_top

#check @TopComb.ComplexPolytopes.affineRank_strictMono
/--
info: 'TopComb.ComplexPolytopes.affineRank_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineRank_strictMono

#check @TopComb.ComplexPolytopes.affineRank_mem_Icc
/--
info: 'TopComb.ComplexPolytopes.affineRank_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineRank_mem_Icc

#check @TopComb.ComplexPolytopes.injOn_affineRank
/--
info: 'TopComb.ComplexPolytopes.injOn_affineRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.injOn_affineRank

#check @TopComb.ComplexPolytopes.card_le_finrank
/--
info: 'TopComb.ComplexPolytopes.card_le_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.card_le_finrank

#check @TopComb.ComplexPolytopes.IsComplexPolytope.finite_properFace
/--
info: 'TopComb.ComplexPolytopes.IsComplexPolytope.finite_properFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.IsComplexPolytope.finite_properFace

#check @TopComb.ComplexPolytopes.IsComplexPolytope.exists_between
/--
info: 'TopComb.ComplexPolytopes.IsComplexPolytope.exists_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.IsComplexPolytope.exists_between

#check @TopComb.ComplexPolytopes.IsComplexPolytope.exists_affineRank_eq
/--
info: 'TopComb.ComplexPolytopes.IsComplexPolytope.exists_affineRank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.IsComplexPolytope.exists_affineRank_eq

#check @TopComb.ComplexPolytopes.IsComplexPolytope.isPure_flagComplex
/--
info: 'TopComb.ComplexPolytopes.IsComplexPolytope.isPure_flagComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.IsComplexPolytope.isPure_flagComplex

#check @TopComb.ComplexPolytopes.IsComplexPolytope.isHomotopyCohenMacaulay_of_finrank_le_two
/--
info: 'TopComb.ComplexPolytopes.IsComplexPolytope.isHomotopyCohenMacaulay_of_finrank_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.IsComplexPolytope.isHomotopyCohenMacaulay_of_finrank_le_two

#check @TopComb.ComplexPolytopes.connected_hasse_of_isConnBelowDim
/--
info: 'TopComb.ComplexPolytopes.connected_hasse_of_isConnBelowDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.connected_hasse_of_isConnBelowDim

#check @TopComb.ComplexPolytopes.map_eq_of_forall_mem_iff
/--
info: 'TopComb.ComplexPolytopes.map_eq_of_forall_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.map_eq_of_forall_mem_iff

#check @TopComb.ComplexPolytopes.GradedFamily.mem_faces
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.mem_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.mem_faces

#check @TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq

#check @TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq_of_le
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.exists_rank_eq_of_le

#check @TopComb.ComplexPolytopes.GradedFamily.exists_lt_lt
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.exists_lt_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.exists_lt_lt

#check @TopComb.ComplexPolytopes.GradedFamily.le_of_rank_le
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.le_of_rank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.le_of_rank_le

#check @TopComb.ComplexPolytopes.GradedFamily.exists_mem_rank_eq
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.exists_mem_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.exists_mem_rank_eq

#check @TopComb.ComplexPolytopes.GradedFamily.affineRank_apply
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.affineRank_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.affineRank_apply

#check @TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope

#check @TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope_of_isHomotopyCohenMacaulay
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope_of_isHomotopyCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope_of_isHomotopyCohenMacaulay

#check @TopComb.ComplexPolytopes.GradedFamily.isHomotopyCohenMacaulay_flagComplex_iff
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isHomotopyCohenMacaulay_flagComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isHomotopyCohenMacaulay_flagComplex_iff

#check @TopComb.ComplexPolytopes.GradedFamily.isCohenMacaulay_flagComplex_iff
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isCohenMacaulay_flagComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isCohenMacaulay_flagComplex_iff

#check @TopComb.ComplexPolytopes.GradedFamily.exists_isMaxChain_of_isFlag
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.exists_isMaxChain_of_isFlag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.exists_isMaxChain_of_isFlag

#check @TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope

#check @TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope_of_base
/--
info: 'TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope_of_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope_of_base

#check @TopComb.ComplexPolytopes.Level.le_iff
/--
info: 'TopComb.ComplexPolytopes.Level.le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Level.le_iff

#check @TopComb.ComplexPolytopes.Level.lt_iff
/--
info: 'TopComb.ComplexPolytopes.Level.lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Level.lt_iff

#check @TopComb.ComplexPolytopes.Level.le_or_le_iff
/--
info: 'TopComb.ComplexPolytopes.Level.le_or_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Level.le_or_le_iff

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_of_card_le_one
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_of_card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_of_card_le_one

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_level
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_level

#check @TopComb.ComplexPolytopes.Transversal.coe_bot
/--
info: 'TopComb.ComplexPolytopes.Transversal.coe_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.coe_bot

#check @TopComb.ComplexPolytopes.Transversal.injOn_fst
/--
info: 'TopComb.ComplexPolytopes.Transversal.injOn_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.injOn_fst

#check @TopComb.ComplexPolytopes.Transversal.card_le
/--
info: 'TopComb.ComplexPolytopes.Transversal.card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.card_le

#check @TopComb.ComplexPolytopes.Transversal.lt_insertPair
/--
info: 'TopComb.ComplexPolytopes.Transversal.lt_insertPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.lt_insertPair

#check @TopComb.ComplexPolytopes.Transversal.card_insertPair
/--
info: 'TopComb.ComplexPolytopes.Transversal.card_insertPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.card_insertPair

#check @TopComb.ComplexPolytopes.Transversal.insertPair_ne
/--
info: 'TopComb.ComplexPolytopes.Transversal.insertPair_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.insertPair_ne

#check @TopComb.ComplexPolytopes.Transversal.rank_coe
/--
info: 'TopComb.ComplexPolytopes.Transversal.rank_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.rank_coe

#check @TopComb.ComplexPolytopes.Transversal.rank_top
/--
info: 'TopComb.ComplexPolytopes.Transversal.rank_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.rank_top

#check @TopComb.ComplexPolytopes.Transversal.rank_strictMono
/--
info: 'TopComb.ComplexPolytopes.Transversal.rank_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.rank_strictMono

#check @TopComb.ComplexPolytopes.Transversal.exists_two
/--
info: 'TopComb.ComplexPolytopes.Transversal.exists_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.Transversal.exists_two

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal_dual
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_transversal_dual

#check @TopComb.ComplexPolytopes.norm_root
/--
info: 'TopComb.ComplexPolytopes.norm_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.norm_root

#check @TopComb.ComplexPolytopes.root_ne_zero
/--
info: 'TopComb.ComplexPolytopes.root_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.root_ne_zero

#check @TopComb.ComplexPolytopes.root_add
/--
info: 'TopComb.ComplexPolytopes.root_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.root_add

#check @TopComb.ComplexPolytopes.root_neg_mul_self
/--
info: 'TopComb.ComplexPolytopes.root_neg_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.root_neg_mul_self

#check @TopComb.ComplexPolytopes.root_injective
/--
info: 'TopComb.ComplexPolytopes.root_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.root_injective

#check @TopComb.ComplexPolytopes.monomialIsometry_apply
/--
info: 'TopComb.ComplexPolytopes.monomialIsometry_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.monomialIsometry_apply

#check @TopComb.ComplexPolytopes.isChain_standardChain
/--
info: 'TopComb.ComplexPolytopes.isChain_standardChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isChain_standardChain

#check @TopComb.ComplexPolytopes.mem_cubeFace
/--
info: 'TopComb.ComplexPolytopes.mem_cubeFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.mem_cubeFace

#check @TopComb.ComplexPolytopes.cubeCenter_mem
/--
info: 'TopComb.ComplexPolytopes.cubeCenter_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.cubeCenter_mem

#check @TopComb.ComplexPolytopes.cubeFace_le_iff
/--
info: 'TopComb.ComplexPolytopes.cubeFace_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.cubeFace_le_iff

#check @TopComb.ComplexPolytopes.cubeFun_le_iff
/--
info: 'TopComb.ComplexPolytopes.cubeFun_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.cubeFun_le_iff

#check @TopComb.ComplexPolytopes.mem_crossFace
/--
info: 'TopComb.ComplexPolytopes.mem_crossFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.mem_crossFace

#check @TopComb.ComplexPolytopes.crossVertex_apply
/--
info: 'TopComb.ComplexPolytopes.crossVertex_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.crossVertex_apply

#check @TopComb.ComplexPolytopes.crossVertex_mem_crossFace_iff
/--
info: 'TopComb.ComplexPolytopes.crossVertex_mem_crossFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.crossVertex_mem_crossFace_iff

#check @TopComb.ComplexPolytopes.crossFace_mono
/--
info: 'TopComb.ComplexPolytopes.crossFace_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.crossFace_mono

#check @TopComb.ComplexPolytopes.crossFace_eq_affineSpan
/--
info: 'TopComb.ComplexPolytopes.crossFace_eq_affineSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.crossFace_eq_affineSpan

#check @TopComb.ComplexPolytopes.faces_crossFamily
/--
info: 'TopComb.ComplexPolytopes.faces_crossFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.faces_crossFamily

#check @TopComb.ComplexPolytopes.faces_cubeFamily
/--
info: 'TopComb.ComplexPolytopes.faces_cubeFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.faces_cubeFamily

#check @TopComb.ComplexPolytopes.monomialIsometry_mem_cubeFace_iff
/--
info: 'TopComb.ComplexPolytopes.monomialIsometry_mem_cubeFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.monomialIsometry_mem_cubeFace_iff

#check @TopComb.ComplexPolytopes.monomialIsometry_mem_crossFace_iff
/--
info: 'TopComb.ComplexPolytopes.monomialIsometry_mem_crossFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.monomialIsometry_mem_crossFace_iff

#check @TopComb.ComplexPolytopes.exists_subset_image_standardChain
/--
info: 'TopComb.ComplexPolytopes.exists_subset_image_standardChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.exists_subset_image_standardChain

#check @TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCrossPolytope
/--
info: 'TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCrossPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCrossPolytope

#check @TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCube
/--
info: 'TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCube

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCrossPolytope
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCrossPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCrossPolytope

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCube
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCube

#check @TopComb.ComplexPolytopes.rePart_ofReIm
/--
info: 'TopComb.ComplexPolytopes.rePart_ofReIm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.rePart_ofReIm

#check @TopComb.ComplexPolytopes.imPart_ofReIm
/--
info: 'TopComb.ComplexPolytopes.imPart_ofReIm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.imPart_ofReIm

#check @TopComb.ComplexPolytopes.ext_reIm
/--
info: 'TopComb.ComplexPolytopes.ext_reIm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.ext_reIm

#check @TopComb.ComplexPolytopes.rePart_add
/--
info: 'TopComb.ComplexPolytopes.rePart_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.rePart_add

#check @TopComb.ComplexPolytopes.imPart_add
/--
info: 'TopComb.ComplexPolytopes.imPart_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.imPart_add

#check @TopComb.ComplexPolytopes.rePart_sub
/--
info: 'TopComb.ComplexPolytopes.rePart_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.rePart_sub

#check @TopComb.ComplexPolytopes.imPart_sub
/--
info: 'TopComb.ComplexPolytopes.imPart_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.imPart_sub

#check @TopComb.ComplexPolytopes.rePart_smul
/--
info: 'TopComb.ComplexPolytopes.rePart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.rePart_smul

#check @TopComb.ComplexPolytopes.imPart_smul
/--
info: 'TopComb.ComplexPolytopes.imPart_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.imPart_smul

#check @TopComb.ComplexPolytopes.norm_sq_eq
/--
info: 'TopComb.ComplexPolytopes.norm_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.norm_sq_eq

#check @TopComb.ComplexPolytopes.mem_complexify
/--
info: 'TopComb.ComplexPolytopes.mem_complexify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.mem_complexify

#check @TopComb.ComplexPolytopes.ofReIm_mem_complexify_iff
/--
info: 'TopComb.ComplexPolytopes.ofReIm_mem_complexify_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.ofReIm_mem_complexify_iff

#check @TopComb.ComplexPolytopes.complexify_le_iff
/--
info: 'TopComb.ComplexPolytopes.complexify_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.complexify_le_iff

#check @TopComb.ComplexPolytopes.complexify_bot
/--
info: 'TopComb.ComplexPolytopes.complexify_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.complexify_bot

#check @TopComb.ComplexPolytopes.complexify_top
/--
info: 'TopComb.ComplexPolytopes.complexify_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.complexify_top

#check @TopComb.ComplexPolytopes.rePart_complexifyIsometry
/--
info: 'TopComb.ComplexPolytopes.rePart_complexifyIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.rePart_complexifyIsometry

#check @TopComb.ComplexPolytopes.imPart_complexifyIsometry
/--
info: 'TopComb.ComplexPolytopes.imPart_complexifyIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.imPart_complexifyIsometry

#check @TopComb.ComplexPolytopes.mem_complexify_iff_complexifyIsometry_mem
/--
info: 'TopComb.ComplexPolytopes.mem_complexify_iff_complexifyIsometry_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.mem_complexify_iff_complexifyIsometry_mem

#check @TopComb.ComplexPolytopes.mem_of_mem_affineSpan
/--
info: 'TopComb.ComplexPolytopes.mem_of_mem_affineSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.mem_of_mem_affineSpan

#check @TopComb.ComplexPolytopes.affineSpan_le_affineSpan_iff
/--
info: 'TopComb.ComplexPolytopes.affineSpan_le_affineSpan_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.affineSpan_le_affineSpan_iff

#check @TopComb.ComplexPolytopes.nonempty_of_isFullDimensional
/--
info: 'TopComb.ComplexPolytopes.nonempty_of_isFullDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.nonempty_of_isFullDimensional

#check @TopComb.ComplexPolytopes.faceRank_eq_of_isFullDimensional
/--
info: 'TopComb.ComplexPolytopes.faceRank_eq_of_isFullDimensional' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.faceRank_eq_of_isFullDimensional

#check @TopComb.ComplexPolytopes.faces_realFamily
/--
info: 'TopComb.ComplexPolytopes.faces_realFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.faces_realFamily

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_faceLattice
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_faceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_faceLattice

#check @TopComb.ComplexPolytopes.isComplexPolytope_complexification
/--
info: 'TopComb.ComplexPolytopes.isComplexPolytope_complexification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isComplexPolytope_complexification

#check @TopComb.ComplexPolytopes.isFlag_of_isMaxChain
/--
info: 'TopComb.ComplexPolytopes.isFlag_of_isMaxChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isFlag_of_isMaxChain

#check @TopComb.ComplexPolytopes.isRegularComplexPolytope_complexification
/--
info: 'TopComb.ComplexPolytopes.isRegularComplexPolytope_complexification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isRegularComplexPolytope_complexification

#check @TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_complexification
/--
info: 'TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_complexification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_complexification

#check @TopComb.ComplexPolytopes.lt_of_rank_lt
/--
info: 'TopComb.ComplexPolytopes.lt_of_rank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.lt_of_rank_lt

#check @TopComb.ComplexPolytopes.eq_of_rank_eq
/--
info: 'TopComb.ComplexPolytopes.eq_of_rank_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.eq_of_rank_eq

#check @TopComb.ComplexPolytopes.ncard_rankChains_one
/--
info: 'TopComb.ComplexPolytopes.ncard_rankChains_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.ncard_rankChains_one

#check @TopComb.ComplexPolytopes.ncard_rankChains_two
/--
info: 'TopComb.ComplexPolytopes.ncard_rankChains_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.ncard_rankChains_two

#check @TopComb.ComplexPolytopes.ncard_rankChains_three
/--
info: 'TopComb.ComplexPolytopes.ncard_rankChains_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.ncard_rankChains_three

#check @TopComb.ComplexPolytopes.reducedEulerChar_of_three_ranks
/--
info: 'TopComb.ComplexPolytopes.reducedEulerChar_of_three_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.reducedEulerChar_of_three_ranks

#check @TopComb.ComplexPolytopes.GreatDodecahedron.Face.forall_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.Face.forall_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.Face.forall_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.Face.exists_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.Face.exists_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.Face.exists_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.Face.verts_injective
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.Face.verts_injective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.Face.verts_injective

#check @TopComb.ComplexPolytopes.GreatDodecahedron.rank_strictMono
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.rank_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.rank_strictMono

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_two
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_two

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_iterate_nextLayer
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_iterate_nextLayer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_iterate_nextLayer

#check @TopComb.ComplexPolytopes.GreatDodecahedron.connected_hasse
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.connected_hasse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.connected_hasse

#check @TopComb.ComplexPolytopes.GreatDodecahedron.perm_perm
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.perm_perm' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.perm_perm

#check @TopComb.ComplexPolytopes.GreatDodecahedron.act_act
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.act_act' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.act_act

#check @TopComb.ComplexPolytopes.GreatDodecahedron.act_le_pentagon_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.act_le_pentagon_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.act_le_pentagon_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_vertex
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_vertex' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_vertex

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_edge
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_edge

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_pentagon
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_pentagon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_act_pentagon

#check @TopComb.ComplexPolytopes.GreatDodecahedron.not_exists_isLUB
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.not_exists_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.not_exists_isLUB

#check @TopComb.ComplexPolytopes.GreatDodecahedron.Proper.rank_mem
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.Proper.rank_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.Proper.rank_mem

#check @TopComb.ComplexPolytopes.GreatDodecahedron.card_rank
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.card_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.card_rank

#check @TopComb.ComplexPolytopes.GreatDodecahedron.card_pairChain
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.card_pairChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.card_pairChain

#check @TopComb.ComplexPolytopes.GreatDodecahedron.card_tripleChain
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.card_tripleChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.card_tripleChain

#check @TopComb.ComplexPolytopes.GreatDodecahedron.reducedEulerChar_proper
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.reducedEulerChar_proper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.reducedEulerChar_proper

#check @TopComb.ComplexPolytopes.GreatDodecahedron.phi_mul_phi
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.phi_mul_phi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.phi_mul_phi

#check @TopComb.ComplexPolytopes.GreatDodecahedron.value_mulPair
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.value_mulPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.value_mulPair

#check @TopComb.ComplexPolytopes.GreatDodecahedron.value_add
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.value_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.value_add

#check @TopComb.ComplexPolytopes.GreatDodecahedron.value_sub
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.value_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.value_sub

#check @TopComb.ComplexPolytopes.GreatDodecahedron.conj_value
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.conj_value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.conj_value

#check @TopComb.ComplexPolytopes.GreatDodecahedron.inner_point
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.inner_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.inner_point

#check @TopComb.ComplexPolytopes.GreatDodecahedron.value_one
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.value_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.value_one

#check @TopComb.ComplexPolytopes.GreatDodecahedron.value_gram_eq_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.value_gram_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.value_gram_eq_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.mem_span
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.mem_span' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.mem_span

#check @TopComb.ComplexPolytopes.GreatDodecahedron.point_mem_span_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.point_mem_span_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.point_mem_span_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.span_le_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.span_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.span_le_iff

#check @TopComb.ComplexPolytopes.GreatDodecahedron.span_bot
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.span_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.span_bot

#check @TopComb.ComplexPolytopes.GreatDodecahedron.span_top
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.span_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.span_top

#check @TopComb.ComplexPolytopes.GreatDodecahedron.inner_normal
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.inner_normal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.inner_normal

#check @TopComb.ComplexPolytopes.GreatDodecahedron.reflection_point
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.reflection_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.reflection_point

#check @TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_refl
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_refl

#check @TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.trans
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.trans

#check @TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_actIso
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_actIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.isRealized_actIso

#check @TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.symm
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.IsRealized.symm

#check @TopComb.ComplexPolytopes.GreatDodecahedron.rank_actIso
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.rank_actIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.rank_actIso

#check @TopComb.ComplexPolytopes.GreatDodecahedron.exists_isRealized
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.exists_isRealized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.exists_isRealized

#check @TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_sq
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_sq

#check @TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_trichotomy
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_trichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_trichotomy

#check @TopComb.ComplexPolytopes.GreatDodecahedron.two_le_norm_sub
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.two_le_norm_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.two_le_norm_sub

#check @TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_eq_two_iff
/--
info: 'TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_eq_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.GreatDodecahedron.norm_sub_eq_two_iff

#check @TopComb.ComplexPolytopes.isComplexPolytope_greatDodecahedron
/--
info: 'TopComb.ComplexPolytopes.isComplexPolytope_greatDodecahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isComplexPolytope_greatDodecahedron

#check @TopComb.ComplexPolytopes.isRegularComplexPolytope_greatDodecahedron
/--
info: 'TopComb.ComplexPolytopes.isRegularComplexPolytope_greatDodecahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.isRegularComplexPolytope_greatDodecahedron

#check @TopComb.ComplexPolytopes.greatDodecahedron_not_exists_isLUB
/--
info: 'TopComb.ComplexPolytopes.greatDodecahedron_not_exists_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.greatDodecahedron_not_exists_isLUB

#check @TopComb.ComplexPolytopes.zero_le_reducedEulerChar_of_isCohenMacaulay
/--
info: 'TopComb.ComplexPolytopes.zero_le_reducedEulerChar_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.zero_le_reducedEulerChar_of_isCohenMacaulay

#check @TopComb.ComplexPolytopes.not_isCohenMacaulay_greatDodecahedron
/--
info: 'TopComb.ComplexPolytopes.not_isCohenMacaulay_greatDodecahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.not_isCohenMacaulay_greatDodecahedron

#check @TopComb.ComplexPolytopes.not_isHomotopyCohenMacaulay_greatDodecahedron
/--
info: 'TopComb.ComplexPolytopes.not_isHomotopyCohenMacaulay_greatDodecahedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.not_isHomotopyCohenMacaulay_greatDodecahedron

#check @TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_isHomotopyCohenMacaulay
/--
info: 'TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_isHomotopyCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_isHomotopyCohenMacaulay

#check @TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_not_isCohenMacaulay
/--
info: 'TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_not_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexPolytopes.exists_isRegularComplexPolytope_not_isCohenMacaulay
