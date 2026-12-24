module

import TopComb.KTheory.HopfInvariantOne.Main

/-! # Axiom audit of the library: Hopf invariant one

Prints the statements of the modules `TopComb.KTheory.HopfInvariantOne` and checks that each depends
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HopfInvariantOne.lean`.

The main results are `TopComb.KTheory.cohomologyCup_self_eq_zero_of_sphereMappingCone` and
`TopComb.KTheory.eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero`: for a map `S^{2q-1} → S^q`,
`q > 0` even, whose mapping cone has a class in `H^q(-; ℤ/2)` with nonzero square, `q` is `2`, `4`
or `8`. -/

#check TopComb.KTheory.exists_homotopy_of_homogeneous
/-- info: 'TopComb.KTheory.exists_homotopy_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_homotopy_of_homogeneous

#check TopComb.KTheory.exists_pinch_homotopy
/-- info: 'TopComb.KTheory.exists_pinch_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_pinch_homotopy

#check TopComb.KTheory.exists_pinch_homotopies
/-- info: 'TopComb.KTheory.exists_pinch_homotopies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_pinch_homotopies

#check TopComb.KTheory.exists_expansion
/-- info: 'TopComb.KTheory.exists_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_expansion

#check TopComb.KTheory.exists_diagonal_homotopy
/-- info: 'TopComb.KTheory.exists_diagonal_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_diagonal_homotopy

#check TopComb.KTheory.TwoCellSpace
/-- info: 'TopComb.KTheory.TwoCellSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace

#check TopComb.KTheory.TwoCellSpace.polar
/-- info: 'TopComb.KTheory.TwoCellSpace.polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.polar

#check TopComb.KTheory.TwoCellSpace.coe_polar
/-- info: 'TopComb.KTheory.TwoCellSpace.coe_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.coe_polar

#check TopComb.KTheory.TwoCellSpace.norm_polar
/-- info: 'TopComb.KTheory.TwoCellSpace.norm_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.norm_polar

#check TopComb.KTheory.TwoCellSpace.exists_polar_eq
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_polar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_polar_eq

#check TopComb.KTheory.TwoCellSpace.polar_eq_iff
/-- info: 'TopComb.KTheory.TwoCellSpace.polar_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.polar_eq_iff

#check TopComb.KTheory.TwoCellSpace.cell_polar_one
/-- info: 'TopComb.KTheory.TwoCellSpace.cell_polar_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.cell_polar_one

#check TopComb.KTheory.TwoCellSpace.base_or_polar
/-- info: 'TopComb.KTheory.TwoCellSpace.base_or_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.base_or_polar

#check TopComb.KTheory.TwoCellSpace.exists_desc
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_desc

#check TopComb.KTheory.TwoCellSpace.exists_collapse
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_collapse

#check TopComb.KTheory.TwoCellSpace.exists_of_sphere
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_of_sphere

#check TopComb.KTheory.exists_sphere_pinch
/-- info: 'TopComb.KTheory.exists_sphere_pinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_sphere_pinch

#check TopComb.KTheory.TwoCellSpace.innerTime
/-- info: 'TopComb.KTheory.TwoCellSpace.innerTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.innerTime

#check TopComb.KTheory.TwoCellSpace.outerTime
/-- info: 'TopComb.KTheory.TwoCellSpace.outerTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.outerTime

#check TopComb.KTheory.TwoCellSpace.continuous_innerTime
/-- info: 'TopComb.KTheory.TwoCellSpace.continuous_innerTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.continuous_innerTime

#check TopComb.KTheory.TwoCellSpace.continuous_outerTime
/-- info: 'TopComb.KTheory.TwoCellSpace.continuous_outerTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.continuous_outerTime

#check TopComb.KTheory.TwoCellSpace.innerTime_of_le
/-- info: 'TopComb.KTheory.TwoCellSpace.innerTime_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.innerTime_of_le

#check TopComb.KTheory.TwoCellSpace.innerTime_of_ge
/-- info: 'TopComb.KTheory.TwoCellSpace.innerTime_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.innerTime_of_ge

#check TopComb.KTheory.TwoCellSpace.outerTime_of_ge
/-- info: 'TopComb.KTheory.TwoCellSpace.outerTime_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.outerTime_of_ge

#check TopComb.KTheory.TwoCellSpace.outerTime_of_le
/-- info: 'TopComb.KTheory.TwoCellSpace.outerTime_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.outerTime_of_le

#check TopComb.KTheory.TwoCellSpace.exists_pushSelfMap
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_pushSelfMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_pushSelfMap

#check TopComb.KTheory.TwoCellSpace.Diagonal
/-- info: 'TopComb.KTheory.TwoCellSpace.Diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.Diagonal

#check TopComb.KTheory.TwoCellSpace.exists_diagonal
/-- info: 'TopComb.KTheory.TwoCellSpace.exists_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.exists_diagonal

#check TopComb.KTheory.pull_sphereBottK_of_map_infty
/-- info: 'TopComb.KTheory.pull_sphereBottK_of_map_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.pull_sphereBottK_of_map_infty

#check TopComb.KTheory.TwoCellSpace.sq_eq_pull
/-- info: 'TopComb.KTheory.TwoCellSpace.sq_eq_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.sq_eq_pull

#check TopComb.KTheory.finrank_eq_of_sq_eq
/-- info: 'TopComb.KTheory.finrank_eq_of_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.finrank_eq_of_sq_eq

#check TopComb.KTheory.TwoCellSpace.even_onePointDegree
/-- info: 'TopComb.KTheory.TwoCellSpace.even_onePointDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.even_onePointDegree

#check TopComb.cohomologyMap_sphere_eq_selfMapDegree_smul
/-- info: 'TopComb.cohomologyMap_sphere_eq_selfMapDegree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_sphere_eq_selfMapDegree_smul

#check TopComb.cohomologyMap_eq_smul_of_semiconj
/-- info: 'TopComb.cohomologyMap_eq_smul_of_semiconj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_eq_smul_of_semiconj

#check TopComb.cohomologyMap_eq_selfMapDegree_smul
/-- info: 'TopComb.cohomologyMap_eq_selfMapDegree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_eq_selfMapDegree_smul

#check TopComb.cohomologyMap_eq_onePointDegree_smul
/-- info: 'TopComb.cohomologyMap_eq_onePointDegree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_eq_onePointDegree_smul

#check TopComb.bijective_singularCohomologyMap_of_isOpenEmbedding
/-- info: 'TopComb.bijective_singularCohomologyMap_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_singularCohomologyMap_of_isOpenEmbedding

#check TopComb.KTheory.TwoCellSpace.Diagonal.exists_isOpen_nullhomotopic
/-- info: 'TopComb.KTheory.TwoCellSpace.Diagonal.exists_isOpen_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.Diagonal.exists_isOpen_nullhomotopic

#check TopComb.KTheory.TwoCellSpace.Diagonal.exists_cup_eq
/-- info: 'TopComb.KTheory.TwoCellSpace.Diagonal.exists_cup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.Diagonal.exists_cup_eq

#check TopComb.KTheory.TwoCellSpace.isOpenEmbedding_cell
/-- info: 'TopComb.KTheory.TwoCellSpace.isOpenEmbedding_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.isOpenEmbedding_cell

#check TopComb.KTheory.TwoCellSpace.collar
/-- info: 'TopComb.KTheory.TwoCellSpace.collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.collar

#check TopComb.KTheory.TwoCellSpace.isOpen_collar
/-- info: 'TopComb.KTheory.TwoCellSpace.isOpen_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.isOpen_collar

#check TopComb.KTheory.TwoCellSpace.base_mem_collar
/-- info: 'TopComb.KTheory.TwoCellSpace.base_mem_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.base_mem_collar

#check TopComb.KTheory.TwoCellSpace.subsingleton_cohomology_collar
/-- info: 'TopComb.KTheory.TwoCellSpace.subsingleton_cohomology_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.subsingleton_cohomology_collar

#check TopComb.KTheory.TwoCellSpace.cohomologyMap_base_surjective
/-- info: 'TopComb.KTheory.TwoCellSpace.cohomologyMap_base_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.cohomologyMap_base_surjective

#check TopComb.KTheory.TwoCellSpace.cohomologyCup_eq_zero
/-- info: 'TopComb.KTheory.TwoCellSpace.cohomologyCup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.TwoCellSpace.cohomologyCup_eq_zero

#check TopComb.KTheory.cohomologyCup_eq_zero_of_attach
/-- info: 'TopComb.KTheory.cohomologyCup_eq_zero_of_attach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cohomologyCup_eq_zero_of_attach

#check TopComb.KTheory.coneBase
/-- info: 'TopComb.KTheory.coneBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneBase

#check TopComb.KTheory.coneCell
/-- info: 'TopComb.KTheory.coneCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneCell

#check TopComb.KTheory.coneBase_injective
/-- info: 'TopComb.KTheory.coneBase_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneBase_injective

#check TopComb.KTheory.coneCell_coe
/-- info: 'TopComb.KTheory.coneCell_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneCell_coe

#check TopComb.KTheory.coneCell_injective
/-- info: 'TopComb.KTheory.coneCell_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneCell_injective

#check TopComb.KTheory.coneCell_ne_coneBase
/-- info: 'TopComb.KTheory.coneCell_ne_coneBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneCell_ne_coneBase

#check TopComb.KTheory.exists_coneBase_or_coneCell
/-- info: 'TopComb.KTheory.exists_coneBase_or_coneCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_coneBase_or_coneCell

#check TopComb.KTheory.compactSpace_sphereMappingCone
/-- info: 'TopComb.KTheory.compactSpace_sphereMappingCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.compactSpace_sphereMappingCone

#check TopComb.KTheory.isClosedEmbedding_coneBase
/-- info: 'TopComb.KTheory.isClosedEmbedding_coneBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.isClosedEmbedding_coneBase

#check TopComb.KTheory.coneBase_comp_nullhomotopic
/-- info: 'TopComb.KTheory.coneBase_comp_nullhomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.coneBase_comp_nullhomotopic

#check TopComb.KTheory.cohomologyMap_coneBase_surjective
/-- info: 'TopComb.KTheory.cohomologyMap_coneBase_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cohomologyMap_coneBase_surjective

#check TopComb.KTheory.cohomologyCup_self_eq_zero_of_sphereMappingCone
/-- info: 'TopComb.KTheory.cohomologyCup_self_eq_zero_of_sphereMappingCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.cohomologyCup_self_eq_zero_of_sphereMappingCone

#check TopComb.KTheory.eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero
/-- info: 'TopComb.KTheory.eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero

#check TopComb.KTheory.exists_cone_cup_self_eq_zero
/-- info: 'TopComb.KTheory.exists_cone_cup_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.KTheory.exists_cone_cup_self_eq_zero
