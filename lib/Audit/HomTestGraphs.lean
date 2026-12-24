import TopComb.Index.HomOddCycle

/-! # Axiom audit of the mod-2 transfer and of Stiefel–Whitney test graphs

Prints the main results of `Cohomology/DoubleCover/Transfer.lean`, `Index/HomSpace.lean`,
`Index/HomologyTests.lean`, `Index/HomTestGraphs.lean` and `Index/HomOddCycle.lean` and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean -DwarningAsError=true Audit/HomTestGraphs.lean`. -/

#check TopComb.Height.DoubleCover.transfer
/--
info: 'TopComb.Height.DoubleCover.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer

#check TopComb.Height.DoubleCover.transfer_pull
/--
info: 'TopComb.Height.DoubleCover.transfer_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_pull

#check TopComb.Height.DoubleCover.transfer_natural
/--
info: 'TopComb.Height.DoubleCover.transfer_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.transfer_natural

#check TopComb.Height.DoubleCover.exists_transfer_eq
/--
info: 'TopComb.Height.DoubleCover.exists_transfer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.exists_transfer_eq

#check TopComb.Height.DoubleCover.power_w₁_eq_zero_of_homotopic_factor
/--
info: 'TopComb.Height.DoubleCover.power_w₁_eq_zero_of_homotopic_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.power_w₁_eq_zero_of_homotopic_factor

#check TopComb.Height.DoubleCover.exists_label_of_w₁_eq_zero
/--
info: 'TopComb.Height.DoubleCover.exists_label_of_w₁_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.exists_label_of_w₁_eq_zero

#check TopComb.Height.DoubleCover.w₁_ne_zero_of_joined
/--
info: 'TopComb.Height.DoubleCover.w₁_ne_zero_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.DoubleCover.w₁_ne_zero_of_joined

#check TopComb.HomComplex.homSet_eq_homRelSet
/--
info: 'TopComb.HomComplex.homSet_eq_homRelSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homSet_eq_homRelSet

#check TopComb.HomComplex.HomSp.nonempty_iff
/--
info: 'TopComb.HomComplex.HomSp.nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_iff

#check TopComb.HomComplex.HomSp.comap
/--
info: 'TopComb.HomComplex.HomSp.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.comap

#check TopComb.HomComplex.HomSp.map
/--
info: 'TopComb.HomComplex.HomSp.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map

#check TopComb.HomComplex.HomSp.homotopic_of_joined
/--
info: 'TopComb.HomComplex.HomSp.homotopic_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.homotopic_of_joined

#check TopComb.HomComplex.HomInv.neg_one_smul_ne
/--
info: 'TopComb.HomComplex.HomInv.neg_one_smul_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.neg_one_smul_ne

#check TopComb.HomComplex.HomInv.mapEquivariant
/--
info: 'TopComb.HomComplex.HomInv.mapEquivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.mapEquivariant

#check TopComb.HomComplex.HomInv.comapEquivariant
/--
info: 'TopComb.HomComplex.HomInv.comapEquivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.comapEquivariant

#check TopComb.HomComplex.HomInv.ht_le_of_relHom
/--
info: 'TopComb.HomComplex.HomInv.ht_le_of_relHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.ht_le_of_relHom

#check TopComb.HomComplex.HomInv.ht_le_of_relHom_left
/--
info: 'TopComb.HomComplex.HomInv.ht_le_of_relHom_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.ht_le_of_relHom_left

#check TopComb.HomComplex.HomK.ht_homInv
/--
info: 'TopComb.HomComplex.HomK.ht_homInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomK.ht_homInv

#check TopComb.HomComplex.HomInv.indexLE_top_completeGraph
/--
info: 'TopComb.HomComplex.HomInv.indexLE_top_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.indexLE_top_completeGraph

#check TopComb.HomComplex.HomInv.connGE_top_completeGraph
/--
info: 'TopComb.HomComplex.HomInv.connGE_top_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.connGE_top_completeGraph

#check TopComb.HomComplex.HomInv.ht_top_completeGraph
/--
info: 'TopComb.HomComplex.HomInv.ht_top_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomInv.ht_top_completeGraph

#check TopComb.Z2.w₁Power
/--
info: 'TopComb.Z2.w₁Power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.w₁Power

#check TopComb.Z2.w₁Power_ne_zero_iff
/--
info: 'TopComb.Z2.w₁Power_ne_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.w₁Power_ne_zero_iff

#check TopComb.Z2.w₁Power_eq_zero_iff
/--
info: 'TopComb.Z2.w₁Power_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.w₁Power_eq_zero_iff

#check TopComb.Z2.HeightGE.succ_of_homotopic_invariant
/--
info: 'TopComb.Z2.HeightGE.succ_of_homotopic_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.HeightGE.succ_of_homotopic_invariant

#check TopComb.Z2.ht_add_one_le_of_homotopic_invariant
/--
info: 'TopComb.Z2.ht_add_one_le_of_homotopic_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.ht_add_one_le_of_homotopic_invariant

#check TopComb.Z2.subsingleton_reducedCohomology_succ_iff
/--
info: 'TopComb.Z2.subsingleton_reducedCohomology_succ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.subsingleton_reducedCohomology_succ_iff

#check TopComb.Z2.nontrivial_reducedCohomology_of_ht_eq
/--
info: 'TopComb.Z2.nontrivial_reducedCohomology_of_ht_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.nontrivial_reducedCohomology_of_ht_eq

#check TopComb.Z2.not_isZero_reducedHomology_of_ht_eq
/--
info: 'TopComb.Z2.not_isZero_reducedHomology_of_ht_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.not_isZero_reducedHomology_of_ht_eq

#check TopComb.Z2.heightGE_of_isZero_reducedHomology
/--
info: 'TopComb.Z2.heightGE_of_isZero_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.heightGE_of_isZero_reducedHomology

#check TopComb.HomComplex.isEmpty_relHom_of_heightGE
/--
info: 'TopComb.HomComplex.isEmpty_relHom_of_heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isEmpty_relHom_of_heightGE

#check TopComb.HomComplex.lt_chromaticNumber_of_heightGE
/--
info: 'TopComb.HomComplex.lt_chromaticNumber_of_heightGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.lt_chromaticNumber_of_heightGE

#check TopComb.HomComplex.isStiefelWhitneyTestGraphAt_iff
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraphAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraphAt_iff

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_iff
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_iff

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.ht_add_le_chromaticNumber
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.ht_add_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.ht_add_le_chromaticNumber

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.isHomotopyTestGraph
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.isHomotopyTestGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.isHomotopyTestGraph

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.sandwich
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.sandwich' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.sandwich

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_top
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_top

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_of_bipartite
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_of_bipartite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_of_bipartite

#check TopComb.HomComplex.exists_invariant_homotopic
/--
info: 'TopComb.HomComplex.exists_invariant_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_invariant_homotopic

#check TopComb.HomComplex.ht_add_one_le_of_fixed
/--
info: 'TopComb.HomComplex.ht_add_one_le_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.ht_add_one_le_of_fixed

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_of_fixed
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_of_fixed

#check TopComb.HomComplex.ht_oddCycle_add_one_le
/--
info: 'TopComb.HomComplex.ht_oddCycle_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.ht_oddCycle_add_one_le

#check TopComb.HomComplex.ht_oddCycle_completeGraph
/--
info: 'TopComb.HomComplex.ht_oddCycle_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.ht_oddCycle_completeGraph

#check TopComb.HomComplex.w₁Power_oddCycle_completeGraph
/--
info: 'TopComb.HomComplex.w₁Power_oddCycle_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.w₁Power_oddCycle_completeGraph

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_oddCycle
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_oddCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_oddCycle

#check TopComb.HomComplex.oddCycle_add_three_le_chromaticNumber
/--
info: 'TopComb.HomComplex.oddCycle_add_three_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.oddCycle_add_three_le_chromaticNumber

#check TopComb.HomComplex.oddCycle_add_four_le_chromaticNumber
/--
info: 'TopComb.HomComplex.oddCycle_add_four_le_chromaticNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.oddCycle_add_four_le_chromaticNumber

#check TopComb.HomComplex.isStiefelWhitneyTestGraph_evenCycle
/--
info: 'TopComb.HomComplex.isStiefelWhitneyTestGraph_evenCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isStiefelWhitneyTestGraph_evenCycle
