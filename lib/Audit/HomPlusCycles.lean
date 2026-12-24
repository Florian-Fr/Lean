module

import TopComb.HomPlus.CircularCubes
import TopComb.HomPlus.ColoringsEuler
import TopComb.HomPlus.ColoringsOfCycles
import TopComb.HomPlus.CycleCohomology
import TopComb.HomPlus.CycleJoin
import TopComb.HomPlus.CycleReduced
import TopComb.HomPlus.CycleRetract
import TopComb.HomPlus.DiagonalPairs
import TopComb.HomPlus.FullCohomology
import TopComb.HomPlus.InDegree
import TopComb.HomPlus.ProperCohomology
import TopComb.HomPlus.RelativeMatching
import TopComb.HomPlus.ResidueCocycles
import TopComb.HomPlus.SequenceSplitting

/-!
# Axiom audit for the cohomology of `Hom₊(C_m, K_n)` and `Hom(C_m, K_n)`

The modules `HomPlus/CycleJoin.lean`, `HomPlus/RelativeMatching.lean`, `HomPlus/CycleRetract.lean`,
`HomPlus/CycleCohomology.lean`, `HomPlus/CycleReduced.lean`, `HomPlus/DiagonalPairs.lean`,
`HomPlus/InDegree.lean`, `HomPlus/ProperCohomology.lean`, `HomPlus/ResidueCocycles.lean`,
`HomPlus/SequenceSplitting.lean`, `HomPlus/FullCohomology.lean`, `HomPlus/ColoringsOfCycles.lean`,
`HomPlus/ColoringsEuler.lean` and `HomPlus/CircularCubes.lean`.
-/

#check TopComb.IndCx.Separate
/--
info: 'TopComb.IndCx.Separate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate

#check TopComb.IndCx.Separate.mono
/--
info: 'TopComb.IndCx.Separate.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.mono

#check TopComb.IndCx.Separate.link_indPre
/--
info: 'TopComb.IndCx.Separate.link_indPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.link_indPre

#check TopComb.IndCx.Separate.deletion_indPre
/--
info: 'TopComb.IndCx.Separate.deletion_indPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.deletion_indPre

#check TopComb.IndCx.Separate.collapsible_indPre
/--
info: 'TopComb.IndCx.Separate.collapsible_indPre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.collapsible_indPre

#check TopComb.IndCx.image_shift_subset
/--
info: 'TopComb.IndCx.image_shift_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.image_shift_subset

#check TopComb.IndCx.Separate.path_step
/--
info: 'TopComb.IndCx.Separate.path_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.path_step

#check TopComb.IndCx.Separate.collapsible_path
/--
info: 'TopComb.IndCx.Separate.collapsible_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.collapsible_path

#check TopComb.HasSphereMatching.union_path
/--
info: 'TopComb.HasSphereMatching.union_path' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.union_path

#check TopComb.IndCx.Separate.cycle_step
/--
info: 'TopComb.IndCx.Separate.cycle_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.Separate.cycle_step

#check TopComb.HasSphereMatching.union_cycle_add_four
/--
info: 'TopComb.HasSphereMatching.union_cycle_add_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.union_cycle_add_four

#check TopComb.HasSphereMatching.union_cycle_add_five
/--
info: 'TopComb.HasSphereMatching.union_cycle_add_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.union_cycle_add_five

#check TopComb.HasSphereMatching.union_cycle_add_three
/--
info: 'TopComb.HasSphereMatching.union_cycle_add_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.union_cycle_add_three

#check TopComb.IndCx.disjointCopies
/--
info: 'TopComb.IndCx.disjointCopies' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.disjointCopies

#check TopComb.IndCx.disjointCopies_adj
/--
info: 'TopComb.IndCx.disjointCopies_adj' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.disjointCopies_adj

#check TopComb.IndCx.homPlus_eq_indCx_disjointCopies
/--
info: 'TopComb.IndCx.homPlus_eq_indCx_disjointCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.homPlus_eq_indCx_disjointCopies

#check TopComb.IndCx.separate_disjointCopies
/--
info: 'TopComb.IndCx.separate_disjointCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.separate_disjointCopies

#check TopComb.IndCx.image_prodMk_eq
/--
info: 'TopComb.IndCx.image_prodMk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.image_prodMk_eq

#check TopComb.IndCx.IsInducedCycle.disjointCopies
/--
info: 'TopComb.IndCx.IsInducedCycle.disjointCopies' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedCycle.disjointCopies

#check TopComb.IndCx.IsInducedPath.disjointCopies
/--
info: 'TopComb.IndCx.IsInducedPath.disjointCopies' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedPath.disjointCopies

#check TopComb.IndCx.hasSphereMatching_disjointCopies
/--
info: 'TopComb.IndCx.hasSphereMatching_disjointCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.hasSphereMatching_disjointCopies

#check TopComb.hasSphereMatching_disjointCopies_cycleGraph_two
/--
info: 'TopComb.hasSphereMatching_disjointCopies_cycleGraph_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSphereMatching_disjointCopies_cycleGraph_two

#check TopComb.hasSphereMatching_disjointCopies_cycleGraph
/--
info: 'TopComb.hasSphereMatching_disjointCopies_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSphereMatching_disjointCopies_cycleGraph

#check TopComb.homPlusComplex_eq_indCx_disjointCopies
/--
info: 'TopComb.homPlusComplex_eq_indCx_disjointCopies' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homPlusComplex_eq_indCx_disjointCopies

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_homPlus_cycleGraph

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_one_homPlus_cycleGraph
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_one_homPlus_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_one_homPlus_cycleGraph

#check TopComb.nonempty_homotopyEquiv_sphere_homPlus_cycleGraph
/--
info: 'TopComb.nonempty_homotopyEquiv_sphere_homPlus_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphere_homPlus_cycleGraph

#check TopComb.JoinComplex.RelMatching
/--
info: 'TopComb.JoinComplex.RelMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching

#check TopComb.JoinComplex.RelMatching.up
/--
info: 'TopComb.JoinComplex.RelMatching.up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.up

#check TopComb.JoinComplex.RelMatching.elt_mem_up
/--
info: 'TopComb.JoinComplex.RelMatching.elt_mem_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.elt_mem_up

#check TopComb.JoinComplex.RelMatching.eraseAt_up
/--
info: 'TopComb.JoinComplex.RelMatching.eraseAt_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.eraseAt_up

#check TopComb.JoinComplex.RelMatching.mem_of_low
/--
info: 'TopComb.JoinComplex.RelMatching.mem_of_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.mem_of_low

#check TopComb.JoinComplex.RelMatching.up_notMem
/--
info: 'TopComb.JoinComplex.RelMatching.up_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.up_notMem

#check TopComb.JoinComplex.RelMatching.relCob
/--
info: 'TopComb.JoinComplex.RelMatching.relCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.relCob

#check TopComb.JoinComplex.RelMatching.relCob_of_mem
/--
info: 'TopComb.JoinComplex.RelMatching.relCob_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.relCob_of_mem

#check TopComb.JoinComplex.RelMatching.relCob_of_not
/--
info: 'TopComb.JoinComplex.RelMatching.relCob_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.relCob_of_not

#check TopComb.JoinComplex.RelMatching.relCob_relCob
/--
info: 'TopComb.JoinComplex.RelMatching.relCob_relCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.relCob_relCob

#check TopComb.JoinComplex.RelMatching.relCob_up
/--
info: 'TopComb.JoinComplex.RelMatching.relCob_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.relCob_up

#check TopComb.JoinComplex.RelMatching.exists_eq_relCob
/--
info: 'TopComb.JoinComplex.RelMatching.exists_eq_relCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.exists_eq_relCob

#check TopComb.JoinComplex.RelMatching.subsingleton_homology
/--
info: 'TopComb.JoinComplex.RelMatching.subsingleton_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.subsingleton_homology

#check TopComb.JoinComplex.RelMatching.bijective_restrictMap
/--
info: 'TopComb.JoinComplex.RelMatching.bijective_restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.RelMatching.bijective_restrictMap

#check TopComb.JoinComplex.without
/--
info: 'TopComb.JoinComplex.without' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.without

#check TopComb.JoinComplex.mem_without
/--
info: 'TopComb.JoinComplex.mem_without' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_without

#check TopComb.JoinComplex.without_le
/--
info: 'TopComb.JoinComplex.without_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.without_le

#check TopComb.JoinComplex.without_le_properCells
/--
info: 'TopComb.JoinComplex.without_le_properCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.without_le_properCells

#check TopComb.JoinComplex.ofNat_ne_ofNat
/--
info: 'TopComb.JoinComplex.ofNat_ne_ofNat' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofNat_ne_ofNat

#check TopComb.JoinComplex.ofNat_add_one
/--
info: 'TopComb.JoinComplex.ofNat_add_one' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofNat_add_one

#check TopComb.JoinComplex.ofNat_self
/--
info: 'TopComb.JoinComplex.ofNat_self' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofNat_self

#check TopComb.JoinComplex.ofNat_zero'
/--
info: 'TopComb.JoinComplex.ofNat_zero'' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofNat_zero'

#check TopComb.JoinComplex.notMem_of_mem_cyclePlus
/--
info: 'TopComb.JoinComplex.notMem_of_mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.notMem_of_mem_cyclePlus

#check TopComb.JoinComplex.firstElt
/--
info: 'TopComb.JoinComplex.firstElt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt

#check TopComb.JoinComplex.firstElt_mem
/--
info: 'TopComb.JoinComplex.firstElt_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_mem

#check TopComb.JoinComplex.firstElt_congr
/--
info: 'TopComb.JoinComplex.firstElt_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_congr

#check TopComb.JoinComplex.firstGap
/--
info: 'TopComb.JoinComplex.firstGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstGap

#check TopComb.JoinComplex.firstElt_notMem_last
/--
info: 'TopComb.JoinComplex.firstElt_notMem_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_notMem_last

#check TopComb.JoinComplex.firstGap_lt
/--
info: 'TopComb.JoinComplex.firstGap_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstGap_lt

#check TopComb.JoinComplex.firstElt_notMem
/--
info: 'TopComb.JoinComplex.firstElt_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_notMem

#check TopComb.JoinComplex.firstElt_mem_of_lt
/--
info: 'TopComb.JoinComplex.firstElt_mem_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_mem_of_lt

#check TopComb.JoinComplex.firstElt_notMem_pred
/--
info: 'TopComb.JoinComplex.firstElt_notMem_pred' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstElt_notMem_pred

#check TopComb.JoinComplex.update_insert_mem_cyclePlus
/--
info: 'TopComb.JoinComplex.update_insert_mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.update_insert_mem_cyclePlus

#check TopComb.JoinComplex.gapVertex_ne_zero
/--
info: 'TopComb.JoinComplex.gapVertex_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapVertex_ne_zero

#check TopComb.JoinComplex.gapVertex_ne
/--
info: 'TopComb.JoinComplex.gapVertex_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapVertex_ne

#check TopComb.JoinComplex.cycleRelMatching
/--
info: 'TopComb.JoinComplex.cycleRelMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cycleRelMatching

#check TopComb.JoinComplex.bijective_restrictMap_without
/--
info: 'TopComb.JoinComplex.bijective_restrictMap_without' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.bijective_restrictMap_without

#check TopComb.JoinComplex.exists_leftInverse_homologyToProper
/--
info: 'TopComb.JoinComplex.exists_leftInverse_homologyToProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_leftInverse_homologyToProper

#check TopComb.projective_singularHomology_sphereBouquet
/--
info: 'TopComb.projective_singularHomology_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projective_singularHomology_sphereBouquet

#check TopComb.nonempty_cohomology_sphereBouquet_succ_equiv
/--
info: 'TopComb.nonempty_cohomology_sphereBouquet_succ_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_sphereBouquet_succ_equiv

#check TopComb.nonempty_cohomology_sphereBouquet_equiv
/--
info: 'TopComb.nonempty_cohomology_sphereBouquet_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_sphereBouquet_equiv

#check TopComb.subsingleton_cohomology_sphereBouquet
/--
info: 'TopComb.subsingleton_cohomology_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_sphereBouquet

#check TopComb.cycleSphereCount
/--
info: 'TopComb.cycleSphereCount' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cycleSphereCount

#check TopComb.nonempty_homotopyEquiv_homPlus_cycleGraph
/--
info: 'TopComb.nonempty_homotopyEquiv_homPlus_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_homPlus_cycleGraph

#check TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv_bouquet
/--
info: 'TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv_bouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv_bouquet

#check TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv
/--
info: 'TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_cyclePlus_equiv

#check TopComb.JoinComplex.subsingleton_homology_cyclePlus_of
/--
info: 'TopComb.JoinComplex.subsingleton_homology_cyclePlus_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_homology_cyclePlus_of

#check TopComb.pathConnectedSpace_homPlusComplex
/--
info: 'TopComb.pathConnectedSpace_homPlusComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pathConnectedSpace_homPlusComplex

#check TopComb.subsingleton_reducedCohomology_homPlus_cycleGraph
/--
info: 'TopComb.subsingleton_reducedCohomology_homPlus_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_reducedCohomology_homPlus_cycleGraph

#check TopComb.nonempty_reducedCohomology_homPlus_cycleGraph_equiv
/--
info: 'TopComb.nonempty_reducedCohomology_homPlus_cycleGraph_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_reducedCohomology_homPlus_cycleGraph_equiv

#check TopComb.add_lt_degree_homPlus
/--
info: 'TopComb.add_lt_degree_homPlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.add_lt_degree_homPlus

#check TopComb.nonempty_homology_equiv_of_subsingleton
/--
info: 'TopComb.nonempty_homology_equiv_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_equiv_of_subsingleton

#check TopComb.CochainFiltration.nonempty_page_equiv
/--
info: 'TopComb.CochainFiltration.nonempty_page_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.nonempty_page_equiv

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_succ_eq
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_succ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_succ_eq

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_of_subsingleton
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_of_subsingleton

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top_of_subsingleton
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_top_of_subsingleton

#check TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot_of_subsingleton
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.homologySub_eq_bot_of_subsingleton

#check TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology_of_forall
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.subsingleton_homology_of_forall

#check TopComb.CochainFiltration.IsFiniteBetween.nonempty_homology_equiv_prod
/--
info: 'TopComb.CochainFiltration.IsFiniteBetween.nonempty_homology_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CochainFiltration.IsFiniteBetween.nonempty_homology_equiv_prod

#check TopComb.InDegree
/--
info: 'TopComb.InDegree' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree

#check TopComb.InDegree.equiv
/--
info: 'TopComb.InDegree.equiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree.equiv

#check TopComb.InDegree.subsingleton
/--
info: 'TopComb.InDegree.subsingleton' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree.subsingleton

#check TopComb.InDegree.congr
/--
info: 'TopComb.InDegree.congr' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree.congr

#check TopComb.InDegree.nonempty_pi_equiv
/--
info: 'TopComb.InDegree.nonempty_pi_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree.nonempty_pi_equiv

#check TopComb.InDegree.subsingleton_pi
/--
info: 'TopComb.InDegree.subsingleton_pi' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InDegree.subsingleton_pi

#check TopComb.nonempty_equiv_of_subsingleton
/--
info: 'TopComb.nonempty_equiv_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_of_subsingleton

#check TopComb.equivProdOfSubsingleton
/--
info: 'TopComb.equivProdOfSubsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivProdOfSubsingleton

#check TopComb.subsingleton_of_prod_equiv
/--
info: 'TopComb.subsingleton_of_prod_equiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_prod_equiv

#check TopComb.JoinComplex.IsTableEntry
/--
info: 'TopComb.JoinComplex.IsTableEntry' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsTableEntry

#check TopComb.JoinComplex.IsTableEntry.not_of_two_le
/--
info: 'TopComb.JoinComplex.IsTableEntry.not_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsTableEntry.not_of_two_le

#check TopComb.JoinComplex.subsingleton_page_two
/--
info: 'TopComb.JoinComplex.subsingleton_page_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_page_two

#check TopComb.JoinComplex.nonempty_page_two_equiv
/--
info: 'TopComb.JoinComplex.nonempty_page_two_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_page_two_equiv

#check TopComb.JoinComplex.subsingleton_page_two_or
/--
info: 'TopComb.JoinComplex.subsingleton_page_two_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_page_two_or

#check TopComb.JoinComplex.isFiniteBetween_cycleProper
/--
info: 'TopComb.JoinComplex.isFiniteBetween_cycleProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isFiniteBetween_cycleProper

#check TopComb.JoinComplex.homologyCycleProperEquiv
/--
info: 'TopComb.JoinComplex.homologyCycleProperEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.homologyCycleProperEquiv

#check TopComb.JoinComplex.nonempty_homology_cycleProper_equiv_prod
/--
info: 'TopComb.JoinComplex.nonempty_homology_cycleProper_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_cycleProper_equiv_prod

#check TopComb.JoinComplex.nonempty_homology_cycleProper_bottom_equiv
/--
info: 'TopComb.JoinComplex.nonempty_homology_cycleProper_bottom_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_cycleProper_bottom_equiv

#check TopComb.JoinComplex.BelowPart
/--
info: 'TopComb.JoinComplex.BelowPart' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.BelowPart

#check TopComb.JoinComplex.TopPart
/--
info: 'TopComb.JoinComplex.TopPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.TopPart

#check TopComb.JoinComplex.ResiduePart
/--
info: 'TopComb.JoinComplex.ResiduePart' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ResiduePart

#check TopComb.JoinComplex.mul_sub_three_inj
/--
info: 'TopComb.JoinComplex.mul_sub_three_inj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mul_sub_three_inj

#check TopComb.JoinComplex.nonempty_homology_cycleProper_equiv
/--
info: 'TopComb.JoinComplex.nonempty_homology_cycleProper_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_cycleProper_equiv

#check TopComb.JoinComplex.exists_sub_coboundary_mem
/--
info: 'TopComb.JoinComplex.exists_sub_coboundary_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_sub_coboundary_mem

#check TopComb.JoinComplex.eq_of_le_of_isPattern
/--
info: 'TopComb.JoinComplex.eq_of_le_of_isPattern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_of_le_of_isPattern

#check TopComb.JoinComplex.cellCob_picCochain_residuePicture
/--
info: 'TopComb.JoinComplex.cellCob_picCochain_residuePicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_picCochain_residuePicture

#check TopComb.JoinComplex.cellCob_picSum_of_isReduced
/--
info: 'TopComb.JoinComplex.cellCob_picSum_of_isReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_picSum_of_isReduced

#check TopComb.JoinComplex.IsTableEntry.eq_of_three_mul
/--
info: 'TopComb.JoinComplex.IsTableEntry.eq_of_three_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsTableEntry.eq_of_three_mul

#check TopComb.JoinComplex.surjective_homologyToProper
/--
info: 'TopComb.JoinComplex.surjective_homologyToProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.surjective_homologyToProper

#check TopComb.nonempty_equiv_coker_prod_ker
/--
info: 'TopComb.nonempty_equiv_coker_prod_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equiv_coker_prod_ker

#check TopComb.cokerEquivKer
/--
info: 'TopComb.cokerEquivKer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cokerEquivKer

#check TopComb.nonempty_ker_equiv_of_surjective
/--
info: 'TopComb.nonempty_ker_equiv_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_ker_equiv_of_surjective

#check TopComb.nonempty_coker_equiv_of_leftInverse
/--
info: 'TopComb.nonempty_coker_equiv_of_leftInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_coker_equiv_of_leftInverse

#check TopComb.JoinComplex.lastRank
/--
info: 'TopComb.JoinComplex.lastRank' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lastRank

#check TopComb.JoinComplex.lastDegree
/--
info: 'TopComb.JoinComplex.lastDegree' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lastDegree

#check TopComb.JoinComplex.LastPart
/--
info: 'TopComb.JoinComplex.LastPart' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LastPart

#check TopComb.JoinComplex.belowPartSucc
/--
info: 'TopComb.JoinComplex.belowPartSucc' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.belowPartSucc

#check TopComb.JoinComplex.topPartSucc
/--
info: 'TopComb.JoinComplex.topPartSucc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPartSucc

#check TopComb.JoinComplex.subsingleton_residuePart
/--
info: 'TopComb.JoinComplex.subsingleton_residuePart' depends on axioms:
[Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_residuePart

#check TopComb.JoinComplex.subsingleton_belowPart
/--
info: 'TopComb.JoinComplex.subsingleton_belowPart' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_belowPart

#check TopComb.JoinComplex.subsingleton_topPart
/--
info: 'TopComb.JoinComplex.subsingleton_topPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_topPart

#check TopComb.JoinComplex.coker_signDefect_torsion_or
/--
info: 'TopComb.JoinComplex.coker_signDefect_torsion_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.coker_signDefect_torsion_or

#check TopComb.JoinComplex.topPart_torsion_or
/--
info: 'TopComb.JoinComplex.topPart_torsion_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPart_torsion_or

#check TopComb.JoinComplex.signDefect_eq_zero_of_mod
/--
info: 'TopComb.JoinComplex.signDefect_eq_zero_of_mod' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect_eq_zero_of_mod

#check TopComb.JoinComplex.exact_top_degree
/--
info: 'TopComb.JoinComplex.exact_top_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exact_top_degree

#check TopComb.JoinComplex.nonempty_homology_fullCells_equiv_coker_prod_ker
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_equiv_coker_prod_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_equiv_coker_prod_ker

#check TopComb.JoinComplex.nonempty_coker_homologyToProper_equiv
/--
info: 'TopComb.JoinComplex.nonempty_coker_homologyToProper_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_coker_homologyToProper_equiv

#check TopComb.JoinComplex.subsingleton_ker_homologyToProper
/--
info: 'TopComb.JoinComplex.subsingleton_ker_homologyToProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_ker_homologyToProper

#check TopComb.JoinComplex.subsingleton_ker_homologyToProper_of_mod
/--
info: 'TopComb.JoinComplex.subsingleton_ker_homologyToProper_of_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_ker_homologyToProper_of_mod

#check TopComb.JoinComplex.nonempty_homology_fullCells_zero_equiv
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_zero_equiv

#check TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_dvd
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_dvd

#check TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_two
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_two

#check TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_one
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_equiv_of_mod_one

#check TopComb.JoinComplex.nonempty_homology_fullCells_equiv
/--
info: 'TopComb.JoinComplex.nonempty_homology_fullCells_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_homology_fullCells_equiv

#check TopComb.HomComplex.ColoringSpace
/--
info: 'TopComb.HomComplex.ColoringSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.ColoringSpace

#check TopComb.HomComplex.nonempty_coloringSpace
/--
info: 'TopComb.HomComplex.nonempty_coloringSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_coloringSpace

#check TopComb.HomComplex.CohomologyPart
/--
info: 'TopComb.HomComplex.CohomologyPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.CohomologyPart

#check TopComb.HomComplex.lastDegree_pos
/--
info: 'TopComb.HomComplex.lastDegree_pos' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.lastDegree_pos

#check TopComb.HomComplex.subsingleton_cohomologyPart_zero
/--
info: 'TopComb.HomComplex.subsingleton_cohomologyPart_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.subsingleton_cohomologyPart_zero

#check TopComb.HomComplex.homCompleteCount_three_left
/--
info: 'TopComb.HomComplex.homCompleteCount_three_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homCompleteCount_three_left

#check TopComb.HomComplex.nonempty_homotopyEquiv_coloringSpace_three
/--
info: 'TopComb.HomComplex.nonempty_homotopyEquiv_coloringSpace_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homotopyEquiv_coloringSpace_three

#check TopComb.HomComplex.nonempty_cohomology_coloringSpace_zero_equiv
/--
info: 'TopComb.HomComplex.nonempty_cohomology_coloringSpace_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_cohomology_coloringSpace_zero_equiv

#check TopComb.HomComplex.nonempty_cohomology_coloringSpace_equiv
/--
info: 'TopComb.HomComplex.nonempty_cohomology_coloringSpace_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_cohomology_coloringSpace_equiv

#check TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace_zero
/--
info: 'TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace_zero

#check TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace
/--
info: 'TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.subsingleton_reducedCohomology_coloringSpace

#check TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_equiv
/--
info: 'TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_equiv

#check TopComb.HomComplex.IntegralPart
/--
info: 'TopComb.HomComplex.IntegralPart' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IntegralPart

#check TopComb.HomComplex.IntegralPart.equivOfOdd
/--
info: 'TopComb.HomComplex.IntegralPart.equivOfOdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IntegralPart.equivOfOdd

#check TopComb.HomComplex.IntegralPart.equivOfEven
/--
info: 'TopComb.HomComplex.IntegralPart.equivOfEven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IntegralPart.equivOfEven

#check TopComb.HomComplex.nonempty_integralPart_equiv
/--
info: 'TopComb.HomComplex.nonempty_integralPart_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_integralPart_equiv

#check TopComb.HomComplex.directSumIccEquiv
/--
info: 'TopComb.HomComplex.directSumIccEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.directSumIccEquiv

#check TopComb.HomComplex.nonempty_cohomologyPart_int_equiv
/--
info: 'TopComb.HomComplex.nonempty_cohomologyPart_int_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_cohomologyPart_int_equiv

#check TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_int_equiv
/--
info: 'TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_int_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_reducedCohomology_coloringSpace_int_equiv

#check TopComb.HomComplex.nonempty_cohomology_coloringSpace_int_equiv
/--
info: 'TopComb.HomComplex.nonempty_cohomology_coloringSpace_int_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_cohomology_coloringSpace_int_equiv

#check TopComb.HomComplex.finrank_inDegree
/--
info: 'TopComb.HomComplex.finrank_inDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_inDegree

#check TopComb.HomComplex.finrank_coker_signDefect
/--
info: 'TopComb.HomComplex.finrank_coker_signDefect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_coker_signDefect

#check TopComb.HomComplex.finrank_cohomologyPart
/--
info: 'TopComb.HomComplex.finrank_cohomologyPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.finrank_cohomologyPart

#check TopComb.HomComplex.eulerChar_coloringSpace
/--
info: 'TopComb.HomComplex.eulerChar_coloringSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.eulerChar_coloringSpace

#check TopComb.sum_mul_pow_eq_zero_of_forall_le
/--
info: 'TopComb.sum_mul_pow_eq_zero_of_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_mul_pow_eq_zero_of_forall_le

#check TopComb.HomComplex.eulerChar_coloringSpace_of_one_le
/--
info: 'TopComb.HomComplex.eulerChar_coloringSpace_of_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.eulerChar_coloringSpace_of_one_le

#check TopComb.JoinComplex.exists_isBlock_iff
/--
info: 'TopComb.JoinComplex.exists_isBlock_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isBlock_iff

#check TopComb.JoinComplex.circularDist_eq_circDist
/--
info: 'TopComb.JoinComplex.circularDist_eq_circDist' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.circularDist_eq_circDist

#check TopComb.JoinComplex.isCircularCube_of_card_le_one
/--
info: 'TopComb.JoinComplex.isCircularCube_of_card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCircularCube_of_card_le_one

#check TopComb.JoinComplex.isCircularCube_iff_circDist
/--
info: 'TopComb.JoinComplex.isCircularCube_iff_circDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCircularCube_iff_circDist

#check TopComb.JoinComplex.circularCellEquiv
/--
info: 'TopComb.JoinComplex.circularCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.circularCellEquiv

#check TopComb.JoinComplex.circularCellEquiv_val
/--
info: 'TopComb.JoinComplex.circularCellEquiv_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.circularCellEquiv_val

#check TopComb.JoinComplex.cubeDim_circularCellEquiv
/--
info: 'TopComb.JoinComplex.cubeDim_circularCellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeDim_circularCellEquiv

#check TopComb.JoinComplex.isCubeFacet_circularCellEquiv_iff
/--
info: 'TopComb.JoinComplex.isCubeFacet_circularCellEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCubeFacet_circularCellEquiv_iff
