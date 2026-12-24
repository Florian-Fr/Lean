module

import TopComb.HomPlus.ArcComplex
import TopComb.HomPlus.ArcComponents
import TopComb.HomPlus.ArcDifferential
import TopComb.HomPlus.ArcMatching
import TopComb.HomPlus.ArcMoves
import TopComb.HomPlus.ArcPictures
import TopComb.HomPlus.ArcReduction
import TopComb.HomPlus.ArcRepresentatives
import TopComb.HomPlus.ArcSigns
import TopComb.HomPlus.CriticalPictures
import TopComb.HomPlus.CycleArcs
import TopComb.HomPlus.CycleConnectivity
import TopComb.HomPlus.CyclePointClass
import TopComb.HomPlus.FactorElimination
import TopComb.HomPlus.FirstPageArcs
import TopComb.HomPlus.FirstPageFull
import TopComb.HomPlus.GapCubes
import TopComb.HomPlus.PathCohomology
import TopComb.HomPlus.PointClass
import TopComb.HomPlus.SecondPage
import TopComb.HomPlus.SecondPageComplete
import TopComb.HomPlus.SecondPageEdge
import TopComb.HomPlus.SecondPageFull
import TopComb.HomPlus.SecondPageTable
import TopComb.HomPlus.SupportCochains
import TopComb.HomPlus.SupportLevels

/-!
# Axiom audit for the arc pictures and the second page for `Hom₊(C_m, K_n)`

The modules `HomPlus/SupportCochains.lean`, `HomPlus/FactorElimination.lean`,
`HomPlus/PathCohomology.lean`, `HomPlus/ArcMoves.lean`, `HomPlus/CycleArcs.lean`,
`HomPlus/ArcPictures.lean`, `HomPlus/ArcRepresentatives.lean`, `HomPlus/SupportLevels.lean`,
`HomPlus/ArcComplex.lean`, `HomPlus/ArcComponents.lean`, `HomPlus/ArcReduction.lean`,
`HomPlus/GapCubes.lean`, `HomPlus/ArcMatching.lean`, `HomPlus/CriticalPictures.lean`,
`HomPlus/ArcSigns.lean`, `HomPlus/FirstPageArcs.lean`, `HomPlus/FirstPageFull.lean`,
`HomPlus/ArcDifferential.lean`, `HomPlus/SecondPage.lean`, `HomPlus/SecondPageTable.lean`,
`HomPlus/SecondPageFull.lean`, `HomPlus/CycleConnectivity.lean`, `HomPlus/PointClass.lean`,
`HomPlus/CyclePointClass.lean`, `HomPlus/SecondPageEdge.lean` and `HomPlus/SecondPageComplete.lean`.
-/


#check TopComb.JoinComplex.ArcPicture
/--
info: 'TopComb.JoinComplex.ArcPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture

#check TopComb.JoinComplex.ArcPicture.verts
/--
info: 'TopComb.JoinComplex.ArcPicture.verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.verts

#check TopComb.JoinComplex.ArcPicture.reps
/--
info: 'TopComb.JoinComplex.ArcPicture.reps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.reps

#check TopComb.JoinComplex.ArcPicture.nonempty
/--
info: 'TopComb.JoinComplex.ArcPicture.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.nonempty

#check TopComb.JoinComplex.ArcPicture.ne_univ
/--
info: 'TopComb.JoinComplex.ArcPicture.ne_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.ne_univ

#check TopComb.JoinComplex.ArcPicture.reps_subset
/--
info: 'TopComb.JoinComplex.ArcPicture.reps_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.reps_subset

#check TopComb.JoinComplex.arcSign
/--
info: 'TopComb.JoinComplex.arcSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcSign

#check TopComb.JoinComplex.IsEnlargement
/--
info: 'TopComb.JoinComplex.IsEnlargement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement

#check TopComb.JoinComplex.IsEnlargement.eq
/--
info: 'TopComb.JoinComplex.IsEnlargement.eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement.eq

#check TopComb.JoinComplex.arcIncidence
/--
info: 'TopComb.JoinComplex.arcIncidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcIncidence

#check TopComb.JoinComplex.arcIncidence_eq
/--
info: 'TopComb.JoinComplex.arcIncidence_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcIncidence_eq

#check TopComb.JoinComplex.arcIncidence_eq_zero
/--
info: 'TopComb.JoinComplex.arcIncidence_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcIncidence_eq_zero

#check TopComb.JoinComplex.arcD
/--
info: 'TopComb.JoinComplex.arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD

#check TopComb.JoinComplex.arcD_apply
/--
info: 'TopComb.JoinComplex.arcD_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_apply

#check TopComb.JoinComplex.cycleProper
/--
info: 'TopComb.JoinComplex.cycleProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cycleProper

#check TopComb.JoinComplex.mem_cycleProper_iff
/--
info: 'TopComb.JoinComplex.mem_cycleProper_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_cycleProper_iff

#check TopComb.JoinComplex.picCochain
/--
info: 'TopComb.JoinComplex.picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.picCochain

#check TopComb.JoinComplex.picCochain_eq
/--
info: 'TopComb.JoinComplex.picCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.picCochain_eq

#check TopComb.JoinComplex.supported_picCochain
/--
info: 'TopComb.JoinComplex.supported_picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_picCochain

#check TopComb.JoinComplex.picSum
/--
info: 'TopComb.JoinComplex.picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.picSum

#check TopComb.JoinComplex.picSum_apply
/--
info: 'TopComb.JoinComplex.picSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.picSum_apply

#check TopComb.JoinComplex.suppCob_arcCochain_cyclePlus
/--
info: 'TopComb.JoinComplex.suppCob_arcCochain_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_arcCochain_cyclePlus

#check TopComb.JoinComplex.suppCob_picCochain
/--
info: 'TopComb.JoinComplex.suppCob_picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_picCochain

#check TopComb.JoinComplex.cut_picCochain
/--
info: 'TopComb.JoinComplex.cut_picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_picCochain

#check TopComb.JoinComplex.cohomologous_cut_totalCob_picCochain
/--
info: 'TopComb.JoinComplex.cohomologous_cut_totalCob_picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_cut_totalCob_picCochain

#check TopComb.JoinComplex.cohomologous_cut_totalCob_picSum
/--
info: 'TopComb.JoinComplex.cohomologous_cut_totalCob_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_cut_totalCob_picSum

#check TopComb.JoinComplex.hasArcBasis_cycleProper
/--
info: 'TopComb.JoinComplex.hasArcBasis_cycleProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasArcBasis_cycleProper

#check TopComb.JoinComplex.cut_picSum
/--
info: 'TopComb.JoinComplex.cut_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_picSum

#check TopComb.JoinComplex.exists_cohomologous_cut_picSum
/--
info: 'TopComb.JoinComplex.exists_cohomologous_cut_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_cohomologous_cut_picSum

#check TopComb.JoinComplex.eq_zero_of_cohomologous_cut_picSum
/--
info: 'TopComb.JoinComplex.eq_zero_of_cohomologous_cut_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_cohomologous_cut_picSum

#check TopComb.JoinComplex.HasArcDegree
/--
info: 'TopComb.JoinComplex.HasArcDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree

#check TopComb.JoinComplex.HasArcSupport
/--
info: 'TopComb.JoinComplex.HasArcSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcSupport

#check TopComb.JoinComplex.HasArcSupport.eq_zero
/--
info: 'TopComb.JoinComplex.HasArcSupport.eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcSupport.eq_zero

#check TopComb.JoinComplex.hasLevel_picCochain
/--
info: 'TopComb.JoinComplex.hasLevel_picCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_picCochain

#check TopComb.JoinComplex.hasLevel_picSum
/--
info: 'TopComb.JoinComplex.hasLevel_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_picSum

#check TopComb.JoinComplex.HasArcDegree.hasLevel
/--
info: 'TopComb.JoinComplex.HasArcDegree.hasLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.hasLevel

#check TopComb.JoinComplex.size_of_picCochain_ne_zero
/--
info: 'TopComb.JoinComplex.size_of_picCochain_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_of_picCochain_ne_zero

#check TopComb.JoinComplex.HasArcDegree.size_eq
/--
info: 'TopComb.JoinComplex.HasArcDegree.size_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.size_eq

#check TopComb.JoinComplex.sizePart_picSum
/--
info: 'TopComb.JoinComplex.sizePart_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_picSum

#check TopComb.JoinComplex.IsEnlargement.card_verts
/--
info: 'TopComb.JoinComplex.IsEnlargement.card_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement.card_verts

#check TopComb.JoinComplex.HasArcDegree.arcD
/--
info: 'TopComb.JoinComplex.HasArcDegree.arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.arcD

#check TopComb.JoinComplex.cut_univ_cycleProper
/--
info: 'TopComb.JoinComplex.cut_univ_cycleProper' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_univ_cycleProper

#check TopComb.JoinComplex.level_picSum_eq_zero
/--
info: 'TopComb.JoinComplex.level_picSum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_picSum_eq_zero

#check TopComb.JoinComplex.levelCohomologous_picSum_arcD
/--
info: 'TopComb.JoinComplex.levelCohomologous_picSum_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.levelCohomologous_picSum_arcD

#check TopComb.JoinComplex.exists_levelCohomologous_picSum
/--
info: 'TopComb.JoinComplex.exists_levelCohomologous_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_levelCohomologous_picSum

#check TopComb.JoinComplex.eq_zero_of_levelCohomologous_picSum
/--
info: 'TopComb.JoinComplex.eq_zero_of_levelCohomologous_picSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_levelCohomologous_picSum

#check TopComb.JoinComplex.LevelCohomologous.level_cellCob
/--
info: 'TopComb.JoinComplex.LevelCohomologous.level_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.level_cellCob

#check TopComb.JoinComplex.HasArcDegree.arcD_arcD
/--
info: 'TopComb.JoinComplex.HasArcDegree.arcD_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.arcD_arcD

#check TopComb.JoinComplex.reachable_iff_arcRoot
/--
info: 'TopComb.JoinComplex.reachable_iff_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.reachable_iff_arcRoot

#check TopComb.JoinComplex.arcOf
/--
info: 'TopComb.JoinComplex.arcOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcOf

#check TopComb.JoinComplex.mem_arcOf
/--
info: 'TopComb.JoinComplex.mem_arcOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcOf

#check TopComb.JoinComplex.mem_arcOf_self
/--
info: 'TopComb.JoinComplex.mem_arcOf_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcOf_self

#check TopComb.JoinComplex.arcOf_injOn
/--
info: 'TopComb.JoinComplex.arcOf_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcOf_injOn

#check TopComb.JoinComplex.arcs
/--
info: 'TopComb.JoinComplex.arcs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcs

#check TopComb.JoinComplex.mem_arcs_iff
/--
info: 'TopComb.JoinComplex.mem_arcs_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcs_iff

#check TopComb.JoinComplex.markedArcEquiv
/--
info: 'TopComb.JoinComplex.markedArcEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedArcEquiv

#check TopComb.JoinComplex.markedArcEquiv_verts
/--
info: 'TopComb.JoinComplex.markedArcEquiv_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedArcEquiv_verts

#check TopComb.JoinComplex.image_arcOf_markedArcEquiv
/--
info: 'TopComb.JoinComplex.image_arcOf_markedArcEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.image_arcOf_markedArcEquiv

#check TopComb.JoinComplex.arcHull
/--
info: 'TopComb.JoinComplex.arcHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcHull

#check TopComb.JoinComplex.mem_arcHull
/--
info: 'TopComb.JoinComplex.mem_arcHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcHull

#check TopComb.JoinComplex.markedHull_eq_biUnion
/--
info: 'TopComb.JoinComplex.markedHull_eq_biUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedHull_eq_biUnion

#check TopComb.JoinComplex.size_of_arcCochain_ne_zero
/--
info: 'TopComb.JoinComplex.size_of_arcCochain_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.size_of_arcCochain_ne_zero

#check TopComb.JoinComplex.arcCocycle
/--
info: 'TopComb.JoinComplex.arcCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCocycle

#check TopComb.JoinComplex.valueAt_arcCocycle
/--
info: 'TopComb.JoinComplex.valueAt_arcCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_arcCocycle

#check TopComb.JoinComplex.hasLevel_arcCochain
/--
info: 'TopComb.JoinComplex.hasLevel_arcCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_arcCochain

#check TopComb.JoinComplex.cut_arcCochain_of_ne
/--
info: 'TopComb.JoinComplex.cut_arcCochain_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_arcCochain_of_ne

#check TopComb.JoinComplex.arcCocycle_mem_natZ
/--
info: 'TopComb.JoinComplex.arcCocycle_mem_natZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCocycle_mem_natZ

#check TopComb.JoinComplex.arcCochainClass
/--
info: 'TopComb.JoinComplex.arcCochainClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochainClass

#check TopComb.JoinComplex.arcCochainClass_eq_zero_iff
/--
info: 'TopComb.JoinComplex.arcCochainClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochainClass_eq_zero_iff

#check TopComb.JoinComplex.arcCochainClass_eq_zero
/--
info: 'TopComb.JoinComplex.arcCochainClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochainClass_eq_zero

#check TopComb.JoinComplex.d_arcCochainClass
/--
info: 'TopComb.JoinComplex.d_arcCochainClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_arcCochainClass

#check TopComb.JoinComplex.fin_add_one_ne
/--
info: 'TopComb.JoinComplex.fin_add_one_ne' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_add_one_ne

#check TopComb.JoinComplex.fin_sub_one_ne
/--
info: 'TopComb.JoinComplex.fin_sub_one_ne' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_sub_one_ne

#check TopComb.JoinComplex.fin_add_one_add_one_ne
/--
info: 'TopComb.JoinComplex.fin_add_one_add_one_ne' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_add_one_add_one_ne

#check TopComb.JoinComplex.fin_sub_one_ne_add_one
/--
info: 'TopComb.JoinComplex.fin_sub_one_ne_add_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_sub_one_ne_add_one

#check TopComb.JoinComplex.gapStarts
/--
info: 'TopComb.JoinComplex.gapStarts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts

#check TopComb.JoinComplex.mem_gapStarts
/--
info: 'TopComb.JoinComplex.mem_gapStarts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_gapStarts

#check TopComb.JoinComplex.IsSpread
/--
info: 'TopComb.JoinComplex.IsSpread' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsSpread

#check TopComb.JoinComplex.IsSpread.add_one_mem
/--
info: 'TopComb.JoinComplex.IsSpread.add_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsSpread.add_one_mem

#check TopComb.JoinComplex.IsSpread.sub_one_mem
/--
info: 'TopComb.JoinComplex.IsSpread.sub_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsSpread.sub_one_mem

#check TopComb.JoinComplex.IsSpread.nonempty
/--
info: 'TopComb.JoinComplex.IsSpread.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsSpread.nonempty

#check TopComb.JoinComplex.IsSpread.mono
/--
info: 'TopComb.JoinComplex.IsSpread.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsSpread.mono

#check TopComb.JoinComplex.markedHull_eq_univ_iff
/--
info: 'TopComb.JoinComplex.markedHull_eq_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedHull_eq_univ_iff

#check TopComb.JoinComplex.markedHull_mono
/--
info: 'TopComb.JoinComplex.markedHull_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedHull_mono

#check TopComb.JoinComplex.ArcPicture.add
/--
info: 'TopComb.JoinComplex.ArcPicture.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.add

#check TopComb.JoinComplex.IsEnlargement.markedSet_subset
/--
info: 'TopComb.JoinComplex.IsEnlargement.markedSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement.markedSet_subset

#check TopComb.JoinComplex.ArcPicture.IsFull
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull

#check TopComb.JoinComplex.ArcPicture.isFull_iff
/--
info: 'TopComb.JoinComplex.ArcPicture.isFull_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.isFull_iff

#check TopComb.JoinComplex.IsEnlargement.isFull
/--
info: 'TopComb.JoinComplex.IsEnlargement.isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement.isFull

#check TopComb.JoinComplex.card_image_arcRoot
/--
info: 'TopComb.JoinComplex.card_image_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_image_arcRoot

#check TopComb.JoinComplex.IsEnlargement.not_both
/--
info: 'TopComb.JoinComplex.IsEnlargement.not_both' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsEnlargement.not_both

#check TopComb.JoinComplex.gapStarts_insert_left
/--
info: 'TopComb.JoinComplex.gapStarts_insert_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_insert_left

#check TopComb.JoinComplex.gapStarts_insert_right
/--
info: 'TopComb.JoinComplex.gapStarts_insert_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_insert_right

#check TopComb.JoinComplex.movable
/--
info: 'TopComb.JoinComplex.movable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.movable

#check TopComb.JoinComplex.mem_movable
/--
info: 'TopComb.JoinComplex.mem_movable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_movable

#check TopComb.JoinComplex.movable_insert_left
/--
info: 'TopComb.JoinComplex.movable_insert_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.movable_insert_left

#check TopComb.JoinComplex.freeVertex
/--
info: 'TopComb.JoinComplex.freeVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.freeVertex

#check TopComb.JoinComplex.freeVertex_notMem
/--
info: 'TopComb.JoinComplex.freeVertex_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.freeVertex_notMem

#check TopComb.JoinComplex.gapVertex
/--
info: 'TopComb.JoinComplex.gapVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapVertex

#check TopComb.JoinComplex.exists_gapVertex
/--
info: 'TopComb.JoinComplex.exists_gapVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_gapVertex

#check TopComb.JoinComplex.gapVertex_congr
/--
info: 'TopComb.JoinComplex.gapVertex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapVertex_congr

#check TopComb.JoinComplex.ArcPicture.pivot
/--
info: 'TopComb.JoinComplex.ArcPicture.pivot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.pivot

#check TopComb.JoinComplex.ArcPicture.IsLow
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow

#check TopComb.JoinComplex.ArcPicture.up
/--
info: 'TopComb.JoinComplex.ArcPicture.up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.up

#check TopComb.JoinComplex.ArcPicture.up_verts
/--
info: 'TopComb.JoinComplex.ArcPicture.up_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.up_verts

#check TopComb.JoinComplex.ArcPicture.up_reps
/--
info: 'TopComb.JoinComplex.ArcPicture.up_reps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.up_reps

#check TopComb.JoinComplex.ArcPicture.pivot_of_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.pivot_of_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.pivot_of_isFull

#check TopComb.JoinComplex.ArcPicture.pivot_of_not
/--
info: 'TopComb.JoinComplex.ArcPicture.pivot_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.pivot_of_not

#check TopComb.JoinComplex.gapRank
/--
info: 'TopComb.JoinComplex.gapRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapRank

#check TopComb.JoinComplex.ArcPicture.rank
/--
info: 'TopComb.JoinComplex.ArcPicture.rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.rank

#check TopComb.JoinComplex.ArcPicture.rank_of_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.rank_of_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.rank_of_isFull

#check TopComb.JoinComplex.ArcPicture.rank_of_not
/--
info: 'TopComb.JoinComplex.ArcPicture.rank_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.rank_of_not

#check TopComb.JoinComplex.ArcPicture.rank_le_of_not
/--
info: 'TopComb.JoinComplex.ArcPicture.rank_le_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.rank_le_of_not

#check TopComb.JoinComplex.markedSet_insert_of_notMem_markedHull
/--
info: 'TopComb.JoinComplex.markedSet_insert_of_notMem_markedHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedSet_insert_of_notMem_markedHull

#check TopComb.JoinComplex.ArcPicture.ext_iff'
/--
info: 'TopComb.JoinComplex.ArcPicture.ext_iff'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.ext_iff'

#check TopComb.JoinComplex.ArcPicture.IsLow.of_not_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.of_not_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.of_not_isFull

#check TopComb.JoinComplex.ArcPicture.pivot_congr
/--
info: 'TopComb.JoinComplex.ArcPicture.pivot_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.pivot_congr

#check TopComb.JoinComplex.ArcPicture.IsLow.of_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.of_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.of_isFull

#check TopComb.JoinComplex.ArcPicture.IsLow.isEnlargement
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.isEnlargement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.isEnlargement

#check TopComb.JoinComplex.ArcPicture.IsLow.pivot_up
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.pivot_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.pivot_up

#check TopComb.JoinComplex.gapRank_insert_right
/--
info: 'TopComb.JoinComplex.gapRank_insert_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapRank_insert_right

#check TopComb.JoinComplex.ArcPicture.IsLow.of_isEnlargement
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.of_isEnlargement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.of_isEnlargement

#check TopComb.JoinComplex.ArcPicture.IsCritical
/--
info: 'TopComb.JoinComplex.ArcPicture.IsCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsCritical

#check TopComb.JoinComplex.ArcPicture.IsCritical.movable_eq_empty
/--
info: 'TopComb.JoinComplex.ArcPicture.IsCritical.movable_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsCritical.movable_eq_empty

#check TopComb.JoinComplex.ArcPicture.IsCritical.of_not_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.IsCritical.of_not_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsCritical.of_not_isFull

#check TopComb.JoinComplex.ArcPicture.isCritical_of_isFull
/--
info: 'TopComb.JoinComplex.ArcPicture.isCritical_of_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.isCritical_of_isFull

#check TopComb.JoinComplex.ArcPicture.isCritical_of_reps_eq_empty
/--
info: 'TopComb.JoinComplex.ArcPicture.isCritical_of_reps_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.isCritical_of_reps_eq_empty

#check TopComb.JoinComplex.matchSign
/--
info: 'TopComb.JoinComplex.matchSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.matchSign

#check TopComb.JoinComplex.matchSign_mul_self
/--
info: 'TopComb.JoinComplex.matchSign_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.matchSign_mul_self

#check TopComb.JoinComplex.arcD_up
/--
info: 'TopComb.JoinComplex.arcD_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_up

#check TopComb.JoinComplex.arcPart
/--
info: 'TopComb.JoinComplex.arcPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcPart

#check TopComb.JoinComplex.arcD_arcPart
/--
info: 'TopComb.JoinComplex.arcD_arcPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_arcPart

#check TopComb.JoinComplex.exists_sub_arcD
/--
info: 'TopComb.JoinComplex.exists_sub_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_sub_arcD

#check TopComb.JoinComplex.eq_zero_of_arcD
/--
info: 'TopComb.JoinComplex.eq_zero_of_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_arcD

#check TopComb.JoinComplex.ArcPicture.IsLow.not_isLow_up
/--
info: 'TopComb.JoinComplex.ArcPicture.IsLow.not_isLow_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsLow.not_isLow_up

#check TopComb.JoinComplex.Cohomologous
/--
info: 'TopComb.JoinComplex.Cohomologous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous

#check TopComb.JoinComplex.Cohomologous.refl
/--
info: 'TopComb.JoinComplex.Cohomologous.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.refl

#check TopComb.JoinComplex.Cohomologous.symm
/--
info: 'TopComb.JoinComplex.Cohomologous.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.symm

#check TopComb.JoinComplex.Cohomologous.trans
/--
info: 'TopComb.JoinComplex.Cohomologous.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.trans

#check TopComb.JoinComplex.Cohomologous.zsmul
/--
info: 'TopComb.JoinComplex.Cohomologous.zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.zsmul

#check TopComb.JoinComplex.Cohomologous.add
/--
info: 'TopComb.JoinComplex.Cohomologous.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.add

#check TopComb.JoinComplex.Cohomologous.sum
/--
info: 'TopComb.JoinComplex.Cohomologous.sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.sum

#check TopComb.JoinComplex.cohomologous_of_suppCob_eq
/--
info: 'TopComb.JoinComplex.cohomologous_of_suppCob_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_of_suppCob_eq

#check TopComb.JoinComplex.sum_patternCochain_of_notMem
/--
info: 'TopComb.JoinComplex.sum_patternCochain_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_patternCochain_of_notMem

#check TopComb.JoinComplex.sum_patternCochain_of_mem
/--
info: 'TopComb.JoinComplex.sum_patternCochain_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_patternCochain_of_mem

#check TopComb.JoinComplex.splitCochain
/--
info: 'TopComb.JoinComplex.splitCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.splitCochain

#check TopComb.JoinComplex.sizeBetween
/--
info: 'TopComb.JoinComplex.sizeBetween' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBetween

#check TopComb.JoinComplex.splitCochain_step
/--
info: 'TopComb.JoinComplex.splitCochain_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.splitCochain_step

#check TopComb.JoinComplex.cohomologous_arcCochain
/--
info: 'TopComb.JoinComplex.cohomologous_arcCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_arcCochain

#check TopComb.JoinComplex.cut_totalCob_of_supported
/--
info: 'TopComb.JoinComplex.cut_totalCob_of_supported' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_totalCob_of_supported

#check TopComb.JoinComplex.enlargeExponent
/--
info: 'TopComb.JoinComplex.enlargeExponent' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.enlargeExponent

#check TopComb.JoinComplex.neg_one_pow_patternBefore
/--
info: 'TopComb.JoinComplex.neg_one_pow_patternBefore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_patternBefore

#check TopComb.JoinComplex.cut_totalCob_arcCochain
/--
info: 'TopComb.JoinComplex.cut_totalCob_arcCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_totalCob_arcCochain

#check TopComb.JoinComplex.disjoint_of_mem_cyclePlus
/--
info: 'TopComb.JoinComplex.disjoint_of_mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.disjoint_of_mem_cyclePlus

#check TopComb.JoinComplex.ne_univ_of_mem_cyclePlus
/--
info: 'TopComb.JoinComplex.ne_univ_of_mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ne_univ_of_mem_cyclePlus

#check TopComb.JoinComplex.arcCochain_eq_zero
/--
info: 'TopComb.JoinComplex.arcCochain_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochain_eq_zero

#check TopComb.JoinComplex.moveExponent
/--
info: 'TopComb.JoinComplex.moveExponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.moveExponent

#check TopComb.JoinComplex.neg_one_pow_moveExponent_zero
/--
info: 'TopComb.JoinComplex.neg_one_pow_moveExponent_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_moveExponent_zero

#check TopComb.JoinComplex.cohomologous_arcCochain_sub_one
/--
info: 'TopComb.JoinComplex.cohomologous_arcCochain_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_arcCochain_sub_one

#check TopComb.JoinComplex.cohomologous_arcRoot
/--
info: 'TopComb.JoinComplex.cohomologous_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_arcRoot

#check TopComb.JoinComplex.cohomologous_image_arcRoot
/--
info: 'TopComb.JoinComplex.cohomologous_image_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_image_arcRoot

#check TopComb.JoinComplex.HasArcDegree.eq_zero_of_reps
/--
info: 'TopComb.JoinComplex.HasArcDegree.eq_zero_of_reps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.eq_zero_of_reps

#check TopComb.JoinComplex.exists_isFull_cocycle
/--
info: 'TopComb.JoinComplex.exists_isFull_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isFull_cocycle

#check TopComb.JoinComplex.exists_isFull_arcD
/--
info: 'TopComb.JoinComplex.exists_isFull_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isFull_arcD

#check TopComb.JoinComplex.arcDLinear
/--
info: 'TopComb.JoinComplex.arcDLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcDLinear

#check TopComb.JoinComplex.IsUpClosed
/--
info: 'TopComb.JoinComplex.IsUpClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsUpClosed

#check TopComb.JoinComplex.isUpClosed_isFull
/--
info: 'TopComb.JoinComplex.isUpClosed_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isUpClosed_isFull

#check TopComb.JoinComplex.isUpClosed_true
/--
info: 'TopComb.JoinComplex.isUpClosed_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isUpClosed_true

#check TopComb.JoinComplex.arcCochains
/--
info: 'TopComb.JoinComplex.arcCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochains

#check TopComb.JoinComplex.mem_arcCochains
/--
info: 'TopComb.JoinComplex.mem_arcCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcCochains

#check TopComb.JoinComplex.arcD_mem_arcCochains
/--
info: 'TopComb.JoinComplex.arcD_mem_arcCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_mem_arcCochains

#check TopComb.JoinComplex.arcCochainsD
/--
info: 'TopComb.JoinComplex.arcCochainsD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochainsD

#check TopComb.JoinComplex.arcSubcomplex
/--
info: 'TopComb.JoinComplex.arcSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcSubcomplex

#check TopComb.JoinComplex.arcSubcomplex_d
/--
info: 'TopComb.JoinComplex.arcSubcomplex_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcSubcomplex_d

#check TopComb.JoinComplex.arcSubcomplex_d_apply
/--
info: 'TopComb.JoinComplex.arcSubcomplex_d_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcSubcomplex_d_apply

#check TopComb.JoinComplex.exists_arcSubcomplex_d_prev
/--
info: 'TopComb.JoinComplex.exists_arcSubcomplex_d_prev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_arcSubcomplex_d_prev

#check TopComb.JoinComplex.propCocycles
/--
info: 'TopComb.JoinComplex.propCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.propCocycles

#check TopComb.JoinComplex.propCocyclesIncl
/--
info: 'TopComb.JoinComplex.propCocyclesIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.propCocyclesIncl

#check TopComb.JoinComplex.d_propCocyclesIncl
/--
info: 'TopComb.JoinComplex.d_propCocyclesIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_propCocyclesIncl

#check TopComb.JoinComplex.arcClass
/--
info: 'TopComb.JoinComplex.arcClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcClass

#check TopComb.JoinComplex.surjective_arcClass
/--
info: 'TopComb.JoinComplex.surjective_arcClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.surjective_arcClass

#check TopComb.JoinComplex.arcClass_eq_zero_iff
/--
info: 'TopComb.JoinComplex.arcClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcClass_eq_zero_iff

#check TopComb.JoinComplex.arcInclusion
/--
info: 'TopComb.JoinComplex.arcInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcInclusion

#check TopComb.JoinComplex.arcRowComplex
/--
info: 'TopComb.JoinComplex.arcRowComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRowComplex

#check TopComb.JoinComplex.fullArcComplex
/--
info: 'TopComb.JoinComplex.fullArcComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullArcComplex

#check TopComb.JoinComplex.fullArcInclusion
/--
info: 'TopComb.JoinComplex.fullArcInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullArcInclusion

#check TopComb.JoinComplex.quasiIso_fullArcInclusion
/--
info: 'TopComb.JoinComplex.quasiIso_fullArcInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.quasiIso_fullArcInclusion

#check TopComb.JoinComplex.nonempty_secondEntry_equiv_homology
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_equiv_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_equiv_homology

#check TopComb.JoinComplex.neg_one_pow_smul_of_add_self
/--
info: 'TopComb.JoinComplex.neg_one_pow_smul_of_add_self' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_smul_of_add_self

#check TopComb.JoinComplex.exists_cohomologous_insert_arcRoot
/--
info: 'TopComb.JoinComplex.exists_cohomologous_insert_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_cohomologous_insert_arcRoot

#check TopComb.JoinComplex.exists_cohomologous_arcRoot
/--
info: 'TopComb.JoinComplex.exists_cohomologous_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_cohomologous_arcRoot

#check TopComb.JoinComplex.cohomologous_arcRoot_of_add_self
/--
info: 'TopComb.JoinComplex.cohomologous_arcRoot_of_add_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_arcRoot_of_add_self

#check TopComb.JoinComplex.cohomologous_zero_or_insert_arcRoot
/--
info: 'TopComb.JoinComplex.cohomologous_zero_or_insert_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_zero_or_insert_arcRoot

#check TopComb.JoinComplex.cohomologous_zero_of_not_injOn
/--
info: 'TopComb.JoinComplex.cohomologous_zero_of_not_injOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_zero_of_not_injOn

#check TopComb.JoinComplex.neg_one_pow_arcSign
/--
info: 'TopComb.JoinComplex.neg_one_pow_arcSign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_arcSign

#check TopComb.JoinComplex.arcIncidence_add_right
/--
info: 'TopComb.JoinComplex.arcIncidence_add_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcIncidence_add_right

#check TopComb.JoinComplex.arcIncidence_add_left
/--
info: 'TopComb.JoinComplex.arcIncidence_add_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcIncidence_add_left

#check TopComb.JoinComplex.enlargeExponent_zero
/--
info: 'TopComb.JoinComplex.enlargeExponent_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.enlargeExponent_zero

#check TopComb.JoinComplex.lt_last_iff
/--
info: 'TopComb.JoinComplex.lt_last_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.lt_last_iff

#check TopComb.JoinComplex.enlargeExponent_last
/--
info: 'TopComb.JoinComplex.enlargeExponent_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.enlargeExponent_last

#check TopComb.JoinComplex.enlargeExponent_add_one
/--
info: 'TopComb.JoinComplex.enlargeExponent_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.enlargeExponent_add_one

#check TopComb.JoinComplex.sizeBetween_last
/--
info: 'TopComb.JoinComplex.sizeBetween_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBetween_last

#check TopComb.JoinComplex.arcWeight
/--
info: 'TopComb.JoinComplex.arcWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcWeight

#check TopComb.JoinComplex.ArcPicture.IsFull.exists_gap
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.exists_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.exists_gap

#check TopComb.JoinComplex.even_weight_iff
/--
info: 'TopComb.JoinComplex.even_weight_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.even_weight_iff

#check TopComb.JoinComplex.sum_arcWeight_mul_arcIncidence
/--
info: 'TopComb.JoinComplex.sum_arcWeight_mul_arcIncidence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_arcWeight_mul_arcIncidence

#check TopComb.JoinComplex.val_add_one'
/--
info: 'TopComb.JoinComplex.val_add_one'' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.val_add_one'

#check TopComb.JoinComplex.val_sub_one'
/--
info: 'TopComb.JoinComplex.val_sub_one'' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.val_sub_one'

#check TopComb.JoinComplex.val_zero_sub_one
/--
info: 'TopComb.JoinComplex.val_zero_sub_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.val_zero_sub_one

#check TopComb.JoinComplex.card_leftEnds
/--
info: 'TopComb.JoinComplex.card_leftEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_leftEnds

#check TopComb.JoinComplex.ArcPicture.IsFull.card_gapStarts
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.card_gapStarts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.card_gapStarts

#check TopComb.JoinComplex.ArcPicture.IsFull.card_le
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.card_le

#check TopComb.JoinComplex.ArcPicture.IsFull.reps_nonempty
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.reps_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.reps_nonempty

#check TopComb.JoinComplex.of_movable_eq_empty
/--
info: 'TopComb.JoinComplex.of_movable_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.of_movable_eq_empty

#check TopComb.JoinComplex.criticalGaps
/--
info: 'TopComb.JoinComplex.criticalGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.criticalGaps

#check TopComb.JoinComplex.mem_criticalGaps
/--
info: 'TopComb.JoinComplex.mem_criticalGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_criticalGaps

#check TopComb.JoinComplex.card_criticalGaps
/--
info: 'TopComb.JoinComplex.card_criticalGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_criticalGaps

#check TopComb.JoinComplex.last_mem_gapStarts
/--
info: 'TopComb.JoinComplex.last_mem_gapStarts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.last_mem_gapStarts

#check TopComb.JoinComplex.gapStarts_eq_criticalGaps
/--
info: 'TopComb.JoinComplex.gapStarts_eq_criticalGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_eq_criticalGaps

#check TopComb.JoinComplex.notMem_iff_of_movable_eq_empty
/--
info: 'TopComb.JoinComplex.notMem_iff_of_movable_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.notMem_iff_of_movable_eq_empty

#check TopComb.JoinComplex.criticalTop
/--
info: 'TopComb.JoinComplex.criticalTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.criticalTop

#check TopComb.JoinComplex.criticalBelow
/--
info: 'TopComb.JoinComplex.criticalBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.criticalBelow

#check TopComb.JoinComplex.mem_criticalTop
/--
info: 'TopComb.JoinComplex.mem_criticalTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_criticalTop

#check TopComb.JoinComplex.mem_criticalBelow
/--
info: 'TopComb.JoinComplex.mem_criticalBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_criticalBelow

#check TopComb.JoinComplex.isSpread_criticalTop
/--
info: 'TopComb.JoinComplex.isSpread_criticalTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isSpread_criticalTop

#check TopComb.JoinComplex.isSpread_criticalBelow
/--
info: 'TopComb.JoinComplex.isSpread_criticalBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isSpread_criticalBelow

#check TopComb.JoinComplex.gapStarts_criticalTop
/--
info: 'TopComb.JoinComplex.gapStarts_criticalTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_criticalTop

#check TopComb.JoinComplex.gapStarts_criticalBelow
/--
info: 'TopComb.JoinComplex.gapStarts_criticalBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_criticalBelow

#check TopComb.JoinComplex.movable_eq_empty_of
/--
info: 'TopComb.JoinComplex.movable_eq_empty_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.movable_eq_empty_of

#check TopComb.JoinComplex.topPicture
/--
info: 'TopComb.JoinComplex.topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPicture

#check TopComb.JoinComplex.belowPicture
/--
info: 'TopComb.JoinComplex.belowPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.belowPicture

#check TopComb.JoinComplex.topPicture_isFull
/--
info: 'TopComb.JoinComplex.topPicture_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPicture_isFull

#check TopComb.JoinComplex.belowPicture_isFull
/--
info: 'TopComb.JoinComplex.belowPicture_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.belowPicture_isFull

#check TopComb.JoinComplex.card_topPicture
/--
info: 'TopComb.JoinComplex.card_topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_topPicture

#check TopComb.JoinComplex.card_belowPicture
/--
info: 'TopComb.JoinComplex.card_belowPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_belowPicture

#check TopComb.JoinComplex.topPicture_isCritical
/--
info: 'TopComb.JoinComplex.topPicture_isCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPicture_isCritical

#check TopComb.JoinComplex.belowPicture_isCritical
/--
info: 'TopComb.JoinComplex.belowPicture_isCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.belowPicture_isCritical

#check TopComb.JoinComplex.ArcPicture.IsCritical.eq_or_eq
/--
info: 'TopComb.JoinComplex.ArcPicture.IsCritical.eq_or_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsCritical.eq_or_eq

#check TopComb.JoinComplex.ArcPicture.IsFull.three_mul_le
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.three_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.three_mul_le

#check TopComb.JoinComplex.residueVerts
/--
info: 'TopComb.JoinComplex.residueVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residueVerts

#check TopComb.JoinComplex.mem_residueVerts
/--
info: 'TopComb.JoinComplex.mem_residueVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_residueVerts

#check TopComb.JoinComplex.val_add_one_mod
/--
info: 'TopComb.JoinComplex.val_add_one_mod' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.val_add_one_mod

#check TopComb.JoinComplex.isSpread_residueVerts
/--
info: 'TopComb.JoinComplex.isSpread_residueVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isSpread_residueVerts

#check TopComb.JoinComplex.gapStarts_residueVerts
/--
info: 'TopComb.JoinComplex.gapStarts_residueVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapStarts_residueVerts

#check TopComb.JoinComplex.residueVerts_ne_univ
/--
info: 'TopComb.JoinComplex.residueVerts_ne_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residueVerts_ne_univ

#check TopComb.JoinComplex.residuePicture
/--
info: 'TopComb.JoinComplex.residuePicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residuePicture

#check TopComb.JoinComplex.residuePicture_isFull
/--
info: 'TopComb.JoinComplex.residuePicture_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residuePicture_isFull

#check TopComb.JoinComplex.residuePicture_injective
/--
info: 'TopComb.JoinComplex.residuePicture_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residuePicture_injective

#check TopComb.JoinComplex.ArcPicture.IsFull.exists_eq_residuePicture
/--
info: 'TopComb.JoinComplex.ArcPicture.IsFull.exists_eq_residuePicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.IsFull.exists_eq_residuePicture

#check TopComb.JoinComplex.residuePicture_isCritical
/--
info: 'TopComb.JoinComplex.residuePicture_isCritical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.residuePicture_isCritical

#check TopComb.JoinComplex.card_residuePicture
/--
info: 'TopComb.JoinComplex.card_residuePicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_residuePicture

#check TopComb.JoinComplex.eq_univ_of_sub_one_mem
/--
info: 'TopComb.JoinComplex.eq_univ_of_sub_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_univ_of_sub_one_mem

#check TopComb.JoinComplex.arc_induction
/--
info: 'TopComb.JoinComplex.arc_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arc_induction

#check TopComb.JoinComplex.arcRoot
/--
info: 'TopComb.JoinComplex.arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot

#check TopComb.JoinComplex.exists_iterate_notMem
/--
info: 'TopComb.JoinComplex.exists_iterate_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_iterate_notMem

#check TopComb.JoinComplex.arcRoot_of_notMem
/--
info: 'TopComb.JoinComplex.arcRoot_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_of_notMem

#check TopComb.JoinComplex.arcRoot_of_mem
/--
info: 'TopComb.JoinComplex.arcRoot_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_of_mem

#check TopComb.JoinComplex.arcRoot_mem
/--
info: 'TopComb.JoinComplex.arcRoot_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_mem

#check TopComb.JoinComplex.arcRoot_sub_one_notMem
/--
info: 'TopComb.JoinComplex.arcRoot_sub_one_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_sub_one_notMem

#check TopComb.JoinComplex.arcRoot_of_mem_leftEnds
/--
info: 'TopComb.JoinComplex.arcRoot_of_mem_leftEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_of_mem_leftEnds

#check TopComb.JoinComplex.arcRoot_mem_leftEnds
/--
info: 'TopComb.JoinComplex.arcRoot_mem_leftEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_mem_leftEnds

#check TopComb.JoinComplex.arcRoot_arcRoot
/--
info: 'TopComb.JoinComplex.arcRoot_arcRoot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcRoot_arcRoot

#check TopComb.JoinComplex.markedSet
/--
info: 'TopComb.JoinComplex.markedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedSet

#check TopComb.JoinComplex.mem_markedSet
/--
info: 'TopComb.JoinComplex.mem_markedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_markedSet

#check TopComb.JoinComplex.markedSet_subset
/--
info: 'TopComb.JoinComplex.markedSet_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedSet_subset

#check TopComb.JoinComplex.sub_one_mem_markedSet
/--
info: 'TopComb.JoinComplex.sub_one_mem_markedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sub_one_mem_markedSet

#check TopComb.JoinComplex.subset_markedSet
/--
info: 'TopComb.JoinComplex.subset_markedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subset_markedSet

#check TopComb.JoinComplex.markedHull
/--
info: 'TopComb.JoinComplex.markedHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedHull

#check TopComb.JoinComplex.mem_markedHull
/--
info: 'TopComb.JoinComplex.mem_markedHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_markedHull

#check TopComb.JoinComplex.markedSet_subset_of_image
/--
info: 'TopComb.JoinComplex.markedSet_subset_of_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedSet_subset_of_image

#check TopComb.JoinComplex.image_arcRoot_eq
/--
info: 'TopComb.JoinComplex.image_arcRoot_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.image_arcRoot_eq

#check TopComb.JoinComplex.image_arcRoot_eq_self
/--
info: 'TopComb.JoinComplex.image_arcRoot_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.image_arcRoot_eq_self

#check TopComb.JoinComplex.markedSet_eq_of_notMem
/--
info: 'TopComb.JoinComplex.markedSet_eq_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.markedSet_eq_of_notMem

#check TopComb.Postnikov.subsingleton_H_of_isNConnected
/--
info: 'TopComb.Postnikov.subsingleton_H_of_isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Postnikov.subsingleton_H_of_isNConnected

#check TopComb.isConnBelow_homPlusComplex
/--
info: 'TopComb.isConnBelow_homPlusComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_homPlusComplex

#check TopComb.isConnBelow_indCx_cycleGraph
/--
info: 'TopComb.isConnBelow_indCx_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_indCx_cycleGraph

#check TopComb.JoinComplex.subsingleton_homology_cyclePlus
/--
info: 'TopComb.JoinComplex.subsingleton_homology_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_homology_cyclePlus

#check TopComb.JoinComplex.cycleOn
/--
info: 'TopComb.JoinComplex.cycleOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cycleOn

#check TopComb.JoinComplex.edgeSet
/--
info: 'TopComb.JoinComplex.edgeSet' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.edgeSet

#check TopComb.JoinComplex.val_one_of_two_le
/--
info: 'TopComb.JoinComplex.val_one_of_two_le' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.val_one_of_two_le

#check TopComb.JoinComplex.neighbour_mem_edgeSet
/--
info: 'TopComb.JoinComplex.neighbour_mem_edgeSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neighbour_mem_edgeSet

#check TopComb.JoinComplex.cohomologous_cycle_iff
/--
info: 'TopComb.JoinComplex.cohomologous_cycle_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_cycle_iff

#check TopComb.JoinComplex.cohomologous_zero_of_hom
/--
info: 'TopComb.JoinComplex.cohomologous_zero_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_zero_of_hom

#check TopComb.JoinComplex.eq_zero_of_cohomologous_of_even
/--
info: 'TopComb.JoinComplex.eq_zero_of_cohomologous_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_cohomologous_of_even

#check TopComb.JoinComplex.foldValue
/--
info: 'TopComb.JoinComplex.foldValue' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.foldValue

#check TopComb.JoinComplex.foldValue_add_one
/--
info: 'TopComb.JoinComplex.foldValue_add_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.foldValue_add_one

#check TopComb.JoinComplex.foldCycle
/--
info: 'TopComb.JoinComplex.foldCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.foldCycle

#check TopComb.JoinComplex.foldCycle_zero
/--
info: 'TopComb.JoinComplex.foldCycle_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.foldCycle_zero

#check TopComb.JoinComplex.foldCycle_one
/--
info: 'TopComb.JoinComplex.foldCycle_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.foldCycle_one

#check TopComb.JoinComplex.extendable
/--
info: 'TopComb.JoinComplex.extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.extendable

#check TopComb.JoinComplex.mem_extendable
/--
info: 'TopComb.JoinComplex.mem_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_extendable

#check TopComb.JoinComplex.update_clear_singleton_le
/--
info: 'TopComb.JoinComplex.update_clear_singleton_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.update_clear_singleton_le

#check TopComb.JoinComplex.clear_mem_extendable
/--
info: 'TopComb.JoinComplex.clear_mem_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_mem_extendable

#check TopComb.JoinComplex.FlagAt
/--
info: 'TopComb.JoinComplex.FlagAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.FlagAt

#check TopComb.JoinComplex.extVertex
/--
info: 'TopComb.JoinComplex.extVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.extVertex

#check TopComb.JoinComplex.update_extVertex_mem
/--
info: 'TopComb.JoinComplex.update_extVertex_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.update_extVertex_mem

#check TopComb.JoinComplex.clear_update
/--
info: 'TopComb.JoinComplex.clear_update' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_update

#check TopComb.JoinComplex.supp_update_insert
/--
info: 'TopComb.JoinComplex.supp_update_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_update_insert

#check TopComb.JoinComplex.eraseAt_update_insert
/--
info: 'TopComb.JoinComplex.eraseAt_update_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eraseAt_update_insert

#check TopComb.JoinComplex.suppCob_update_insert
/--
info: 'TopComb.JoinComplex.suppCob_update_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_update_insert

#check TopComb.JoinComplex.joinSign_mul_self
/--
info: 'TopComb.JoinComplex.joinSign_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinSign_mul_self

#check TopComb.JoinComplex.sum_sign_card_one
/--
info: 'TopComb.JoinComplex.sum_sign_card_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sum_sign_card_one

#check TopComb.JoinComplex.suppCob_insertAt_one
/--
info: 'TopComb.JoinComplex.suppCob_insertAt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_insertAt_one

#check TopComb.JoinComplex.hL_extendable
/--
info: 'TopComb.JoinComplex.hL_extendable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hL_extendable

#check TopComb.JoinComplex.restrictAt
/--
info: 'TopComb.JoinComplex.restrictAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.restrictAt

#check TopComb.JoinComplex.supported_restrictAt
/--
info: 'TopComb.JoinComplex.supported_restrictAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_restrictAt

#check TopComb.JoinComplex.eq_insertAt_restrictAt
/--
info: 'TopComb.JoinComplex.eq_insertAt_restrictAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_insertAt_restrictAt

#check TopComb.JoinComplex.exists_eq_insertAt_add
/--
info: 'TopComb.JoinComplex.exists_eq_insertAt_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_eq_insertAt_add

#check TopComb.JoinComplex.insertAt_injective
/--
info: 'TopComb.JoinComplex.insertAt_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_injective

#check TopComb.JoinComplex.exists_eq_suppCob_of_insertAt
/--
info: 'TopComb.JoinComplex.exists_eq_suppCob_of_insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_eq_suppCob_of_insertAt

#check TopComb.JoinComplex.supp_update_nonempty
/--
info: 'TopComb.JoinComplex.supp_update_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_update_nonempty

#check TopComb.JoinComplex.sizeBefore_clear_self
/--
info: 'TopComb.JoinComplex.sizeBefore_clear_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_clear_self

#check TopComb.JoinComplex.neg_one_pow_smul_self
/--
info: 'TopComb.JoinComplex.neg_one_pow_smul_self' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.neg_one_pow_smul_self

#check TopComb.JoinComplex.insertAt_cut
/--
info: 'TopComb.JoinComplex.insertAt_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_cut

#check TopComb.JoinComplex.insertAt_update
/--
info: 'TopComb.JoinComplex.insertAt_update' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_update

#check TopComb.JoinComplex.SphereAt
/--
info: 'TopComb.JoinComplex.SphereAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SphereAt

#check TopComb.JoinComplex.SphereAt.clear_mem
/--
info: 'TopComb.JoinComplex.SphereAt.clear_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SphereAt.clear_mem

#check TopComb.JoinComplex.SphereAt.update_mem
/--
info: 'TopComb.JoinComplex.SphereAt.update_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.SphereAt.update_mem

#check TopComb.JoinComplex.card_univ_erase
/--
info: 'TopComb.JoinComplex.card_univ_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_univ_erase

#check TopComb.JoinComplex.insert_eq_univ_iff
/--
info: 'TopComb.JoinComplex.insert_eq_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insert_eq_univ_iff

#check TopComb.JoinComplex.suppCob_insertAt_top
/--
info: 'TopComb.JoinComplex.suppCob_insertAt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_insertAt_top

#check TopComb.JoinComplex.suppCob_insert_isolated
/--
info: 'TopComb.JoinComplex.suppCob_insert_isolated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_insert_isolated

#check TopComb.JoinComplex.valueAtFactor
/--
info: 'TopComb.JoinComplex.valueAtFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAtFactor

#check TopComb.JoinComplex.supported_valueAtFactor
/--
info: 'TopComb.JoinComplex.supported_valueAtFactor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_valueAtFactor

#check TopComb.JoinComplex.singleton_ne_erase
/--
info: 'TopComb.JoinComplex.singleton_ne_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.singleton_ne_erase

#check TopComb.JoinComplex.card_ne_one_of_partner
/--
info: 'TopComb.JoinComplex.card_ne_one_of_partner' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_ne_one_of_partner

#check TopComb.JoinComplex.eq_insertAt_add_insertAt
/--
info: 'TopComb.JoinComplex.eq_insertAt_add_insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_insertAt_add_insertAt

#check TopComb.JoinComplex.insertAt_add_insertAt_injective
/--
info: 'TopComb.JoinComplex.insertAt_add_insertAt_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_add_insertAt_injective

#check TopComb.JoinComplex.exists_eq_insertAt_add_insertAt
/--
info: 'TopComb.JoinComplex.exists_eq_insertAt_add_insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_eq_insertAt_add_insertAt

#check TopComb.JoinComplex.exists_eq_suppCob_of_insertAt_add
/--
info: 'TopComb.JoinComplex.exists_eq_suppCob_of_insertAt_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_eq_suppCob_of_insertAt_add

#check TopComb.JoinComplex.valueAt_sub
/--
info: 'TopComb.JoinComplex.valueAt_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_sub

#check TopComb.JoinComplex.mem_natZ_one_iff
/--
info: 'TopComb.JoinComplex.mem_natZ_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_natZ_one_iff

#check TopComb.JoinComplex.firstClass
/--
info: 'TopComb.JoinComplex.firstClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstClass

#check TopComb.JoinComplex.firstClass_eq_zero_iff
/--
info: 'TopComb.JoinComplex.firstClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstClass_eq_zero_iff

#check TopComb.JoinComplex.arcCells
/--
info: 'TopComb.JoinComplex.arcCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCells

#check TopComb.JoinComplex.valueAt_arcCells
/--
info: 'TopComb.JoinComplex.valueAt_arcCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_arcCells

#check TopComb.JoinComplex.arcCells_mem_natZ
/--
info: 'TopComb.JoinComplex.arcCells_mem_natZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCells_mem_natZ

#check TopComb.JoinComplex.arcFirstClass
/--
info: 'TopComb.JoinComplex.arcFirstClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcFirstClass

#check TopComb.JoinComplex.bijective_arcFirstClass
/--
info: 'TopComb.JoinComplex.bijective_arcFirstClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.bijective_arcFirstClass

#check TopComb.JoinComplex.arcFirstPageEquiv
/--
info: 'TopComb.JoinComplex.arcFirstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcFirstPageEquiv

#check TopComb.JoinComplex.arcFirstPageEquiv_apply
/--
info: 'TopComb.JoinComplex.arcFirstPageEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcFirstPageEquiv_apply

#check TopComb.JoinComplex.d_arcFirstPageEquiv
/--
info: 'TopComb.JoinComplex.d_arcFirstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_arcFirstPageEquiv

#check TopComb.JoinComplex.mem_natZ_one_transferCochain
/--
info: 'TopComb.JoinComplex.mem_natZ_one_transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_natZ_one_transferCochain

#check TopComb.JoinComplex.firstClass_congr
/--
info: 'TopComb.JoinComplex.firstClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstClass_congr

#check TopComb.JoinComplex.firstClass_eq_zero_iff_transferCochain
/--
info: 'TopComb.JoinComplex.firstClass_eq_zero_iff_transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstClass_eq_zero_iff_transferCochain

#check TopComb.JoinComplex.exists_firstEntryEquiv
/--
info: 'TopComb.JoinComplex.exists_firstEntryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_firstEntryEquiv

#check TopComb.JoinComplex.firstEntryEquiv
/--
info: 'TopComb.JoinComplex.firstEntryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstEntryEquiv

#check TopComb.JoinComplex.firstEntryEquiv_firstClass
/--
info: 'TopComb.JoinComplex.firstEntryEquiv_firstClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.firstEntryEquiv_firstClass

#check TopComb.JoinComplex.d_firstEntryEquiv
/--
info: 'TopComb.JoinComplex.d_firstEntryEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_firstEntryEquiv

#check TopComb.JoinComplex.mem_cycleProper_iff_of_le
/--
info: 'TopComb.JoinComplex.mem_cycleProper_iff_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_cycleProper_iff_of_le

#check TopComb.JoinComplex.fullFirstPageEquiv
/--
info: 'TopComb.JoinComplex.fullFirstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullFirstPageEquiv

#check TopComb.JoinComplex.fullFirstPageEquiv_apply
/--
info: 'TopComb.JoinComplex.fullFirstPageEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullFirstPageEquiv_apply

#check TopComb.JoinComplex.d_fullFirstPageEquiv
/--
info: 'TopComb.JoinComplex.d_fullFirstPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.d_fullFirstPageEquiv

#check TopComb.JoinComplex.forwardDist
/--
info: 'TopComb.JoinComplex.forwardDist' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist

#check TopComb.JoinComplex.circularDist
/--
info: 'TopComb.JoinComplex.circularDist' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.circularDist

#check TopComb.JoinComplex.forwardDist_self
/--
info: 'TopComb.JoinComplex.forwardDist_self' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_self

#check TopComb.JoinComplex.forwardDist_of_ne
/--
info: 'TopComb.JoinComplex.forwardDist_of_ne' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_of_ne

#check TopComb.JoinComplex.forwardDist_le
/--
info: 'TopComb.JoinComplex.forwardDist_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_le

#check TopComb.JoinComplex.forwardDist_eq_add_one
/--
info: 'TopComb.JoinComplex.forwardDist_eq_add_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_eq_add_one

#check TopComb.JoinComplex.forwardDist_add_one
/--
info: 'TopComb.JoinComplex.forwardDist_add_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_add_one

#check TopComb.JoinComplex.forwardDist_add_two
/--
info: 'TopComb.JoinComplex.forwardDist_add_two' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.forwardDist_add_two

#check TopComb.JoinComplex.three_le_forwardDist_iff
/--
info: 'TopComb.JoinComplex.three_le_forwardDist_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.three_le_forwardDist_iff

#check TopComb.JoinComplex.IsBlock
/--
info: 'TopComb.JoinComplex.IsBlock' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsBlock

#check TopComb.JoinComplex.IsBlock.first_mem
/--
info: 'TopComb.JoinComplex.IsBlock.first_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsBlock.first_mem

#check TopComb.JoinComplex.IsBlock.last_mem
/--
info: 'TopComb.JoinComplex.IsBlock.last_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsBlock.last_mem

#check TopComb.JoinComplex.IsBlock.eq_or_eq
/--
info: 'TopComb.JoinComplex.IsBlock.eq_or_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsBlock.eq_or_eq

#check TopComb.JoinComplex.IsCircularCube
/--
info: 'TopComb.JoinComplex.IsCircularCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsCircularCube

#check TopComb.JoinComplex.isCircularCube_iff_circularDist
/--
info: 'TopComb.JoinComplex.isCircularCube_iff_circularDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCircularCube_iff_circularDist

#check TopComb.JoinComplex.cubeDim
/--
info: 'TopComb.JoinComplex.cubeDim' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeDim

#check TopComb.JoinComplex.IsCubeFacet
/--
info: 'TopComb.JoinComplex.IsCubeFacet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsCubeFacet

#check TopComb.JoinComplex.IsCubeFacet.isCircularCube
/--
info: 'TopComb.JoinComplex.IsCubeFacet.isCircularCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsCubeFacet.isCircularCube

#check TopComb.JoinComplex.CircularCube
/--
info: 'TopComb.JoinComplex.CircularCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.CircularCube

#check TopComb.JoinComplex.cubeBoundary
/--
info: 'TopComb.JoinComplex.cubeBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeBoundary

#check TopComb.JoinComplex.gapOf
/--
info: 'TopComb.JoinComplex.gapOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapOf

#check TopComb.JoinComplex.gapCube
/--
info: 'TopComb.JoinComplex.gapCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapCube

#check TopComb.JoinComplex.cubeVerts
/--
info: 'TopComb.JoinComplex.cubeVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeVerts

#check TopComb.JoinComplex.notMem_cubeVerts
/--
info: 'TopComb.JoinComplex.notMem_cubeVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.notMem_cubeVerts

#check TopComb.JoinComplex.exists_isBlock_gapOf
/--
info: 'TopComb.JoinComplex.exists_isBlock_gapOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isBlock_gapOf

#check TopComb.JoinComplex.notMem_of_mem_gapOf
/--
info: 'TopComb.JoinComplex.notMem_of_mem_gapOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.notMem_of_mem_gapOf

#check TopComb.JoinComplex.eq_of_mem_gapOf
/--
info: 'TopComb.JoinComplex.eq_of_mem_gapOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_of_mem_gapOf

#check TopComb.JoinComplex.isCircularCube_gapCube
/--
info: 'TopComb.JoinComplex.isCircularCube_gapCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCircularCube_gapCube

#check TopComb.JoinComplex.gapCube_cubeVerts
/--
info: 'TopComb.JoinComplex.gapCube_cubeVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.gapCube_cubeVerts

#check TopComb.JoinComplex.card_cubeVerts
/--
info: 'TopComb.JoinComplex.card_cubeVerts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_cubeVerts

#check TopComb.JoinComplex.cubeVerts_facet
/--
info: 'TopComb.JoinComplex.cubeVerts_facet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeVerts_facet

#check TopComb.JoinComplex.exists_isEnlargement_iff
/--
info: 'TopComb.JoinComplex.exists_isEnlargement_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isEnlargement_iff

#check TopComb.JoinComplex.fullArcCubeEquiv
/--
info: 'TopComb.JoinComplex.fullArcCubeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullArcCubeEquiv

#check TopComb.JoinComplex.fullArcCubeEquiv_apply
/--
info: 'TopComb.JoinComplex.fullArcCubeEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullArcCubeEquiv_apply

#check TopComb.JoinComplex.card_verts_add_cubeDim
/--
info: 'TopComb.JoinComplex.card_verts_add_cubeDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_verts_add_cubeDim

#check TopComb.JoinComplex.cubeChains
/--
info: 'TopComb.JoinComplex.cubeChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeChains

#check TopComb.JoinComplex.cubeBoundary_mem_cubeChains
/--
info: 'TopComb.JoinComplex.cubeBoundary_mem_cubeChains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeBoundary_mem_cubeChains

#check TopComb.JoinComplex.ofCubeChain
/--
info: 'TopComb.JoinComplex.ofCubeChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofCubeChain

#check TopComb.JoinComplex.ofCubeChain_of_mem
/--
info: 'TopComb.JoinComplex.ofCubeChain_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofCubeChain_of_mem

#check TopComb.JoinComplex.ofCubeChain_of_not
/--
info: 'TopComb.JoinComplex.ofCubeChain_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofCubeChain_of_not

#check TopComb.JoinComplex.ofCubeChain_mem
/--
info: 'TopComb.JoinComplex.ofCubeChain_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofCubeChain_mem

#check TopComb.JoinComplex.ofCubeChain_cubeBoundary
/--
info: 'TopComb.JoinComplex.ofCubeChain_cubeBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ofCubeChain_cubeBoundary

#check TopComb.JoinComplex.cubeChainsEquiv
/--
info: 'TopComb.JoinComplex.cubeChainsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeChainsEquiv

#check TopComb.JoinComplex.cubeChainsEquiv_cubeBoundary
/--
info: 'TopComb.JoinComplex.cubeChainsEquiv_cubeBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cubeChainsEquiv_cubeBoundary

#check TopComb.JoinComplex.IsPattern
/--
info: 'TopComb.JoinComplex.IsPattern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsPattern

#check TopComb.JoinComplex.patternCochain
/--
info: 'TopComb.JoinComplex.patternCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternCochain

#check TopComb.JoinComplex.supported_patternCochain
/--
info: 'TopComb.JoinComplex.supported_patternCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_patternCochain

#check TopComb.JoinComplex.patternCochain_apply
/--
info: 'TopComb.JoinComplex.patternCochain_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternCochain_apply

#check TopComb.JoinComplex.patternCochain_of_pattern
/--
info: 'TopComb.JoinComplex.patternCochain_of_pattern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternCochain_of_pattern

#check TopComb.JoinComplex.patternCochain_of_not
/--
info: 'TopComb.JoinComplex.patternCochain_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternCochain_of_not

#check TopComb.JoinComplex.patternCochain_congr_complex
/--
info: 'TopComb.JoinComplex.patternCochain_congr_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternCochain_congr_complex

#check TopComb.JoinComplex.patternBefore
/--
info: 'TopComb.JoinComplex.patternBefore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.patternBefore

#check TopComb.JoinComplex.sizeBefore_of_isPattern
/--
info: 'TopComb.JoinComplex.sizeBefore_of_isPattern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_of_isPattern

#check TopComb.JoinComplex.isPattern_clear
/--
info: 'TopComb.JoinComplex.isPattern_clear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isPattern_clear

#check TopComb.JoinComplex.isPattern_clear_insert
/--
info: 'TopComb.JoinComplex.isPattern_clear_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isPattern_clear_insert

#check TopComb.JoinComplex.sizeBefore_clear_eq
/--
info: 'TopComb.JoinComplex.sizeBefore_clear_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_clear_eq

#check TopComb.JoinComplex.insertAt_one_patternCochain
/--
info: 'TopComb.JoinComplex.insertAt_one_patternCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_one_patternCochain

#check TopComb.JoinComplex.insertAt_eq_patternCochain
/--
info: 'TopComb.JoinComplex.insertAt_eq_patternCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_eq_patternCochain

#check TopComb.JoinComplex.arcCochain
/--
info: 'TopComb.JoinComplex.arcCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCochain

#check TopComb.JoinComplex.supported_arcCochain
/--
info: 'TopComb.JoinComplex.supported_arcCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_arcCochain

#check TopComb.JoinComplex.HasArcBasis
/--
info: 'TopComb.JoinComplex.HasArcBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcBasis

#check TopComb.JoinComplex.HasArcBasis.congr
/--
info: 'TopComb.JoinComplex.HasArcBasis.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcBasis.congr

#check TopComb.JoinComplex.hasArcBasis_empty
/--
info: 'TopComb.JoinComplex.hasArcBasis_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasArcBasis_empty

#check TopComb.JoinComplex.HasArcBasis.insert_one
/--
info: 'TopComb.JoinComplex.HasArcBasis.insert_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcBasis.insert_one

#check TopComb.JoinComplex.HasArcBasis.insert_sphere
/--
info: 'TopComb.JoinComplex.HasArcBasis.insert_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcBasis.insert_sphere

#check TopComb.JoinComplex.cycleGraph_adj_iff
/--
info: 'TopComb.JoinComplex.cycleGraph_adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cycleGraph_adj_iff

#check TopComb.JoinComplex.cyclePlus
/--
info: 'TopComb.JoinComplex.cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cyclePlus

#check TopComb.JoinComplex.mem_cyclePlus
/--
info: 'TopComb.JoinComplex.mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_cyclePlus

#check TopComb.JoinComplex.leftEnds
/--
info: 'TopComb.JoinComplex.leftEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.leftEnds

#check TopComb.JoinComplex.mem_leftEnds
/--
info: 'TopComb.JoinComplex.mem_leftEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_leftEnds

#check TopComb.JoinComplex.leftEnds_subset
/--
info: 'TopComb.JoinComplex.leftEnds_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.leftEnds_subset

#check TopComb.JoinComplex.eq_univ_of_add_one_mem
/--
info: 'TopComb.JoinComplex.eq_univ_of_add_one_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_univ_of_add_one_mem

#check TopComb.JoinComplex.fin_one_ne_zero
/--
info: 'TopComb.JoinComplex.fin_one_ne_zero' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_one_ne_zero

#check TopComb.JoinComplex.fin_one_add_one_ne_zero
/--
info: 'TopComb.JoinComplex.fin_one_add_one_ne_zero' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fin_one_add_one_ne_zero

#check TopComb.JoinComplex.update_mem_cyclePlus
/--
info: 'TopComb.JoinComplex.update_mem_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.update_mem_cyclePlus

#check TopComb.JoinComplex.flagAt_cyclePlus
/--
info: 'TopComb.JoinComplex.flagAt_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.flagAt_cyclePlus

#check TopComb.JoinComplex.hasArcBasis_cyclePlus
/--
info: 'TopComb.JoinComplex.hasArcBasis_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasArcBasis_cyclePlus

#check TopComb.IsCob
/--
info: 'TopComb.IsCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCob

#check TopComb.IsCob.map
/--
info: 'TopComb.IsCob.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCob.map

#check TopComb.isCob_zsmul_iff
/--
info: 'TopComb.isCob_zsmul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCob_zsmul_iff

#check TopComb.cocycleClass
/--
info: 'TopComb.cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleClass

#check TopComb.cocycleClass_eq_zero_iff
/--
info: 'TopComb.cocycleClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cocycleClass_eq_zero_iff

#check TopComb.homologyMap_cocycleClass
/--
info: 'TopComb.homologyMap_cocycleClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_cocycleClass

#check TopComb.d_map_eq_zero
/--
info: 'TopComb.d_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_map_eq_zero

#check TopComb.HomComplex.HomSp.isCob_comapCochains_of_comp
/--
info: 'TopComb.HomComplex.HomSp.isCob_comapCochains_of_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isCob_comapCochains_of_comp

#check TopComb.ProductComplex.IsPointCell
/--
info: 'TopComb.ProductComplex.IsPointCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.IsPointCell

#check TopComb.ProductComplex.IsPointCell.card_eq
/--
info: 'TopComb.ProductComplex.IsPointCell.card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.IsPointCell.card_eq

#check TopComb.ProductComplex.IsPointCell.dim_eq
/--
info: 'TopComb.ProductComplex.IsPointCell.dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.IsPointCell.dim_eq

#check TopComb.ProductComplex.pointCochain
/--
info: 'TopComb.ProductComplex.pointCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointCochain

#check TopComb.ProductComplex.pointCochain_of_mem
/--
info: 'TopComb.ProductComplex.pointCochain_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointCochain_of_mem

#check TopComb.ProductComplex.pointCochain_of_not
/--
info: 'TopComb.ProductComplex.pointCochain_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.pointCochain_of_not

#check TopComb.ProductComplex.exists_eq_pointCochain
/--
info: 'TopComb.ProductComplex.exists_eq_pointCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_eq_pointCochain

#check TopComb.ProductComplex.exists_comapCochain_pointCochain
/--
info: 'TopComb.ProductComplex.exists_comapCochain_pointCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.exists_comapCochain_pointCochain

#check TopComb.JoinComplex.cohomologous_arcCochain_iff
/--
info: 'TopComb.JoinComplex.cohomologous_arcCochain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cohomologous_arcCochain_iff

#check TopComb.JoinComplex.valueAt_coboundary
/--
info: 'TopComb.JoinComplex.valueAt_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_coboundary

#check TopComb.JoinComplex.valueAt_comp_val
/--
info: 'TopComb.JoinComplex.valueAt_comp_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_comp_val

#check TopComb.JoinComplex.hasLevel_level_valueAt
/--
info: 'TopComb.JoinComplex.hasLevel_level_valueAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_level_valueAt

#check TopComb.JoinComplex.valueAt_zero
/--
info: 'TopComb.JoinComplex.valueAt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_zero

#check TopComb.JoinComplex.level_cellCob_of_lt
/--
info: 'TopComb.JoinComplex.level_cellCob_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_cellCob_of_lt

#check TopComb.JoinComplex.level_succ_cellCob_of_lt
/--
info: 'TopComb.JoinComplex.level_succ_cellCob_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_succ_cellCob_of_lt

#check TopComb.JoinComplex.cellCob_smul
/--
info: 'TopComb.JoinComplex.cellCob_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_smul

#check TopComb.JoinComplex.level_smul
/--
info: 'TopComb.JoinComplex.level_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_smul

#check TopComb.JoinComplex.LevelCohomologous.smul
/--
info: 'TopComb.JoinComplex.LevelCohomologous.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.smul

#check TopComb.JoinComplex.LevelCohomologous.exists_sizePart
/--
info: 'TopComb.JoinComplex.LevelCohomologous.exists_sizePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.exists_sizePart

#check TopComb.JoinComplex.mem_suppFiltration_iff
/--
info: 'TopComb.JoinComplex.mem_suppFiltration_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_suppFiltration_iff

#check TopComb.JoinComplex.suppEntry
/--
info: 'TopComb.JoinComplex.suppEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppEntry

#check TopComb.JoinComplex.secondClass
/--
info: 'TopComb.JoinComplex.secondClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass

#check TopComb.JoinComplex.mem_natZ_two_iff
/--
info: 'TopComb.JoinComplex.mem_natZ_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_natZ_two_iff

#check TopComb.JoinComplex.secondClass_eq_zero_iff
/--
info: 'TopComb.JoinComplex.secondClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass_eq_zero_iff

#check TopComb.JoinComplex.secondClass_eq_zero_iff_of_zero
/--
info: 'TopComb.JoinComplex.secondClass_eq_zero_iff_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass_eq_zero_iff_of_zero

#check TopComb.JoinComplex.secondEntry
/--
info: 'TopComb.JoinComplex.secondEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondEntry

#check TopComb.JoinComplex.exists_picSum_arcD
/--
info: 'TopComb.JoinComplex.exists_picSum_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_picSum_arcD

#check TopComb.JoinComplex.Represents
/--
info: 'TopComb.JoinComplex.Represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Represents

#check TopComb.JoinComplex.Represents.add
/--
info: 'TopComb.JoinComplex.Represents.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Represents.add

#check TopComb.JoinComplex.picSum_smul
/--
info: 'TopComb.JoinComplex.picSum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.picSum_smul

#check TopComb.JoinComplex.Represents.smul
/--
info: 'TopComb.JoinComplex.Represents.smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Represents.smul

#check TopComb.JoinComplex.exists_levelCohomologous_of_mem_natZ
/--
info: 'TopComb.JoinComplex.exists_levelCohomologous_of_mem_natZ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_levelCohomologous_of_mem_natZ

#check TopComb.JoinComplex.exists_represents
/--
info: 'TopComb.JoinComplex.exists_represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_represents

#check TopComb.JoinComplex.exists_represents_of_arcD_eq_zero
/--
info: 'TopComb.JoinComplex.exists_represents_of_arcD_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_represents_of_arcD_eq_zero

#check TopComb.JoinComplex.secondClass_eq_zero_iff_arcD
/--
info: 'TopComb.JoinComplex.secondClass_eq_zero_iff_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass_eq_zero_iff_arcD

#check TopComb.JoinComplex.represents_zero_iff
/--
info: 'TopComb.JoinComplex.represents_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.represents_zero_iff

#check TopComb.JoinComplex.arcD_smul
/--
info: 'TopComb.JoinComplex.arcD_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_smul

#check TopComb.JoinComplex.arcCocycles
/--
info: 'TopComb.JoinComplex.arcCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcCocycles

#check TopComb.JoinComplex.mem_arcCocycles
/--
info: 'TopComb.JoinComplex.mem_arcCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_arcCocycles

#check TopComb.JoinComplex.exists_arcCocycles_secondEntry
/--
info: 'TopComb.JoinComplex.exists_arcCocycles_secondEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_arcCocycles_secondEntry

#check TopComb.JoinComplex.nonempty_ker_signDefect_equiv
/--
info: 'TopComb.JoinComplex.nonempty_ker_signDefect_equiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_ker_signDefect_equiv

#check TopComb.JoinComplex.nonempty_coker_signDefect_equiv
/--
info: 'TopComb.JoinComplex.nonempty_coker_signDefect_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_coker_signDefect_equiv

#check TopComb.JoinComplex.subsingleton_ker_signDefect_int
/--
info: 'TopComb.JoinComplex.subsingleton_ker_signDefect_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_ker_signDefect_int

#check TopComb.JoinComplex.nonempty_coker_signDefect_int
/--
info: 'TopComb.JoinComplex.nonempty_coker_signDefect_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_coker_signDefect_int

#check TopComb.JoinComplex.nonempty_fullEntry_zero_zero
/--
info: 'TopComb.JoinComplex.nonempty_fullEntry_zero_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_fullEntry_zero_zero

#check TopComb.JoinComplex.nonempty_fullEntry_below
/--
info: 'TopComb.JoinComplex.nonempty_fullEntry_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_fullEntry_below

#check TopComb.JoinComplex.nonempty_fullEntry_top
/--
info: 'TopComb.JoinComplex.nonempty_fullEntry_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_fullEntry_top

#check TopComb.JoinComplex.nonempty_fullEntry_residue
/--
info: 'TopComb.JoinComplex.nonempty_fullEntry_residue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_fullEntry_residue

#check TopComb.JoinComplex.subsingleton_fullEntry_of_le
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_of_le

#check TopComb.JoinComplex.subsingleton_fullEntry_of_ne
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_of_ne

#check TopComb.JoinComplex.subsingleton_suppEntry_of_homology
/--
info: 'TopComb.JoinComplex.subsingleton_suppEntry_of_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_suppEntry_of_homology

#check TopComb.JoinComplex.level_cellCob_congr
/--
info: 'TopComb.JoinComplex.level_cellCob_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_cellCob_congr

#check TopComb.JoinComplex.HasLevel.congr
/--
info: 'TopComb.JoinComplex.HasLevel.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.congr

#check TopComb.JoinComplex.LevelCohomologous.congr
/--
info: 'TopComb.JoinComplex.LevelCohomologous.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.congr

#check TopComb.JoinComplex.HasLevel.zsmul
/--
info: 'TopComb.JoinComplex.HasLevel.zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.zsmul

#check TopComb.JoinComplex.LevelCohomologous.cellCob_succ
/--
info: 'TopComb.JoinComplex.LevelCohomologous.cellCob_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.cellCob_succ

#check TopComb.JoinComplex.topPicture_one_verts
/--
info: 'TopComb.JoinComplex.topPicture_one_verts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPicture_one_verts

#check TopComb.JoinComplex.topPicture_one_reps
/--
info: 'TopComb.JoinComplex.topPicture_one_reps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.topPicture_one_reps

#check TopComb.JoinComplex.level_cellCob_topPicture
/--
info: 'TopComb.JoinComplex.level_cellCob_topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_cellCob_topPicture

#check TopComb.JoinComplex.mem_cyclePlus_iff_of_card_eq
/--
info: 'TopComb.JoinComplex.mem_cyclePlus_iff_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_cyclePlus_iff_of_card_eq

#check TopComb.JoinComplex.subsingleton_fullEntry_of_forall
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_of_forall

#check TopComb.JoinComplex.mem_range_signDefect_of_subsingleton
/--
info: 'TopComb.JoinComplex.mem_range_signDefect_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_range_signDefect_of_subsingleton

#check TopComb.JoinComplex.subsingleton_fullEntry_five
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_five

#check TopComb.JoinComplex.subsingleton_fullEntry_edge
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_edge

#check TopComb.JoinComplex.transferCochain
/--
info: 'TopComb.JoinComplex.transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.transferCochain

#check TopComb.JoinComplex.valueAt_transferCochain
/--
info: 'TopComb.JoinComplex.valueAt_transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.valueAt_transferCochain

#check TopComb.JoinComplex.mem_natZ_transferCochain
/--
info: 'TopComb.JoinComplex.mem_natZ_transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_natZ_transferCochain

#check TopComb.JoinComplex.secondClass_eq_zero_iff_transferCochain
/--
info: 'TopComb.JoinComplex.secondClass_eq_zero_iff_transferCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass_eq_zero_iff_transferCochain

#check TopComb.JoinComplex.secondClass_congr
/--
info: 'TopComb.JoinComplex.secondClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.secondClass_congr

#check TopComb.JoinComplex.exists_suppEntry_map
/--
info: 'TopComb.JoinComplex.exists_suppEntry_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_suppEntry_map

#check TopComb.JoinComplex.nonempty_suppEntry_equiv
/--
info: 'TopComb.JoinComplex.nonempty_suppEntry_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_suppEntry_equiv

#check TopComb.JoinComplex.fullEntry
/--
info: 'TopComb.JoinComplex.fullEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.fullEntry

#check TopComb.JoinComplex.mem_cyclePlus_iff_of_card
/--
info: 'TopComb.JoinComplex.mem_cyclePlus_iff_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_cyclePlus_iff_of_card

#check TopComb.JoinComplex.nonempty_fullEntry_equiv
/--
info: 'TopComb.JoinComplex.nonempty_fullEntry_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_fullEntry_equiv

#check TopComb.JoinComplex.exists_fullEntry_map
/--
info: 'TopComb.JoinComplex.exists_fullEntry_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_fullEntry_map

#check TopComb.JoinComplex.subsingleton_fullEntry
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry

#check TopComb.JoinComplex.exists_vertex_cyclePlus
/--
info: 'TopComb.JoinComplex.exists_vertex_cyclePlus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_vertex_cyclePlus

#check TopComb.JoinComplex.subsingleton_fullEntry_last_zero
/--
info: 'TopComb.JoinComplex.subsingleton_fullEntry_last_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_fullEntry_last_zero

#check TopComb.JoinComplex.IsReduced
/--
info: 'TopComb.JoinComplex.IsReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsReduced

#check TopComb.JoinComplex.exists_isReduced
/--
info: 'TopComb.JoinComplex.exists_isReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isReduced

#check TopComb.JoinComplex.exists_isReduced_arcD
/--
info: 'TopComb.JoinComplex.exists_isReduced_arcD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_isReduced_arcD

#check TopComb.JoinComplex.exists_extension
/--
info: 'TopComb.JoinComplex.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_extension

#check TopComb.JoinComplex.IsReduced.ext
/--
info: 'TopComb.JoinComplex.IsReduced.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsReduced.ext

#check TopComb.JoinComplex.isReduced_zero
/--
info: 'TopComb.JoinComplex.isReduced_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isReduced_zero

#check TopComb.JoinComplex.ArcPicture.card_verts_add_card_reps_le
/--
info: 'TopComb.JoinComplex.ArcPicture.card_verts_add_card_reps_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.ArcPicture.card_verts_add_card_reps_le

#check TopComb.JoinComplex.eq_zero_of_not_isFull
/--
info: 'TopComb.JoinComplex.eq_zero_of_not_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.eq_zero_of_not_isFull

#check TopComb.JoinComplex.IsReduced.eq_zero_of_not_isFull
/--
info: 'TopComb.JoinComplex.IsReduced.eq_zero_of_not_isFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsReduced.eq_zero_of_not_isFull

#check TopComb.JoinComplex.arcD_topPicture
/--
info: 'TopComb.JoinComplex.arcD_topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.arcD_topPicture

#check TopComb.JoinComplex.subsingleton_secondEntry
/--
info: 'TopComb.JoinComplex.subsingleton_secondEntry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_secondEntry

#check TopComb.JoinComplex.reducedCocycles
/--
info: 'TopComb.JoinComplex.reducedCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.reducedCocycles

#check TopComb.JoinComplex.mem_reducedCocycles
/--
info: 'TopComb.JoinComplex.mem_reducedCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.mem_reducedCocycles

#check TopComb.JoinComplex.nonempty_reducedCocycles_equiv
/--
info: 'TopComb.JoinComplex.nonempty_reducedCocycles_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_reducedCocycles_equiv

#check TopComb.JoinComplex.nonempty_secondEntry_equiv_pi
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_equiv_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_equiv_pi

#check TopComb.JoinComplex.signDefect
/--
info: 'TopComb.JoinComplex.signDefect' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect

#check TopComb.JoinComplex.signDefect_apply
/--
info: 'TopComb.JoinComplex.signDefect_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect_apply

#check TopComb.JoinComplex.signDefect_of_even
/--
info: 'TopComb.JoinComplex.signDefect_of_even' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect_of_even

#check TopComb.JoinComplex.signDefect_of_odd
/--
info: 'TopComb.JoinComplex.signDefect_of_odd' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect_of_odd

#check TopComb.JoinComplex.signDefect_of_two_eq_zero
/--
info: 'TopComb.JoinComplex.signDefect_of_two_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.signDefect_of_two_eq_zero

#check TopComb.JoinComplex.card_reps_eq
/--
info: 'TopComb.JoinComplex.card_reps_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_reps_eq

#check TopComb.JoinComplex.hasArcDegree_single_topPicture
/--
info: 'TopComb.JoinComplex.hasArcDegree_single_topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasArcDegree_single_topPicture

#check TopComb.JoinComplex.HasArcDegree.arcD_eq_zero_of_top
/--
info: 'TopComb.JoinComplex.HasArcDegree.arcD_eq_zero_of_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasArcDegree.arcD_eq_zero_of_top

#check TopComb.JoinComplex.IsReduced.eq_single_topPicture
/--
info: 'TopComb.JoinComplex.IsReduced.eq_single_topPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.IsReduced.eq_single_topPicture

#check TopComb.JoinComplex.exists_sub_arcD_eq_single
/--
info: 'TopComb.JoinComplex.exists_sub_arcD_eq_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_sub_arcD_eq_single

#check TopComb.JoinComplex.exists_arcD_eq_single_iff
/--
info: 'TopComb.JoinComplex.exists_arcD_eq_single_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.exists_arcD_eq_single_iff

#check TopComb.JoinComplex.nonempty_secondEntry_top
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_top

#check TopComb.JoinComplex.nonempty_secondEntry_below
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_below' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_below

#check TopComb.JoinComplex.nonempty_secondEntry_residue
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_residue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_residue

#check TopComb.JoinComplex.subsingleton_secondEntry_of_row
/--
info: 'TopComb.JoinComplex.subsingleton_secondEntry_of_row' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_secondEntry_of_row

#check TopComb.JoinComplex.subsingleton_secondEntry_of_not_dvd
/--
info: 'TopComb.JoinComplex.subsingleton_secondEntry_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_secondEntry_of_not_dvd

#check TopComb.JoinComplex.compl_singleton_nonempty
/--
info: 'TopComb.JoinComplex.compl_singleton_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.compl_singleton_nonempty

#check TopComb.JoinComplex.pointPicture
/--
info: 'TopComb.JoinComplex.pointPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.pointPicture

#check TopComb.JoinComplex.copointPicture
/--
info: 'TopComb.JoinComplex.copointPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.copointPicture

#check TopComb.JoinComplex.card_pointPicture
/--
info: 'TopComb.JoinComplex.card_pointPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_pointPicture

#check TopComb.JoinComplex.card_copointPicture
/--
info: 'TopComb.JoinComplex.card_copointPicture' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.card_copointPicture

#check TopComb.JoinComplex.isCritical_and_reps_iff
/--
info: 'TopComb.JoinComplex.isCritical_and_reps_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.isCritical_and_reps_iff

#check TopComb.JoinComplex.nonempty_secondEntry_zero_zero
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_zero_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_zero_zero

#check TopComb.JoinComplex.nonempty_secondEntry_last_zero
/--
info: 'TopComb.JoinComplex.nonempty_secondEntry_last_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.nonempty_secondEntry_last_zero

#check TopComb.JoinComplex.subsingleton_secondEntry_zero
/--
info: 'TopComb.JoinComplex.subsingleton_secondEntry_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.subsingleton_secondEntry_zero

#check TopComb.exists_sub_eq_zero_of_matching
/--
info: 'TopComb.exists_sub_eq_zero_of_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sub_eq_zero_of_matching

#check TopComb.eq_zero_of_matching
/--
info: 'TopComb.eq_zero_of_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_matching

#check TopComb.JoinComplex.totalCob
/--
info: 'TopComb.JoinComplex.totalCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.totalCob

#check TopComb.JoinComplex.totalCob_apply
/--
info: 'TopComb.JoinComplex.totalCob_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.totalCob_apply

#check TopComb.JoinComplex.totalCob_eq_sum
/--
info: 'TopComb.JoinComplex.totalCob_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.totalCob_eq_sum

#check TopComb.JoinComplex.totalCob_totalCob
/--
info: 'TopComb.JoinComplex.totalCob_totalCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.totalCob_totalCob

#check TopComb.JoinComplex.cut
/--
info: 'TopComb.JoinComplex.cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut

#check TopComb.JoinComplex.cut_of_mem
/--
info: 'TopComb.JoinComplex.cut_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_of_mem

#check TopComb.JoinComplex.cut_of_not
/--
info: 'TopComb.JoinComplex.cut_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_of_not

#check TopComb.JoinComplex.Supported
/--
info: 'TopComb.JoinComplex.Supported' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported

#check TopComb.JoinComplex.supported_cut
/--
info: 'TopComb.JoinComplex.supported_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_cut

#check TopComb.JoinComplex.Supported.add
/--
info: 'TopComb.JoinComplex.Supported.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported.add

#check TopComb.JoinComplex.Supported.neg
/--
info: 'TopComb.JoinComplex.Supported.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported.neg

#check TopComb.JoinComplex.Supported.sub
/--
info: 'TopComb.JoinComplex.Supported.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported.sub

#check TopComb.JoinComplex.supported_zero
/--
info: 'TopComb.JoinComplex.supported_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_zero

#check TopComb.JoinComplex.Supported.zsmul
/--
info: 'TopComb.JoinComplex.Supported.zsmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported.zsmul

#check TopComb.JoinComplex.supported_sum
/--
info: 'TopComb.JoinComplex.supported_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_sum

#check TopComb.JoinComplex.cut_eq_self
/--
info: 'TopComb.JoinComplex.cut_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_eq_self

#check TopComb.JoinComplex.Supported.congr
/--
info: 'TopComb.JoinComplex.Supported.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Supported.congr

#check TopComb.JoinComplex.cut_congr
/--
info: 'TopComb.JoinComplex.cut_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_congr

#check TopComb.JoinComplex.suppCob
/--
info: 'TopComb.JoinComplex.suppCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob

#check TopComb.JoinComplex.supported_suppCob
/--
info: 'TopComb.JoinComplex.supported_suppCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_suppCob

#check TopComb.JoinComplex.suppCob_apply
/--
info: 'TopComb.JoinComplex.suppCob_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_apply

#check TopComb.JoinComplex.suppCob_of_not
/--
info: 'TopComb.JoinComplex.suppCob_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_of_not

#check TopComb.JoinComplex.suppCob_congr
/--
info: 'TopComb.JoinComplex.suppCob_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_congr

#check TopComb.JoinComplex.supp_eraseAt_subset
/--
info: 'TopComb.JoinComplex.supp_eraseAt_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_eraseAt_subset

#check TopComb.JoinComplex.suppCob_suppCob
/--
info: 'TopComb.JoinComplex.suppCob_suppCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_suppCob

#check TopComb.JoinComplex.sizeBefore
/--
info: 'TopComb.JoinComplex.sizeBefore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore

#check TopComb.JoinComplex.joinSign_eq
/--
info: 'TopComb.JoinComplex.joinSign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.joinSign_eq

#check TopComb.JoinComplex.clear
/--
info: 'TopComb.JoinComplex.clear' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear

#check TopComb.JoinComplex.clear_self
/--
info: 'TopComb.JoinComplex.clear_self' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_self

#check TopComb.JoinComplex.clear_of_ne
/--
info: 'TopComb.JoinComplex.clear_of_ne' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_of_ne

#check TopComb.JoinComplex.clear_le
/--
info: 'TopComb.JoinComplex.clear_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_le

#check TopComb.JoinComplex.supp_clear
/--
info: 'TopComb.JoinComplex.supp_clear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supp_clear

#check TopComb.JoinComplex.clear_eraseAt
/--
info: 'TopComb.JoinComplex.clear_eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_eraseAt

#check TopComb.JoinComplex.clear_eraseAt_self
/--
info: 'TopComb.JoinComplex.clear_eraseAt_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.clear_eraseAt_self

#check TopComb.JoinComplex.sizeBefore_eraseAt_self
/--
info: 'TopComb.JoinComplex.sizeBefore_eraseAt_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_eraseAt_self

#check TopComb.JoinComplex.sizeBefore_eraseAt
/--
info: 'TopComb.JoinComplex.sizeBefore_eraseAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_eraseAt

#check TopComb.JoinComplex.sizeBefore_eraseAt_of_gt
/--
info: 'TopComb.JoinComplex.sizeBefore_eraseAt_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_eraseAt_of_gt

#check TopComb.JoinComplex.sizeBefore_clear_of_lt
/--
info: 'TopComb.JoinComplex.sizeBefore_clear_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_clear_of_lt

#check TopComb.JoinComplex.sizeBefore_clear_of_gt
/--
info: 'TopComb.JoinComplex.sizeBefore_clear_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizeBefore_clear_of_gt

#check TopComb.JoinComplex.insertFun
/--
info: 'TopComb.JoinComplex.insertFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertFun

#check TopComb.JoinComplex.insertAt
/--
info: 'TopComb.JoinComplex.insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt

#check TopComb.JoinComplex.supported_insertAt
/--
info: 'TopComb.JoinComplex.supported_insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.supported_insertAt

#check TopComb.JoinComplex.insertAt_apply
/--
info: 'TopComb.JoinComplex.insertAt_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_apply

#check TopComb.JoinComplex.insertAt_of_not
/--
info: 'TopComb.JoinComplex.insertAt_of_not' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.insertAt_of_not

#check TopComb.JoinComplex.suppCob_insertAt
/--
info: 'TopComb.JoinComplex.suppCob_insertAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.suppCob_insertAt

#check TopComb.JoinComplex.Cohomologous.congr
/--
info: 'TopComb.JoinComplex.Cohomologous.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.Cohomologous.congr

#check TopComb.JoinComplex.cellCob
/--
info: 'TopComb.JoinComplex.cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob

#check TopComb.JoinComplex.cellCob_of_mem
/--
info: 'TopComb.JoinComplex.cellCob_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_of_mem

#check TopComb.JoinComplex.cellCob_of_notMem
/--
info: 'TopComb.JoinComplex.cellCob_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_of_notMem

#check TopComb.JoinComplex.cellCob_cellCob
/--
info: 'TopComb.JoinComplex.cellCob_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_cellCob

#check TopComb.JoinComplex.HasLevel
/--
info: 'TopComb.JoinComplex.HasLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel

#check TopComb.JoinComplex.level
/--
info: 'TopComb.JoinComplex.level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level

#check TopComb.JoinComplex.level_of_eq
/--
info: 'TopComb.JoinComplex.level_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_of_eq

#check TopComb.JoinComplex.level_of_ne
/--
info: 'TopComb.JoinComplex.level_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_of_ne

#check TopComb.JoinComplex.hasLevel_level
/--
info: 'TopComb.JoinComplex.hasLevel_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_level

#check TopComb.JoinComplex.hasLevel_level_cellCob
/--
info: 'TopComb.JoinComplex.hasLevel_level_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_level_cellCob

#check TopComb.JoinComplex.hasLevel_zero
/--
info: 'TopComb.JoinComplex.hasLevel_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.hasLevel_zero

#check TopComb.JoinComplex.HasLevel.add
/--
info: 'TopComb.JoinComplex.HasLevel.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.add

#check TopComb.JoinComplex.HasLevel.neg
/--
info: 'TopComb.JoinComplex.HasLevel.neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.neg

#check TopComb.JoinComplex.HasLevel.sub
/--
info: 'TopComb.JoinComplex.HasLevel.sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.sub

#check TopComb.JoinComplex.HasLevel.level_eq
/--
info: 'TopComb.JoinComplex.HasLevel.level_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.level_eq

#check TopComb.JoinComplex.level_cut
/--
info: 'TopComb.JoinComplex.level_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_cut

#check TopComb.JoinComplex.cut_cellCob
/--
info: 'TopComb.JoinComplex.cut_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cut_cellCob

#check TopComb.JoinComplex.HasLevel.ext
/--
info: 'TopComb.JoinComplex.HasLevel.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.ext

#check TopComb.JoinComplex.cellCob_eq_level_add_level
/--
info: 'TopComb.JoinComplex.cellCob_eq_level_add_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.cellCob_eq_level_add_level

#check TopComb.JoinComplex.level_cellCob_level_cellCob
/--
info: 'TopComb.JoinComplex.level_cellCob_level_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.level_cellCob_level_cellCob

#check TopComb.JoinComplex.LevelCohomologous
/--
info: 'TopComb.JoinComplex.LevelCohomologous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous

#check TopComb.JoinComplex.LevelCohomologous.symm
/--
info: 'TopComb.JoinComplex.LevelCohomologous.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.symm

#check TopComb.JoinComplex.LevelCohomologous.trans
/--
info: 'TopComb.JoinComplex.LevelCohomologous.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.trans

#check TopComb.JoinComplex.LevelCohomologous.add
/--
info: 'TopComb.JoinComplex.LevelCohomologous.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.LevelCohomologous.add

#check TopComb.JoinComplex.levelCohomologous_iff
/--
info: 'TopComb.JoinComplex.levelCohomologous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.levelCohomologous_iff

#check TopComb.JoinComplex.sizePart
/--
info: 'TopComb.JoinComplex.sizePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart

#check TopComb.JoinComplex.sizePart_of_eq
/--
info: 'TopComb.JoinComplex.sizePart_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_of_eq

#check TopComb.JoinComplex.sizePart_of_ne
/--
info: 'TopComb.JoinComplex.sizePart_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_of_ne

#check TopComb.JoinComplex.sizePart_eq_self
/--
info: 'TopComb.JoinComplex.sizePart_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_eq_self

#check TopComb.JoinComplex.sizePart_level
/--
info: 'TopComb.JoinComplex.sizePart_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_level

#check TopComb.JoinComplex.sizePart_cellCob
/--
info: 'TopComb.JoinComplex.sizePart_cellCob' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.sizePart_cellCob

#check TopComb.JoinComplex.HasLevel.sizePart
/--
info: 'TopComb.JoinComplex.HasLevel.sizePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinComplex.HasLevel.sizePart
