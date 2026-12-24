module

import TopComb.Shelling.BooleanLattice
import TopComb.Shelling.Cohomology
import TopComb.Shelling.EulerCharacteristic

/-! Nonpure shellings: homotopy type, cohomology, induced subcomplexes, rank selection. -/

#check TopComb.FaceLabeling.isShelling_iff
/--
info: 'TopComb.FaceLabeling.isShelling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.isShelling_iff

#check TopComb.FaceLabeling.isShelling_iff_exists_opposite
/--
info: 'TopComb.FaceLabeling.isShelling_iff_exists_opposite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.isShelling_iff_exists_opposite

#check TopComb.FaceLabeling.injective_and_isMax_iff
/--
info: 'TopComb.FaceLabeling.injective_and_isMax_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.injective_and_isMax_iff

#check TopComb.FaceLabeling.isShellable_iff_of_orderIso
/--
info: 'TopComb.FaceLabeling.isShellable_iff_of_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.isShellable_iff_of_orderIso

#check TopComb.FaceLabeling.IsShelling.isSpanning_iff
/--
info: 'TopComb.FaceLabeling.IsShelling.isSpanning_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isSpanning_iff

#check TopComb.FaceLabeling.IsShelling.existsUnique_interval
/--
info: 'TopComb.FaceLabeling.IsShelling.existsUnique_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.existsUnique_interval

#check TopComb.FaceLabeling.IsShelling.comp_equiv
/--
info: 'TopComb.FaceLabeling.IsShelling.comp_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.comp_equiv

#check TopComb.FaceLabeling.IsShelling.exists_spanning_last
/--
info: 'TopComb.FaceLabeling.IsShelling.exists_spanning_last' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.exists_spanning_last

#check TopComb.FaceLabeling.IsShelling.isShellable
/--
info: 'TopComb.FaceLabeling.IsShelling.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isShellable

#check TopComb.isNonpureShellingOrder_iff_isShelling
/--
info: 'TopComb.isNonpureShellingOrder_iff_isShelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellingOrder_iff_isShelling

#check TopComb.isNonpureShellable_iff_isShellable
/--
info: 'TopComb.isNonpureShellable_iff_isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_iff_isShellable

#check TopComb.isShellable_ofComplex_iff
/--
info: 'TopComb.isShellable_ofComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_ofComplex_iff

#check TopComb.isShellingOrder_iff_isNonpureShellingOrder
/--
info: 'TopComb.isShellingOrder_iff_isNonpureShellingOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellingOrder_iff_isNonpureShellingOrder

#check TopComb.isShellable_iff_isNonpureShellable
/--
info: 'TopComb.isShellable_iff_isNonpureShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_iff_isNonpureShellable

#check TopComb.isNonpureShellable_orderComplex_of_chains
/--
info: 'TopComb.isNonpureShellable_orderComplex_of_chains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_of_chains

#check TopComb.isNonpureShellable_orderComplex_iff
/--
info: 'TopComb.isNonpureShellable_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_iff

#check TopComb.isNonpureShellable_orderComplex_congr
/--
info: 'TopComb.isNonpureShellable_orderComplex_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_congr

#check TopComb.FaceLabeling.IsShelling.isAcyclic_patch_iff
/--
info: 'TopComb.FaceLabeling.IsShelling.isAcyclic_patch_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isAcyclic_patch_iff

#check TopComb.FaceLabeling.IsShelling.isAcyclic_matching
/--
info: 'TopComb.FaceLabeling.IsShelling.isAcyclic_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isAcyclic_matching

#check TopComb.FaceLabeling.IsShelling.mem_critical_matching
/--
info: 'TopComb.FaceLabeling.IsShelling.mem_critical_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.mem_critical_matching

#check TopComb.FaceLabeling.IsShelling.exists_isAcyclic
/--
info: 'TopComb.FaceLabeling.IsShelling.exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.exists_isAcyclic

#check TopComb.FaceLabeling.IsShelling.collapsesTo_vertex
/--
info: 'TopComb.FaceLabeling.IsShelling.collapsesTo_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.collapsesTo_vertex

#check TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanningSubcomplex
/--
info: 'TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanningSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanningSubcomplex

#check TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge
/--
info: 'TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge

#check TopComb.collapsible_nonspanningComplex
/--
info: 'TopComb.collapsible_nonspanningComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsible_nonspanningComplex

#check TopComb.contractibleSpace_nonspanningComplex
/--
info: 'TopComb.contractibleSpace_nonspanningComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_nonspanningComplex

#check TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_poly
/--
info: 'TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_poly

#check TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_realization
/--
info: 'TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_realization' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_realization

#check TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_nerve
/--
info: 'TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_nerve

#check TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_space
/--
info: 'TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge_space

#check TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanning_space
/--
info: 'TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanning_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.contractibleSpace_nonspanning_space

#check TopComb.IsNonpureShellable.exists_homotopyEquiv_sphereWedge
/--
info: 'TopComb.IsNonpureShellable.exists_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellable.exists_homotopyEquiv_sphereWedge

#check TopComb.eq_const_of_isAcyclic
/--
info: 'TopComb.eq_const_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_const_of_isAcyclic

#check TopComb.exists_cellCobd_eq_of_isAcyclic
/--
info: 'TopComb.exists_cellCobd_eq_of_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cellCobd_eq_of_isAcyclic

#check TopComb.FaceLabeling.IsShelling.spanningCohomologyEquiv
/--
info: 'TopComb.FaceLabeling.IsShelling.spanningCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.spanningCohomologyEquiv

#check TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis
/--
info: 'TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis

#check TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis_apply
/--
info: 'TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.spanningCohomologyBasis_apply

#check TopComb.FaceLabeling.IsShelling.finrank_reducedCellCohomology
/--
info: 'TopComb.FaceLabeling.IsShelling.finrank_reducedCellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.finrank_reducedCellCohomology

#check TopComb.FaceLabeling.IsShelling.subsingleton_reducedCellCohomology
/--
info: 'TopComb.FaceLabeling.IsShelling.subsingleton_reducedCellCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.subsingleton_reducedCellCohomology

#check TopComb.FaceLabeling.IsShelling.free_cohomology
/--
info: 'TopComb.FaceLabeling.IsShelling.free_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.free_cohomology

#check TopComb.FaceLabeling.IsShelling.complexCohomologyBasis_apply
/--
info: 'TopComb.FaceLabeling.IsShelling.complexCohomologyBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.complexCohomologyBasis_apply

#check TopComb.FaceLabeling.IsShelling.free_complexCohomology
/--
info: 'TopComb.FaceLabeling.IsShelling.free_complexCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.free_complexCohomology

#check TopComb.FaceLabeling.IsShelling.free_singularCohomology
/--
info: 'TopComb.FaceLabeling.IsShelling.free_singularCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.free_singularCohomology

#check TopComb.PosetMatching.finsum_eq_critical
/--
info: 'TopComb.PosetMatching.finsum_eq_critical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.finsum_eq_critical

#check TopComb.FaceLabeling.IsShelling.finsum_eq
/--
info: 'TopComb.FaceLabeling.IsShelling.finsum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.finsum_eq

#check TopComb.FaceLabeling.IsShelling.reducedEulerChar_eq
/--
info: 'TopComb.FaceLabeling.IsShelling.reducedEulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.reducedEulerChar_eq

#check TopComb.FaceLabeling.IsShelling.ncard_spanning
/--
info: 'TopComb.FaceLabeling.IsShelling.ncard_spanning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.ncard_spanning

#check TopComb.FaceLabeling.IsShelling.reducedTrispEulerChar_eq
/--
info: 'TopComb.FaceLabeling.IsShelling.reducedTrispEulerChar_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.reducedTrispEulerChar_eq

#check TopComb.FaceLabeling.IsShelling.mu_bot_top_eq
/--
info: 'TopComb.FaceLabeling.IsShelling.mu_bot_top_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.mu_bot_top_eq

#check TopComb.FaceLabeling.isShelling_traces
/--
info: 'TopComb.FaceLabeling.isShelling_traces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.isShelling_traces

#check TopComb.FaceLabeling.IsShelling.isRelevant_iff
/--
info: 'TopComb.FaceLabeling.IsShelling.isRelevant_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isRelevant_iff

#check TopComb.FaceLabeling.IsShelling.isShelling_induced
/--
info: 'TopComb.FaceLabeling.IsShelling.isShelling_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShelling.isShelling_induced

#check TopComb.FaceLabeling.IsShellable.induced
/--
info: 'TopComb.FaceLabeling.IsShellable.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.IsShellable.induced

#check TopComb.FaceLabeling.TracesMaximal.hasExchange
/--
info: 'TopComb.FaceLabeling.TracesMaximal.hasExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.TracesMaximal.hasExchange

#check TopComb.IsNonpureShellable.restrict
/--
info: 'TopComb.IsNonpureShellable.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellable.restrict

#check TopComb.IsNonpureShellable.restrict_of_maximal
/--
info: 'TopComb.IsNonpureShellable.restrict_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellable.restrict_of_maximal

#check TopComb.IsNonpureShellingOrder.filter
/--
info: 'TopComb.IsNonpureShellingOrder.filter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellingOrder.filter

#check TopComb.FaceLabeling.tracesMaximal_of_rank
/--
info: 'TopComb.FaceLabeling.tracesMaximal_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.tracesMaximal_of_rank

#check TopComb.FaceLabeling.hasExchange_of_rank
/--
info: 'TopComb.FaceLabeling.hasExchange_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceLabeling.hasExchange_of_rank

#check TopComb.IsNonpureShellingOrder.filter_rank
/--
info: 'TopComb.IsNonpureShellingOrder.filter_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellingOrder.filter_rank

#check TopComb.IsNonpureShellable.rankSelection
/--
info: 'TopComb.IsNonpureShellable.rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonpureShellable.rankSelection

#check TopComb.AcyclicCat.isShellable_nerve_rankSelection
/--
info: 'TopComb.AcyclicCat.isShellable_nerve_rankSelection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isShellable_nerve_rankSelection

#check TopComb.AcyclicCat.tracesMaximal_nerve
/--
info: 'TopComb.AcyclicCat.tracesMaximal_nerve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.tracesMaximal_nerve

#check TopComb.AcyclicCat.isShelling_nerve_fullSubcategory
/--
info: 'TopComb.AcyclicCat.isShelling_nerve_fullSubcategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isShelling_nerve_fullSubcategory

#check TopComb.isNonpureShellable_orderComplex_finset
/--
info: 'TopComb.isNonpureShellable_orderComplex_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_finset

#check TopComb.isNonpureShellable_orderComplex_card_mem
/--
info: 'TopComb.isNonpureShellable_orderComplex_card_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonpureShellable_orderComplex_card_mem
