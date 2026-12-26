module

import TopComb.Laplacian.Overview

/-!
# Axiom audit for the combinatorial Laplacians of simplicial complexes

The modules `TopComb.Laplacian.*`: the combinatorial Hodge theorem, Garland's method, the trickling
down theorem, the spectral bounds for flag complexes, the simplicial matrix tree theorem and Kalai's
formula. Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.Laplacian.harmonicEquiv
/--
info: 'TopComb.Laplacian.harmonicEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.harmonicEquiv

#check TopComb.Laplacian.hodge_decomposition
/--
info: 'TopComb.Laplacian.hodge_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hodge_decomposition

#check TopComb.Laplacian.eigenspaceGramEquiv
/--
info: 'TopComb.Laplacian.eigenspaceGramEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenspaceGramEquiv

#check TopComb.Laplacian.finrank_eigenspace_hodge
/--
info: 'TopComb.Laplacian.finrank_eigenspace_hodge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_eigenspace_hodge

#check TopComb.Laplacian.hasEigenvalue_up_iff_down
/--
info: 'TopComb.Laplacian.hasEigenvalue_up_iff_down' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasEigenvalue_up_iff_down

#check TopComb.Laplacian.hasEigenvalue_laplacian_iff
/--
info: 'TopComb.Laplacian.hasEigenvalue_laplacian_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasEigenvalue_laplacian_iff

#check TopComb.Laplacian.finrank_eigenspace_laplacian
/--
info: 'TopComb.Laplacian.finrank_eigenspace_laplacian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_eigenspace_laplacian

#check TopComb.Laplacian.cohomologyEquiv
/--
info: 'TopComb.Laplacian.cohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.cohomologyEquiv

#check TopComb.Laplacian.hodgeEquiv
/--
info: 'TopComb.Laplacian.hodgeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hodgeEquiv

#check TopComb.Laplacian.finrank_ker_laplacian
/--
info: 'TopComb.Laplacian.finrank_ker_laplacian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_ker_laplacian

#check TopComb.Laplacian.hZero_iff_ker_laplacian
/--
info: 'TopComb.Laplacian.hZero_iff_ker_laplacian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_iff_ker_laplacian

#check TopComb.Laplacian.HasSpectralBound.hZero_rat
/--
info: 'TopComb.Laplacian.HasSpectralBound.hZero_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.HasSpectralBound.hZero_rat

#check TopComb.Laplacian.redHomEquivSingular
/--
info: 'TopComb.Laplacian.redHomEquivSingular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.redHomEquivSingular

#check TopComb.Laplacian.finrank_ker_laplacian_singular
/--
info: 'TopComb.Laplacian.finrank_ker_laplacian_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.finrank_ker_laplacian_singular

#check TopComb.Laplacian.up_vertex
/--
info: 'TopComb.Laplacian.up_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.up_vertex

#check TopComb.Laplacian.laplacian_vertex
/--
info: 'TopComb.Laplacian.laplacian_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.laplacian_vertex

#check TopComb.Laplacian.hasSpectralBound_vertex_iff
/--
info: 'TopComb.Laplacian.hasSpectralBound_vertex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasSpectralBound_vertex_iff

#check TopComb.Laplacian.laplacian_simplex
/--
info: 'TopComb.Laplacian.laplacian_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.laplacian_simplex

#check TopComb.Laplacian.eigenvalue_le_sum
/--
info: 'TopComb.Laplacian.eigenvalue_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.eigenvalue_le_sum

#check TopComb.Laplacian.laplacian_joinProd
/--
info: 'TopComb.Laplacian.laplacian_joinProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.laplacian_joinProd

#check TopComb.Laplacian.hasEigenvalue_laplacian_join_iff
/--
info: 'TopComb.Laplacian.hasEigenvalue_laplacian_join_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasEigenvalue_laplacian_join_iff

#check TopComb.Laplacian.garland_inequality
/--
info: 'TopComb.Laplacian.garland_inequality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.garland_inequality

#check TopComb.Laplacian.le_eigenvalue_up
/--
info: 'TopComb.Laplacian.le_eigenvalue_up' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.le_eigenvalue_up

#check TopComb.Laplacian.hasSpectralBound_of_linkGap
/--
info: 'TopComb.Laplacian.hasSpectralBound_of_linkGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasSpectralBound_of_linkGap

#check TopComb.Laplacian.hZero_of_linkGap
/--
info: 'TopComb.Laplacian.hZero_of_linkGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_linkGap

#check TopComb.Laplacian.hZero_of_linkGap_topWeight
/--
info: 'TopComb.Laplacian.hZero_of_linkGap_topWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_linkGap_topWeight

#check TopComb.Laplacian.WeightedGraph.hasGap_of_local
/--
info: 'TopComb.Laplacian.WeightedGraph.hasGap_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.WeightedGraph.hasGap_of_local

#check TopComb.Laplacian.hasGap_linkWeight_of_insert
/--
info: 'TopComb.Laplacian.hasGap_linkWeight_of_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasGap_linkWeight_of_insert

#check TopComb.Laplacian.hasGap_linkWeight_of_codim
/--
info: 'TopComb.Laplacian.hasGap_linkWeight_of_codim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasGap_linkWeight_of_codim

#check TopComb.Laplacian.hZero_of_codimTwo_gap
/--
info: 'TopComb.Laplacian.hZero_of_codimTwo_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_codimTwo_gap

#check TopComb.Laplacian.HasSpectralBound.succ
/--
info: 'TopComb.Laplacian.HasSpectralBound.succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.HasSpectralBound.succ

#check TopComb.Laplacian.HasSpectralBound.choose
/--
info: 'TopComb.Laplacian.HasSpectralBound.choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.HasSpectralBound.choose

#check TopComb.Laplacian.hZero_of_spectralBound
/--
info: 'TopComb.Laplacian.hZero_of_spectralBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_spectralBound

#check TopComb.Laplacian.hasSpectralBound_of_degree
/--
info: 'TopComb.Laplacian.hasSpectralBound_of_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasSpectralBound_of_degree

#check TopComb.Laplacian.hZero_cliqueFaces_of_lapGap
/--
info: 'TopComb.Laplacian.hZero_cliqueFaces_of_lapGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_cliqueFaces_of_lapGap

#check TopComb.Laplacian.acyc_indep_of_eigenvalue
/--
info: 'TopComb.Laplacian.acyc_indep_of_eigenvalue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.acyc_indep_of_eigenvalue

#check TopComb.Laplacian.acyc_indep_of_degree
/--
info: 'TopComb.Laplacian.acyc_indep_of_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.acyc_indep_of_degree

#check TopComb.Laplacian.acyc_indep_of_packing
/--
info: 'TopComb.Laplacian.acyc_indep_of_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.acyc_indep_of_packing

#check TopComb.Laplacian.acyc_indep_of_domination
/--
info: 'TopComb.Laplacian.acyc_indep_of_domination' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.acyc_indep_of_domination

#check TopComb.Laplacian.exists_colorful_independent
/--
info: 'TopComb.Laplacian.exists_colorful_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.exists_colorful_independent

#check TopComb.Laplacian.exists_disjoint_representatives
/--
info: 'TopComb.Laplacian.exists_disjoint_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.exists_disjoint_representatives

#check TopComb.Laplacian.det_mul_eq_sum_minors
/--
info: 'TopComb.Laplacian.det_mul_eq_sum_minors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.det_mul_eq_sum_minors

#check TopComb.Laplacian.natAbs_det_eq_card_quotient
/--
info: 'TopComb.Laplacian.natAbs_det_eq_card_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.natAbs_det_eq_card_quotient

#check TopComb.Laplacian.natAbs_det_minor
/--
info: 'TopComb.Laplacian.natAbs_det_minor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.natAbs_det_minor

#check TopComb.Laplacian.det_reducedLaplacian
/--
info: 'TopComb.Laplacian.det_reducedLaplacian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.det_reducedLaplacian

#check TopComb.Laplacian.simplicial_matrix_tree
/--
info: 'TopComb.Laplacian.simplicial_matrix_tree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.simplicial_matrix_tree

#check TopComb.Laplacian.IsSpanningTree.card_le
/--
info: 'TopComb.Laplacian.IsSpanningTree.card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.IsSpanningTree.card_le

#check TopComb.Laplacian.card_sq_mul_coeff_charpoly
/--
info: 'TopComb.Laplacian.card_sq_mul_coeff_charpoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.card_sq_mul_coeff_charpoly

#check TopComb.Laplacian.det_reducedLaplacian_simplex
/--
info: 'TopComb.Laplacian.det_reducedLaplacian_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.det_reducedLaplacian_simplex

#check TopComb.Laplacian.sum_sq_card_redHom_simplex
/--
info: 'TopComb.Laplacian.sum_sq_card_redHom_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.sum_sq_card_redHom_simplex

#check TopComb.Laplacian.hasGap_incidenceGraph
/--
info: 'TopComb.Laplacian.hasGap_incidenceGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasGap_incidenceGraph

#check TopComb.Laplacian.hZero_of_projectivePlane_links
/--
info: 'TopComb.Laplacian.hZero_of_projectivePlane_links' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_projectivePlane_links

#check TopComb.Laplacian.hasSpectralBound_of_projectivePlane_links
/--
info: 'TopComb.Laplacian.hasSpectralBound_of_projectivePlane_links' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hasSpectralBound_of_projectivePlane_links

#check TopComb.Laplacian.hZero_of_degree_le_one
/--
info: 'TopComb.Laplacian.hZero_of_degree_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.hZero_of_degree_le_one

#check TopComb.Laplacian.sum_sq_card_redHom_six
/--
info: 'TopComb.Laplacian.sum_sq_card_redHom_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Laplacian.sum_sq_card_redHom_six
