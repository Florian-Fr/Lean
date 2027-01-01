import TopComb.HypergraphClosure.Components
import TopComb.HypergraphClosure.PathHomology
import TopComb.HypergraphClosure.Polar
import TopComb.HypergraphClosure.Reconstruction

/-! # Homology of hypergraphs, arXiv:2409.18310v2, §§3.2–3.4, 3.6–3.7 -/

#check TopComb.HypergraphClosure.Hyp.mem_restricted
/-- info: 'TopComb.HypergraphClosure.Hyp.mem_restricted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.mem_restricted

#check TopComb.HypergraphClosure.Hyp.edgeOrder_eq_restricted
/-- info: 'TopComb.HypergraphClosure.Hyp.edgeOrder_eq_restricted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.edgeOrder_eq_restricted

#check TopComb.HypergraphClosure.Hyp.resHomology
/-- info: 'TopComb.HypergraphClosure.Hyp.resHomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.resHomology

#check TopComb.HypergraphClosure.Hyp.relHomology
/-- info: 'TopComb.HypergraphClosure.Hyp.relHomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.relHomology

#check TopComb.HypergraphClosure.edgeOrderFunctor
/-- info: 'TopComb.HypergraphClosure.edgeOrderFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.edgeOrderFunctor

#check TopComb.HypergraphClosure.edgeOrderHomology_eq
/-- info: 'TopComb.HypergraphClosure.edgeOrderHomology_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.edgeOrderHomology_eq

#check TopComb.HypergraphClosure.finrank_zero
/-- info: 'TopComb.HypergraphClosure.finrank_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.finrank_zero

#check TopComb.HypergraphClosure.Hyp.res_betti_zero_le
/-- info: 'TopComb.HypergraphClosure.Hyp.res_betti_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.res_betti_zero_le

#check TopComb.HypergraphClosure.Hyp.res_betti_zero_eq
/-- info: 'TopComb.HypergraphClosure.Hyp.res_betti_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.res_betti_zero_eq

#check TopComb.HypergraphClosure.Hyp.map_polar
/-- info: 'TopComb.HypergraphClosure.Hyp.map_polar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.map_polar

#check TopComb.HypergraphClosure.polarFunctor
/-- info: 'TopComb.HypergraphClosure.polarFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.polarFunctor

#check TopComb.HypergraphClosure.Hyp.polarHomology
/-- info: 'TopComb.HypergraphClosure.Hyp.polarHomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Hyp.polarHomology

#check TopComb.HypergraphClosure.Path.diff_diff
/-- info: 'TopComb.HypergraphClosure.Path.diff_diff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Path.diff_diff

#check TopComb.HypergraphClosure.Path.preserves_relations
/-- info: 'TopComb.HypergraphClosure.Path.preserves_relations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Path.preserves_relations

#check TopComb.HypergraphClosure.Path.boundary_boundary
/-- info: 'TopComb.HypergraphClosure.Path.boundary_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Path.boundary_boundary

#check TopComb.HypergraphClosure.Path.complex
/-- info: 'TopComb.HypergraphClosure.Path.complex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.Path.complex

#check TopComb.HypergraphClosure.MHyp.pathHomology
/-- info: 'TopComb.HypergraphClosure.MHyp.pathHomology' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.pathHomology

#check TopComb.HypergraphClosure.pathHomology_of_mutual_refinement
/-- info: 'TopComb.HypergraphClosure.pathHomology_of_mutual_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.pathHomology_of_mutual_refinement

#check TopComb.HypergraphClosure.pathHomology_of_maximalEdges
/-- info: 'TopComb.HypergraphClosure.pathHomology_of_maximalEdges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.pathHomology_of_maximalEdges

#check TopComb.HypergraphClosure.MHyp.mem_weightedNerve
/-- info: 'TopComb.HypergraphClosure.MHyp.mem_weightedNerve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.mem_weightedNerve

#check TopComb.HypergraphClosure.MHyp.mem_superlevel
/-- info: 'TopComb.HypergraphClosure.MHyp.mem_superlevel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.mem_superlevel

#check TopComb.HypergraphClosure.MHyp.nerveFiltration
/-- info: 'TopComb.HypergraphClosure.MHyp.nerveFiltration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.nerveFiltration

#check TopComb.HypergraphClosure.MHyp.weightedPersistence
/-- info: 'TopComb.HypergraphClosure.MHyp.weightedPersistence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.weightedPersistence

#check TopComb.HypergraphClosure.upperSum_injective
/-- info: 'TopComb.HypergraphClosure.upperSum_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.upperSum_injective

#check TopComb.HypergraphClosure.upperSum_multiplicity
/-- info: 'TopComb.HypergraphClosure.upperSum_multiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.upperSum_multiplicity

#check TopComb.HypergraphClosure.MHyp.nerve_inversion
/-- info: 'TopComb.HypergraphClosure.MHyp.nerve_inversion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.nerve_inversion

#check TopComb.HypergraphClosure.MHyp.weighted_inversion
/-- info: 'TopComb.HypergraphClosure.MHyp.weighted_inversion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.weighted_inversion

#check TopComb.HypergraphClosure.MHyp.WeightedIso.exists_vertex_equiv
/-- info: 'TopComb.HypergraphClosure.MHyp.WeightedIso.exists_vertex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.WeightedIso.exists_vertex_equiv

#check TopComb.HypergraphClosure.MHyp.WeightedIso.reconstruct
/-- info: 'TopComb.HypergraphClosure.MHyp.WeightedIso.reconstruct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HypergraphClosure.MHyp.WeightedIso.reconstruct
