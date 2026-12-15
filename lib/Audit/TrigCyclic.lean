module

import TopComb.Polytope.EvenBlocks
import TopComb.Polytope.TrigCyclic
import TopComb.Polytope.BoundaryPoly
import TopComb.Homotopy.SphereFactor

/-! # Axiom audit of the library: the trigonometric cyclic polytope

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TrigCyclic.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1410.4336 (Proposition 5.4 and the proof of Theorem 5.9).
-/

#check TopComb.Polytope.IsEvenBlockSet

#check TopComb.Polytope.IsEvenBlockSet.card
/-- info: 'TopComb.Polytope.IsEvenBlockSet.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.IsEvenBlockSet.card

#check TopComb.Polytope.exists_isEvenBlockSet_superset_iff
/-- info: 'TopComb.Polytope.exists_isEvenBlockSet_superset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_isEvenBlockSet_superset_iff

#check TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_stable
/-- info: 'TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_stable

#check TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_evenBlock
/-- info: 'TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_evenBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_boundaryCx_cyclicPts_iff_evenBlock

#check TopComb.Polytope.trigCyclicPts

#check TopComb.Polytope.cotParam

#check TopComb.Polytope.strictMono_cotParam
/-- info: 'TopComb.Polytope.strictMono_cotParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.strictMono_cotParam

#check TopComb.Polytope.mem_boundaryCx_trigCyclicPts_iff
/-- info: 'TopComb.Polytope.mem_boundaryCx_trigCyclicPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_boundaryCx_trigCyclicPts_iff

#check TopComb.Polytope.isExactFace_trigCyclicPts_iff
/-- info: 'TopComb.Polytope.isExactFace_trigCyclicPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isExactFace_trigCyclicPts_iff

#check TopComb.Polytope.isNeighborly_trigCyclicPts
/-- info: 'TopComb.Polytope.isNeighborly_trigCyclicPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isNeighborly_trigCyclicPts

#check TopComb.Polytope.isSimplicialConfig_trigCyclicPts
/-- info: 'TopComb.Polytope.isSimplicialConfig_trigCyclicPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isSimplicialConfig_trigCyclicPts

#check TopComb.Polytope.zero_mem_interior_hull_trigCyclicPts
/-- info: 'TopComb.Polytope.zero_mem_interior_hull_trigCyclicPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.zero_mem_interior_hull_trigCyclicPts

#check TopComb.Polytope.baryHomeomorph

#check TopComb.Polytope.polyHomeomorphSpace

#check TopComb.Polytope.coe_polyHomeomorphSpace_apply
/-- info: 'TopComb.Polytope.coe_polyHomeomorphSpace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.coe_polyHomeomorphSpace_apply

#check TopComb.Polytope.frontierHomotopyEquiv

#check TopComb.Polytope.exists_homotopyEquiv_bary
/-- info: 'TopComb.Polytope.exists_homotopyEquiv_bary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_homotopyEquiv_bary

#check TopComb.exists_homotopyEquiv_of_comp
/-- info: 'TopComb.exists_homotopyEquiv_of_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_of_comp
