import TopComb.CW.ConeObstruction

/-! # Axiom audit of the oriented cellular chains and obstruction cochains of cone complexes

Prints the main results of `CW/ConeChains.lean` and `CW/ConeObstruction.lean` (oriented chains,
boundary and group action on the regular CW complex of a partition into cones; the obstruction
cochain of a map, used for Example 3.12 and Section 2.6 of arXiv:1509.02959) and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/ConeChains.lean`. -/

-- The induced orientation of a facet: `o = p ∧ o'`.
#check @TopComb.CW.ConeChains.orientation_consBasis_eq_iff_inducedOrM

/--
info: 'TopComb.CW.ConeChains.orientation_consBasis_eq_iff_inducedOrM' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.orientation_consBasis_eq_iff_inducedOrM

-- A cell lies on one side of the span of a facet.
#check @TopComb.CW.ConeChains.notMem_span_of_subset_closure

/--
info: 'TopComb.CW.ConeChains.notMem_span_of_subset_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.notMem_span_of_subset_closure

-- The boundary of an oriented cell: its facets with the induced orientations.
#check @TopComb.CW.ConeChains.bdry_cellChain

/--
info: 'TopComb.CW.ConeChains.bdry_cellChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.bdry_cellChain

-- The action of a group on oriented cells.
#check @TopComb.CW.ConeChains.chainAct_cellChain

/--
info: 'TopComb.CW.ConeChains.chainAct_cellChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.chainAct_cellChain

-- The action on a cell whose span is preserved: the sign of the determinant.
#check @TopComb.CW.ConeChains.chainAct_cellChain_of_det

/--
info: 'TopComb.CW.ConeChains.chainAct_cellChain_of_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.chainAct_cellChain_of_det

-- Generic points of a cell.
#check @TopComb.CW.ConeChains.exists_mem_forall_notMem

/--
info: 'TopComb.CW.ConeChains.exists_mem_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.exists_mem_forall_notMem

-- Determinants on a hyperplane.
#check @TopComb.CW.ConeChains.det_restrict_eq_mul

/--
info: 'TopComb.CW.ConeChains.det_restrict_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.det_restrict_eq_mul

-- The obstruction cochain under a change of basis.
#check @TopComb.CW.ConeChains.obsValF_basis

/--
info: 'TopComb.CW.ConeChains.obsValF_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.obsValF_basis

-- The obstruction cochain changes sign with the orientation.
#check @TopComb.CW.ConeChains.obsVal_neg

/--
info: 'TopComb.CW.ConeChains.obsVal_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.obsVal_neg

-- The obstruction cochain vanishes on a cell without zeros.
#check @TopComb.CW.ConeChains.obsVal_eq_zero

/--
info: 'TopComb.CW.ConeChains.obsVal_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.obsVal_eq_zero

-- The obstruction cochain is the sum of the local indices at the zeros.
#check @TopComb.CW.ConeChains.obsValF_eq_sum_localIndex

/--
info: 'TopComb.CW.ConeChains.obsValF_eq_sum_localIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.obsValF_eq_sum_localIndex

-- Parity of the obstruction cochain.
#check @TopComb.CW.ConeChains.odd_obsValF

/--
info: 'TopComb.CW.ConeChains.odd_obsValF' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.odd_obsValF

-- Equivariance with twisted coefficients.
#check @TopComb.CW.ConeChains.obsVal_map

/--
info: 'TopComb.CW.ConeChains.obsVal_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.obsVal_map

-- The obstruction cochain of an equivariant map has twisted coefficients.
#check @TopComb.CW.ConeChains.isTwisted_obsCochain

/--
info: 'TopComb.CW.ConeChains.isTwisted_obsCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.ConeChains.isTwisted_obsCochain
