import TopComb.DoublyCohenMacaulay.LowerBound

/-! # Axiom audit of the library: doubly Cohen–Macaulay complexes

Source: E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*,
arXiv:math/0505334. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/DoublyCohenMacaulay.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

open TopComb

-- Theorem 1.2.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_isMSequence

-- Theorem 1.3.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.genericallyRigid

-- Corollary 1.4, the faces of dimension below the top.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.choose_mul_faceCount_zero_le

-- Corollary 1.4, the facets.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.mul_faceCount_zero_le_facets

-- Theorem 2.1.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.eventually_injOn_mul

-- Theorem 2.1, rigidity and the face ring.
#check DoublyCohenMacaulay.injOn_mul_of_isRigidOn

/-- info:
  'TopComb.DoublyCohenMacaulay.injOn_mul_of_isRigidOn'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.injOn_mul_of_isRigidOn

-- Theorem 2.2.
#check DoublyCohenMacaulay.IsSpannedBy.genericallyRigid

/-- info:
  'TopComb.DoublyCohenMacaulay.IsSpannedBy.genericallyRigid'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsSpannedBy.genericallyRigid

-- Theorem 2.2 for chains.
#check Rigidity.IsMinimalCycleChain.genericallyRigid

/-- info:
  'TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid

-- Theorem 2.3.
#check Rigidity.GenericallyRigid.union

/-- info:
  'TopComb.Rigidity.GenericallyRigid.union'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rigidity.GenericallyRigid.union

-- Section 3, links.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.link_singleton

-- Section 3, boundaries of simplices.
#check DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary

/-- info:
  'TopComb.DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.isDoublyCohenMacaulay_simplexBoundary

-- Lemma 3.3.
#check DoublyCohenMacaulay.isMinimalCycleChain_sub_cone

/-- info:
  'TopComb.DoublyCohenMacaulay.isMinimalCycleChain_sub_cone'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.isMinimalCycleChain_sub_cone

-- Theorem 3.4.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_decomposition

-- Corollary 3.5.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_minimalCycle_mvPolynomial

-- Corollary 3.6.
#check DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow

/-- info:
  'TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoublyCohenMacaulay.IsDoublyCohenMacaulay.exists_nowhere_zero_flow
