import TopComb.SparseKomiya.Cover
import TopComb.SparseKomiya.Caratheodory
import TopComb.SparseKomiya.DIntervals
import TopComb.SparseKomiya.MultipleCakes

/-! # Axiom audit of the library: A sparse colorful polytopal KKM theorem

Source: D. McGinnis, S. Zerbib, *A Sparse colorful polytopal KKM Theorem*, arXiv:2112.14421. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/SparseKomiya.lean`. The file imports only the modules of the results it checks, not the root
`TopComb`. -/

-- Theorem 1.5 for closed sets.
#check TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull

/-- info: 'TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull

-- Theorem 1.5 for open sets.
#check TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen

/-- info: 'TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen

-- Theorem 1.5 with sets for the proper faces only.
#check TopComb.SparseKomiya.exists_injective_mem_convexHull_of_ne

/-- info: 'TopComb.SparseKomiya.exists_injective_mem_convexHull_of_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.exists_injective_mem_convexHull_of_ne

-- Theorem 1.8 (1).
#check TopComb.SparseKomiya.exists_matching_of_isDInterval

/-- info: 'TopComb.SparseKomiya.exists_matching_of_isDInterval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.exists_matching_of_isDInterval

-- Theorem 1.8 (2).
#check TopComb.SparseKomiya.exists_matching_of_isSeparatedDInterval

/-- info: 'TopComb.SparseKomiya.exists_matching_of_isSeparatedDInterval' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.exists_matching_of_isSeparatedDInterval

-- Theorem 1.10.
#check TopComb.SparseKomiya.IsHungry.exists_division

/-- info: 'TopComb.SparseKomiya.IsHungry.exists_division' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.IsHungry.exists_division

-- Theorem 1.11.
#check TopComb.SparseKomiya.exists_injective_zero_mem_convexHull

/-- info: 'TopComb.SparseKomiya.exists_injective_zero_mem_convexHull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SparseKomiya.exists_injective_zero_mem_convexHull
