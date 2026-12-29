import TopComb.InfiniteMatrices.AssociatedGraph
import TopComb.InfiniteMatrices.RowReduction
import TopComb.MatroidGeometry.FundamentalCircuitTransversal

/-! # Axiom audit of the library: tight infinite matrices

Source: R. Aharoni, H. Guo, *Tight infinite matrices*, arXiv:2301.10312. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DautoImplicit=false -DwarningAsError=true
Audit/TightInfiniteMatrices.lean`. The file imports only the modules of the results it checks, not
the root `TopComb`. -/

-- Theorem 1.4: a tight matrix is loaded.
#check TopComb.InfiniteMatrices.IsTight.isLoaded

/-- info: 'TopComb.InfiniteMatrices.IsTight.isLoaded' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.IsTight.isLoaded

-- Theorem 1.4 for a matrix whose rows have finite support.
#check TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero

/-- info: 'TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.exists_injective_matrix_ne_zero

-- Fact 1.5: independent sets and fundamental circuits in a matroid.
#check TopComb.exists_injective_mem_fundCircuit

/-- info: 'TopComb.exists_injective_mem_fundCircuit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_mem_fundCircuit

-- Theorem 1.7: compactness for linear equations.
#check TopComb.InfiniteMatrices.exists_solution_of_forall_finset

/-- info: 'TopComb.InfiniteMatrices.exists_solution_of_forall_finset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.exists_solution_of_forall_finset

-- Lemma 2.1: stubborn variables.
#check TopComb.InfiniteMatrices.isStubborn_iff

/-- info: 'TopComb.InfiniteMatrices.isStubborn_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isStubborn_iff

-- Theorem 2.2: conditions equivalent to tightness.
#check TopComb.InfiniteMatrices.isTight_tfae

/-- info: 'TopComb.InfiniteMatrices.isTight_tfae' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isTight_tfae

-- Corollary 2.3: at least as many rows as columns.
#check TopComb.InfiniteMatrices.IsTight.lift_mk_le

/-- info: 'TopComb.InfiniteMatrices.IsTight.lift_mk_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.IsTight.lift_mk_le

-- Lemma 2.4: independent and spanning sets.
#check TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top

/-- info: 'TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.mk_le_mk_of_span_eq_top

-- Theorem 2.5 for all subsets `J` of `ℕ`.
#check TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff

/-- info: 'TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff

-- Theorem 2.5 for `J = ℕ` and for finite `J`.
#check TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight

/-- info: 'TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isProudlyRowDiagonalizable_iff_isTight

-- Theorem 2.5 for finite `I`.
#check TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces

/-- info: 'TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isTight_iff_exists_rowReduces

-- The example with `J = {1, 2, …}` for Theorem 2.5.
#check TopComb.InfiniteMatrices.isTight_shift

/-- info: 'TopComb.InfiniteMatrices.isTight_shift' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isTight_shift

#check TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift

/-- info: 'TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.not_isProudlyRowDiagonalizable_shift

-- Example 1.2: independent columns do not suffice.
#check TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff

/-- info: 'TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.linearIndependent_columns_unitDiff

#check TopComb.InfiniteMatrices.not_isTight_unitDiff

/-- info: 'TopComb.InfiniteMatrices.not_isTight_unitDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.not_isTight_unitDiff

#check TopComb.InfiniteMatrices.not_isLoaded_unitDiff

/-- info: 'TopComb.InfiniteMatrices.not_isLoaded_unitDiff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.not_isLoaded_unitDiff

-- Theorem 4.2: the graph of a tight matrix is espousable.
#check TopComb.InfiniteMatrices.IsTight.isEspousable

/-- info: 'TopComb.InfiniteMatrices.IsTight.isEspousable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.IsTight.isEspousable

-- The graph of a tight matrix is unobstructed.
#check TopComb.InfiniteMatrices.IsTight.isUnobstructed

/-- info: 'TopComb.InfiniteMatrices.IsTight.isUnobstructed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.IsTight.isUnobstructed

-- Espousable graphs are unobstructed.
#check TopComb.InfiniteMatchings.IsEspousable.isUnobstructed

/-- info: 'TopComb.InfiniteMatchings.IsEspousable.isUnobstructed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatchings.IsEspousable.isUnobstructed

-- Theorem 4.4: the theorem of Podewski and Steffens.
#check TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable

/-- info: 'TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable' depends on
  axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable

-- Lemma 4.5: the removal of a vertex and a neighbour.
#check TopComb.InfiniteMatchings.IsUnobstructed.exists_remove

/-- info: 'TopComb.InfiniteMatchings.IsUnobstructed.exists_remove' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatchings.IsUnobstructed.exists_remove

-- Theorem 4.6: countably many neighbours.
#check TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed

/-- info: 'TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed

-- Example 4.8: a tight matrix whose graph has an impediment.
#check TopComb.InfiniteMatrices.isTight_staircase

/-- info: 'TopComb.InfiniteMatrices.isTight_staircase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isTight_staircase

#check TopComb.InfiniteMatrices.exists_isImpediment_staircase

/-- info: 'TopComb.InfiniteMatrices.exists_isImpediment_staircase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.exists_isImpediment_staircase

#check TopComb.InfiniteMatrices.isLoaded_iff_isEspousable

/-- info: 'TopComb.InfiniteMatrices.isLoaded_iff_isEspousable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isLoaded_iff_isEspousable

#check TopComb.InfiniteMatrices.isLoaded_iff_isUnobstructed

/-- info: 'TopComb.InfiniteMatrices.isLoaded_iff_isUnobstructed' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatrices.isLoaded_iff_isUnobstructed

#check TopComb.InfiniteMatchings.exists_injective_of_step

/-- info: 'TopComb.InfiniteMatchings.exists_injective_of_step' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteMatchings.exists_injective_of_step
