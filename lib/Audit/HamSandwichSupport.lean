import TopComb.MassPartition.HamSandwichExamples

/-! # Axiom audit of the library: ham sandwich cuts that touch every set

Source: J. H. Elton, T. P. Hill, *Ham Sandwich with Mayo: A Stronger Conclusion to the Classical Ham
Sandwich Theorem*, arXiv:0901.2589. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/HamSandwichSupport.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

open MeasureTheory
open scoped InnerProductSpace

-- The definition of a bisecting hyperplane.
#print TopComb.MassPartition.Bisects

-- Lemma 2: the ham sandwich theorem, here for all finite Borel measures.
#check TopComb.MassPartition.exists_hyperplane_bisects

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisects' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisects

-- The common form of Theorem 5 and Corollary 7: measures concentrated on compact sets.
#check TopComb.MassPartition.exists_hyperplane_bisects_inter_nonempty

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisects_inter_nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisects_inter_nonempty

-- Theorem 1: measures with finitely many atoms.
#check TopComb.MassPartition.exists_hyperplane_bisects_of_finite

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisects_of_finite' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisects_of_finite

-- Corollary 3: finite sets.
#check TopComb.MassPartition.exists_hyperplane_bisecting_finsets

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisecting_finsets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisecting_finsets

-- Theorem 5: measures with compact support.
#check TopComb.MassPartition.exists_hyperplane_bisects_inter_support

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisects_inter_support' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisects_inter_support

-- Corollary 7: bounded sets and Lebesgue measure.
#check TopComb.MassPartition.exists_hyperplane_bisecting_bounded_sets

/-- info: 'TopComb.MassPartition.exists_hyperplane_bisecting_bounded_sets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_hyperplane_bisecting_bounded_sets

-- Example 8: open discs.
#check TopComb.MassPartition.bisecting_openDiscs_iff

/-- info: 'TopComb.MassPartition.bisecting_openDiscs_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.bisecting_openDiscs_iff

-- Example 9: closed discs.
#check TopComb.MassPartition.bisecting_closedDiscs

/-- info: 'TopComb.MassPartition.bisecting_closedDiscs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.bisecting_closedDiscs

-- Example 10: measures without compact support.
#check TopComb.MassPartition.rowAtoms_bisecting

/-- info: 'TopComb.MassPartition.rowAtoms_bisecting' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.rowAtoms_bisecting

-- Hyperplanes that bisect a symmetric measure.
#check TopComb.MassPartition.bisects_iff_inner_eq_of_pointReflection

/-- info: 'TopComb.MassPartition.bisects_iff_inner_eq_of_pointReflection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.bisects_iff_inner_eq_of_pointReflection

-- Theorem 5 for `n` measures on `ℝⁿ`, `n ≥ 1`.
example (n : ℕ) [NeZero n] (μ : Fin n → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsFiniteMeasure (μ i)] (h0 : ∀ i, μ i ≠ 0) (hc : ∀ i, IsCompact (μ i).support) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ i,
      TopComb.MassPartition.Bisects (μ i) u c ∧
        ({x | ⟪u, x⟫_ℝ = c} ∩ (μ i).support).Nonempty :=
  TopComb.MassPartition.exists_hyperplane_bisects_inter_support (by simp) μ h0 hc
