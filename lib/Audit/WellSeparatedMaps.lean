import TopComb.MassPartition.ConcentratedFunctions

/-! # Axiom audit of the library: the Borsuk–Ulam theorem for well separated maps

Source: M. C. Crabb, *A Borsuk–Ulam theorem for well separated maps*, arXiv:2401.02209. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/WellSeparatedMaps.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Theorem 1: the image contains the cube.
#check TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated

/-- info: 'TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated

-- Theorem 1 with the numbering and the dimension of the source.
open Metric Module in
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (hV : finrank ℝ V = m + 1) {f : Fin m → sphere (0 : V) 1 → ℝ} (hf : ∀ i, Continuous (f i))
    (hodd : ∀ i v, f i (-v) = -f i v) (hsep : TopComb.BorsukUlam.WellSeparated f)
    {t : Fin m → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1) 1) : ∃ v, ∀ i, f i v = t i := by
  obtain ⟨v, hv⟩ := TopComb.BorsukUlam.Icc_subset_range_of_wellSeparated (by simp [hV]) hf hodd
    hsep (show t ∈ Set.Icc (-1) 1 from ⟨fun i => (ht i).1, fun i => (ht i).2⟩)
  exact ⟨v, congrFun hv⟩

-- Remark 2: one function.
#check TopComb.BorsukUlam.wellSeparated_iff_exists_one_le

/-- info: 'TopComb.BorsukUlam.wellSeparated_iff_exists_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.wellSeparated_iff_exists_one_le

-- Example 3: a separating hyperplane.
#check TopComb.BorsukUlam.wellSeparated_of_hyperplane

/-- info: 'TopComb.BorsukUlam.wellSeparated_of_hyperplane' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.wellSeparated_of_hyperplane

-- Corollary 4, condition (a).
#check TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane

/-- info: 'TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_hyperplane

-- Corollary 4, condition (b).
#check TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors

/-- info: 'TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereIntegrals.exists_hemisphereDiff_eq_of_signVectors

-- Example 5: functions concentrated near the vectors of an orthonormal basis.
#check TopComb.HemisphereIntegrals.hyperplane_condition_of_concentrated

/-- info: 'TopComb.HemisphereIntegrals.hyperplane_condition_of_concentrated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereIntegrals.hyperplane_condition_of_concentrated

#check TopComb.HemisphereIntegrals.signVectors_condition_of_concentrated

/-- info: 'TopComb.HemisphereIntegrals.signVectors_condition_of_concentrated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereIntegrals.signVectors_condition_of_concentrated

#check TopComb.HemisphereIntegrals.exists_concentrated

/-- info: 'TopComb.HemisphereIntegrals.exists_concentrated' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HemisphereIntegrals.exists_concentrated
