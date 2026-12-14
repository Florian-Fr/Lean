import TopComb.BorsukUlam
import TopComb.BorsukUlamSurjective

/-! # Axiom audit of the library: the Borsuk–Ulam theorem for a single sphere

Checks that the namespaced wrappers of `TopComb/BorsukUlam.lean` around the vendored
`PaperLib.Topology.BorsukUlam.OctahedralTucker` depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with `lake env lean -DwarningAsError=true
Audit/BorsukUlam.lean`. -/

-- Odd maps `S^n → ℝ^k`, `k ≤ n`, have a zero; Euclidean and finite-dimensional targets.
#check TopComb.BorsukUlam.exists_zero_of_odd

/-- info: 'TopComb.BorsukUlam.exists_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_zero_of_odd

#check TopComb.BorsukUlam.exists_zero_of_odd_euclidean

/-- info: 'TopComb.BorsukUlam.exists_zero_of_odd_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_zero_of_odd_euclidean

#check TopComb.BorsukUlam.exists_zero_of_odd_finrank

/-- info: 'TopComb.BorsukUlam.exists_zero_of_odd_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_zero_of_odd_finrank

-- Every map `S^n → ℝ^k`, `k ≤ n`, identifies an antipodal pair; the same targets.
#check TopComb.BorsukUlam.exists_antipodal_eq

/-- info: 'TopComb.BorsukUlam.exists_antipodal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_antipodal_eq

#check TopComb.BorsukUlam.exists_antipodal_eq_euclidean

/-- info: 'TopComb.BorsukUlam.exists_antipodal_eq_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_antipodal_eq_euclidean

#check TopComb.BorsukUlam.exists_antipodal_eq_finrank

/-- info: 'TopComb.BorsukUlam.exists_antipodal_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.exists_antipodal_eq_finrank

-- No odd map `S^d → S^k` for `k < d`.
#check TopComb.BorsukUlam.no_odd_map

/-- info: 'TopComb.BorsukUlam.no_odd_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.BorsukUlam.no_odd_map

-- The usage example of the module docstring (Theorem 3.1 of arXiv:2301.00246).
open TopComb TopComb.Examples in
example {n : ℕ} (f : C(Sphere n, EuclideanSpace ℝ (Fin n))) : ∃ x, f x = f (-x) :=
  BorsukUlam.exists_antipodal_eq_euclidean le_rfl f.continuous

-- Odd sphere self-maps are surjective (Corollary 2.2 of arXiv:2309.14539).
#check TopComb.BorsukUlam.surjective_of_odd

/--
info: 'TopComb.BorsukUlam.surjective_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BorsukUlam.surjective_of_odd
