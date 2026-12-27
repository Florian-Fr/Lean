import TopComb.MassPartition.FourHyperplanes.Main

/-! # Axiom audit of the library: a mass on `ℝ⁴` without an equipartition by four hyperplanes

Prints the main results of the formalization of P. Soberón, *Four hyperplanes do not always
equipartition a mass in ℝ⁴*, arXiv:2608.23312, and the general results on Gaussian sign integrals
used for them. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/FourHyperplanes.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Theorem 1: a smooth positive probability density on `ℝ⁴` without an equipartition by four
-- hyperplanes.
#check TopComb.MassPartition.exists_smooth_density_not_isEquipartitionK

/-- info: 'TopComb.MassPartition.exists_smooth_density_not_isEquipartitionK' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_smooth_density_not_isEquipartitionK

-- Not every mass on `ℝ⁴` has an equipartition by four hyperplanes.
#check TopComb.MassPartition.not_massEquipartPropK_one_four_four

/-- info: 'TopComb.MassPartition.not_massEquipartPropK_one_four_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.not_massEquipartPropK_one_four_four

-- `Δ(1, 4) = 5`.
#check TopComb.MassPartition.massDelta_one_four

/-- info: 'TopComb.MassPartition.massDelta_one_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.massDelta_one_four

-- `Δ(1, 4)` differs from the lower bound `4` of Avis and Ramos.
#check TopComb.MassPartition.ramosBound_lt_massDelta_one_four

/-- info: 'TopComb.MassPartition.ramosBound_lt_massDelta_one_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.ramosBound_lt_massDelta_one_four

-- Theorem 2: two symmetric tensors without a common zero on orthonormal frames.
#check TopComb.MassPartition.FourHyperplanes.exists_symmetric_tensors_no_common_zero

/-- info: 'TopComb.MassPartition.FourHyperplanes.exists_symmetric_tensors_no_common_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.FourHyperplanes.exists_symmetric_tensors_no_common_zero

-- Theorem 3: the explicit tensors have no common zero for all small `τ > 0`.
#check TopComb.MassPartition.FourHyperplanes.exists_forall_not_isCommonZero

/-- info: 'TopComb.MassPartition.FourHyperplanes.exists_forall_not_isCommonZero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.FourHyperplanes.exists_forall_not_isCommonZero

-- Section 3: for `τ = 0` the common zeros are the signed permutation frames.
#check TopComb.MassPartition.FourHyperplanes.isCommonZero_zero_iff

/-- info: 'TopComb.MassPartition.FourHyperplanes.isCommonZero_zero_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.FourHyperplanes.isCommonZero_zero_iff

-- Section 2: the reduction of Theorem 1 to Theorem 2.
#check TopComb.MassPartition.exists_smooth_density_of_forms

/-- info: 'TopComb.MassPartition.exists_smooth_density_of_forms' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_smooth_density_of_forms

-- The perturbation argument of Section 2 for `d` hyperplanes in `ℝ^d`.
#check TopComb.MassPartition.eventually_not_isEquipartitionK_perturbation

/-- info: 'TopComb.MassPartition.eventually_not_isEquipartitionK_perturbation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eventually_not_isEquipartitionK_perturbation

-- Equipartitions in terms of the integrals of products of signs.
#check TopComb.MassPartition.isEquipartitionK_iff_integral_signProd

/-- info: 'TopComb.MassPartition.isEquipartitionK_iff_integral_signProd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.isEquipartitionK_iff_integral_signProd
