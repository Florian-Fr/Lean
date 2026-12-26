module

public import TopComb.Expansion.RandomComplex.Lower
public import TopComb.Expansion.RandomComplex.Upper

/-!
# The threshold for homological connectivity of random complexes

The theorem of Linial–Meshulam and Meshulam–Wallach for the coefficients `ℤ/2`: the threshold for
the vanishing of the cohomology of the random complex `Y_k(n, p)` in degree `k - 1` is
`p = k log n / n`. `homological_connectivity_threshold` combines the two parts;
`homological_connectivity_threshold_homology` is the same statement for the reduced homology in
degree `k - 1`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology

namespace TopComb.Expansion

/-- **The Linial–Meshulam–Wallach theorem** (R. Meshulam and N. Wallach, *Homological connectivity
of random k-dimensional complexes*, arXiv:math/0609773, Theorem 1.1, for the coefficients `ℤ/2`).
Let `k ≥ 1`. The probability that the cohomology of the random complex `Y_k(n, p_n)` in degree
`k - 1` vanishes tends to `0` if `n p_n - k log n → -∞`, and to `1` if `n p_n - k log n → ∞`. -/
theorem homological_connectivity_threshold {k : ℕ} (hk : 1 ≤ k) (p : ℕ → unitInterval) :
    (Tendsto (fun n : ℕ => n * (p n : ℝ) - k * Real.log n) atTop atBot →
      Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
        {Y | CohomologyVanishes (lmComplex k Y) k}) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => n * (p n : ℝ) - k * Real.log n) atTop atTop →
      Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
        {Y | CohomologyVanishes (lmComplex k Y) k}) atTop (𝓝 1)) :=
  ⟨tendsto_real_vanishes_zero, tendsto_real_vanishes hk⟩

/-- The threshold for the vanishing of the reduced homology with coefficients `ℤ/2` in degree `k` of
the random complex `Y_{k+1}(n, p)`. -/
theorem homological_connectivity_threshold_homology (k : ℕ) (p : ℕ → unitInterval) :
    (Tendsto (fun n : ℕ => n * (p n : ℝ) - (k + 1) * Real.log n) atTop atBot →
      Tendsto (fun n => (linialMeshulam (Fin n) (k + 1) (p n)).real
        {Y | SetChain.HZero (ZMod 2) (lmComplex (k + 1) Y) k}) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => n * (p n : ℝ) - (k + 1) * Real.log n) atTop atTop →
      Tendsto (fun n => (linialMeshulam (Fin n) (k + 1) (p n)).real
        {Y | SetChain.HZero (ZMod 2) (lmComplex (k + 1) Y) k}) atTop (𝓝 1)) := by
  have h := homological_connectivity_threshold (Nat.succ_pos k) p
  push_cast at h
  have h1 : ∀ n, {Y : Set (Finset (Fin n)) | SetChain.HZero (ZMod 2) (lmComplex (k + 1) Y) k} =
      {Y | CohomologyVanishes (lmComplex (k + 1) Y) (k + 1)} := fun n =>
    Set.ext fun Y => (cohomologyVanishes_iff_hZero _ k).symm
  simp_rw [h1]
  exact h

end TopComb.Expansion
