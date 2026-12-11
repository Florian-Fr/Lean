module

public import OptimalBrouwer.Basic
public import OptimalBrouwer.Variance
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Sharp proximity to a vertex of a finite convex hull

Carathéodory supplies an affinely independent positive convex combination,
with at most `n + 1` terms. The weighted variance bound then shows that one
of its vertices is within `ε / R n` of the given point of the convex hull.
This proves Lemma 1 without a nerve theorem or Jung's theorem.
-/

noncomputable section

open Set Metric
open scoped BigOperators InnerProductSpace

namespace OptimalBrouwer

/-- The squared sharp radius, written in the form produced by the variance
and Cauchy--Schwarz estimates. -/
theorem radius_sq_eq {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (ε / R n) ^ 2 = ε ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, R_sq hn]
  field_simp
  ring

/-- Lemma 1: every point of a finite convex hull lies within `ε / R n` of
one of its vertices, when all pairwise vertex distances are at most `ε`. -/
theorem exists_dist_le_of_mem_convexHull {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hX : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ ε)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ (X : Set _)) :
    ∃ x ∈ X, dist x y ≤ ε / R n := by
  classical
  obtain ⟨ι, hι, z, w, hz, hind, hwpos, hw, hwy⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let _ := hι
  have hne : Nonempty ι := by
    by_contra he
    have : IsEmpty ι := not_nonempty_iff.mp he
    simp at hw
  let _ := hne
  have hzX (i : ι) : z i ∈ X := hz (mem_range_self i)
  have hε : 0 ≤ ε := by
    obtain ⟨i⟩ := hne
    simpa only [dist_self] using hX (z i) (hzX i) (z i) (hzX i)
  have hcard : Fintype.card ι ≤ n + 1 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (range z)) + 1 :=
        hind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
        exact Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = n + 1 := by rw [finrank_euclideanSpace_fin]
  have hweights : 1 / ((n : ℝ) + 1) ≤ ∑ i, w i ^ 2 := by
    simpa only [Nat.cast_succ] using
      inv_le_sum_sq_of_card_le w hw (Nat.zero_lt_succ n) hcard
  have hvar : (∑ i, w i * ‖z i - y‖ ^ 2) ≤ (ε / R n) ^ 2 := by
    calc
      _ ≤ ε ^ 2 / 2 * (1 - ∑ i, w i ^ 2) :=
        weighted_variance_le_diameter w z (fun i => (hwpos i).le) hw hwy hε
          (fun i j => hX (z i) (hzX i) (z j) (hzX j))
      _ ≤ ε ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hweights 1) (by positivity)
      _ = (ε / R n) ^ 2 := (radius_sq_eq hn ε).symm
  have hex : ∃ i, dist (z i) y ≤ ε / R n := by
    by_contra h
    push Not at h
    have hsq (i : ι) : (ε / R n) ^ 2 < ‖z i - y‖ ^ 2 := by
      rw [← dist_eq_norm]
      exact (sq_lt_sq₀ (div_nonneg hε (R_nonneg n)) dist_nonneg).2 (h i)
    have hsum : (∑ i, w i * (ε / R n) ^ 2) < ∑ i, w i * ‖z i - y‖ ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact mul_lt_mul_of_pos_left (hsq i) (hwpos i)
    rw [← Finset.sum_mul, hw, one_mul] at hsum
    exact (not_lt_of_ge hvar) hsum
  obtain ⟨i, hi⟩ := hex
  exact ⟨z i, hzX i, hi⟩

end OptimalBrouwer
