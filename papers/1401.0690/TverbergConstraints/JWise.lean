module

public import TopComb.Tverberg.Constraints.JWise

@[expose] public section

/-!
# Affine constraints and j-wise disjoint Tverberg partitions

Remark 1 and Theorems 6.2, 6.4, 7.1, and 7.2 of *Tverberg plus constraints*,
numbered as in the printed paper. The integer inequalities avoid division
and encode the strict vertex thresholds exactly.
-/

noncomputable section

open TopComb

namespace TverbergConstraints

/-- **Remark 1.** The first key lemma holds for all positive `r` when both
the map and the constraints are affine. -/
theorem remark_1 {r d c N : ℕ} (hr : 1 ≤ r)
    (hN : (r - 1) * (d + 1 + c) ≤ N)
    (p : Fin (N + 1) → Fin d → ℝ) (q : Fin (N + 1) → Fin c → ℝ) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, affMap p (x i) = affMap p (x j)) ∧
      (∀ i j, affMap q (x i) = affMap q (x j)) :=
  affine_equal_constraints hr hN p q

/-- **Theorem 7.1.** Topological Tverberg with `j`-wise disjoint faces. The
proof also permits `d = 0` and does not require the redundant upper bound `j ≤ r`. -/
theorem theorem_7_1 {r d N j : ℕ} (hpp : IsPrimePow r) (hj : 2 ≤ j)
    (hN : (r - 1) * (d + 1) < (N + 1) * (j - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧ ImagesMeet f σ :=
  exists_jwise_tverberg hpp hj hN f hf

/-- **Theorem 7.2.** Affine `j`-wise Tverberg for arbitrary `r`, including
the trivial one-part case. -/
theorem theorem_7_2 {r d N j : ℕ} (hr : 1 ≤ r) (hj : 2 ≤ j)
    (hN : (r - 1) * (d + 1) < (N + 1) * (j - 1))
    (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧ ImagesMeet (affMap p) σ :=
  exists_jwise_affine_tverberg hr hj hN p

/-- **Theorem 6.4.** The sharpened generalized van Kampen–Flores theorem.
The paper's hypothesis `k ≤ N` is unnecessary. -/
theorem theorem_6_4 {r d N j k : ℕ} (hpp : IsPrimePow r)
    (hj : 2 ≤ j) (hk : (r - 1) * d ≤ r * k)
    (hN : (r - 1) * (d + 2) < (N + 1) * (j - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧
      (∀ i, (σ i).card ≤ k + 1) ∧ ImagesMeet f σ :=
  exists_jwise_dimension_bound hpp hj hk hN f hf

/-- **Theorem 6.2.** The Sarkaria–Volovikov theorem with its original
auxiliary-integer hypothesis, derived from the sharpened theorem. -/
theorem theorem_6_2 {r d N j k : ℕ} (hpp : IsPrimePow r)
    (hj : 2 ≤ j) (_hjr : j ≤ r) (_hkd : k < d)
    (hm : ∃ m : ℕ, (N + 1) * (j - 1) ≤ (r - 1) * (m + 1) + r * (k + 1) ∧
      (r - 1) * (m + d + 2) < (N + 1) * (j - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty) ∧ JWise j σ ∧
      (∀ i, (σ i).card ≤ k + 1) ∧ ImagesMeet f σ := by
  obtain ⟨m, hupper, hlower⟩ := hm
  obtain ⟨hk, hN⟩ := dimension_bounds_of_sarkaria_volovikov hpp.two_le hupper hlower
  exact theorem_6_4 hpp hj hk hN f hf

/-- **Example 2**, its obstruction to the older theorem: the required
integer lies strictly between consecutive even integers. -/
theorem example_2_no_auxiliary_integer (N m : ℕ) :
    ¬ (2 * N + 2 ≤ 2 * m + 11 ∧ 2 * m + 10 < 2 * N + 2) := by omega

/-- **Example 2**, the positive conclusion supplied by the sharpened theorem. -/
theorem example_2 (f : (Fin 6 → ℝ) → Fin 3 → ℝ)
    (hf : ContinuousOn f (Simplex 5)) :
    ∃ σ : Fin 3 → Finset (Fin 6),
      (∀ i, (σ i).Nonempty) ∧ JWise 3 σ ∧
      (∀ i, (σ i).card ≤ 3) ∧ ImagesMeet f σ :=
  theorem_6_4 Nat.prime_three.isPrimePow (by norm_num) (by norm_num) (by norm_num) f hf

end TverbergConstraints
