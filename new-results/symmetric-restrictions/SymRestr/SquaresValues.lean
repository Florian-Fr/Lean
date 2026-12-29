module

public import SymRestr.Squares
public import RamosCounterexamples.SharpCounts

/-!
# Common inscribed squares: values of the threshold

For `a ≥ 1` one has `p₊(2ᵃ + 1) = 2ᵃ⁺¹ + 1` and `p₊(2ᵃ + 2) = 2ᵃ⁺¹ + 2`
(`RamosCounterexamples.corollary_5_1`). So for `m = 2ᵃ⁺¹` quadratic forms the threshold for
`{±1}²`-symmetric restrictions is `2ᵃ + 2`, while the threshold for common circular sections is
`m + 2`.

* `SymRestr.rho_two_pow`: `ρ(2ᵃ⁺¹ + 1) = 2ᵃ + 1`;
* `SymRestr.threshold_sign_two_pow`: `n_{±1}²(2, …, 2) = 2ᵃ + 2` for `2ᵃ⁺¹` quadratic forms;
* `SymRestr.common_squares_two_pow`: any `2ᵃ⁺¹` ellipsoids in `ℝ^{2ᵃ+2}` with center `0` have common
  inscribed squares;
* `SymRestr.exists_no_common_squares`: some `2ᵃ⁺¹` ellipsoids in `ℝ^{2ᵃ+1}` have none.
-/

@[expose] public section

noncomputable section

open Set Module Matrix
open TopComb.PhaseRetrieval

namespace SymRestr

/-- `ρ(2ᵃ⁺¹ + 1) = 2ᵃ + 1` for `a ≥ 1`. -/
theorem rho_two_pow {a : ℕ} (ha : 1 ≤ a) : rho (2 ^ (a + 1) + 1) = 2 ^ a + 1 := by
  have h := rho_isGreatest (2 ^ (a + 1) + 1)
  refine le_antisymm ?_ (h.2 (RamosCounterexamples.corollary_5_1_odd a).le)
  by_contra! h1
  have h2 : pPlus (2 ^ a + 2) ≤ 2 ^ (a + 1) + 1 := (pPlus_mono (Nat.succ_le_iff.2 h1)).trans h.1
  have h3 := RamosCounterexamples.corollary_5_1_even a ha
  omega

/-- For `m = 2ᵃ⁺¹` quadratic forms, `a ≥ 1`, the threshold for `{±1}²`-symmetric restrictions is
`2ᵃ + 2`. -/
theorem threshold_sign_two_pow {a : ℕ} (ha : 1 ≤ a) :
    threshold (signGroup 2) (fun _ : Fin (2 ^ (a + 1)) => 2) = 2 ^ a + 2 := by
  rw [proposition_4_3, rho_two_pow ha]

/-- For `m` quadratic forms the threshold for common circular sections is `m + 2`. -/
theorem threshold_circle_plane (m : ℕ) :
    threshold (torusGroup 1) (fun _ : Fin m => 2) = m + 2 := by
  rw [theorem_A_one]
  simp [add_comm]

/-- **Common inscribed squares.** Let `a ≥ 1`. Any `2ᵃ⁺¹` ellipsoids `{yᵀQᵢy ≤ 1}` in `ℝ^{2ᵃ+2}`
have, in a common plane, inscribed squares with center `0`, common directions of the sides and
individual sizes. -/
theorem common_squares_two_pow {a : ℕ} (ha : 1 ≤ a)
    (Q : Fin (2 ^ (a + 1)) → Matrix (Fin (2 ^ a + 2)) (Fin (2 ^ a + 2)) ℝ)
    (hQ : ∀ i, (Q i).PosDef) :
    ∃ u v : EuclideanSpace ℝ (Fin (2 ^ a + 2)), Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ b : ℝ,
      IsInscribedRectangle (matrixForm (Q i)) u v b b :=
  proposition_4_3_squares.2 (by rw [rho_two_pow ha]) Q hQ

/-- Let `a ≥ 1`. There are `2ᵃ⁺¹` ellipsoids `{yᵀQᵢy ≤ 1}` in `ℝ^{2ᵃ+1}` which have no common
inscribed squares with center `0`. -/
theorem exists_no_common_squares {a : ℕ} (ha : 1 ≤ a) :
    ∃ Q : Fin (2 ^ (a + 1)) → Matrix (Fin (2 ^ a + 1)) (Fin (2 ^ a + 1)) ℝ, (∀ i, (Q i).PosDef) ∧
      ¬∃ u v : EuclideanSpace ℝ (Fin (2 ^ a + 1)), Orthonormal ℝ ![u, v] ∧ ∀ i, ∃ b : ℝ,
        IsInscribedRectangle (matrixForm (Q i)) u v b b := by
  by_contra! h
  have h1 := proposition_4_3_squares.1 h
  rw [rho_two_pow ha] at h1
  omega

end SymRestr
