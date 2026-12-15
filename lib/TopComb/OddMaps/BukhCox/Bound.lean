module

public import TopComb.OddMaps.BukhCox.Asymptotic
public import TopComb.OddMaps.BukhCox.Kerdock

@[expose] public section

/-!
# The Bukh–Cox bound for projective codes

For `k ≥ 1`, `p_{d−1+k}(ℝP^{d−1}) ≥ arccos((1 + o(1)) 2√(k+1)/d)` (Theorem 6 of
arXiv:2106.14677, from Bukh–Cox, arXiv:1803.02949). Take the least `m ≥ 1` with
`k ≤ 4^m + 1`; then `4^m ≤ 4k`. The `2^{2m−1} + 1` real mutually unbiased bases of `ℝ^{4^m}`
(`Kerdock.exists_mutuallyUnbiased`) give the coefficient `c = 4^m ℓ / (2^m (ℓ − 1) + 1)` with
`ℓ = 2^{2m−1} + 1`, so with `s = 2^m`, `c = s²(s² + 2)/(s³ + 2)` and `c² ≤ s² + 4 ≤ 4(k + 1)`.
Projective codes with fewer points are at least as well separated, which covers
`d − 1 + k ≤ d + 4^m`.
-/

noncomputable section

open Filter Topology

namespace TopComb.OddMaps.BukhCox

/-- Dropping points from a code does not decrease the optimal separation. -/
theorem projCode_antitone {d m m' : ℕ} (hm' : 2 ≤ m') (h : m' ≤ m) :
    projCode d m ≤ projCode d m' := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (hm'.trans h)
  exact le_projCode_of_lifted_code hm' (fun i => x (Fin.castLE h i)) fun i j hij =>
    hx _ _ fun e => hij (Fin.castLE_injective h e)

/-- For `k ≥ 1` there is `m ≥ 1` with `k ≤ 4^m + 1` and `4^m ≤ 4k`. -/
theorem exists_four_pow {k : ℕ} (hk : 1 ≤ k) : ∃ m, 1 ≤ m ∧ k ≤ 4 ^ m + 1 ∧ 4 ^ m ≤ 4 * k := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ k ≤ 4 ^ m + 1 :=
    ⟨k, hk, (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_succ _)⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, ?_⟩
  by_cases hm : Nat.find hex = 1
  · rw [hm]; omega
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have h4 : 4 ^ Nat.find hex = 4 * 4 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : ¬ k ≤ 4 ^ (Nat.find hex - 1) + 1 := fun h => hmin ⟨by omega, h⟩
    omega

/-- The coefficient of the Kerdock family is at most `2√(k+1)` when `4^m ≤ 4k`. -/
theorem kerdock_coeff_le {k m : ℕ} (hm : 1 ≤ m) (hmk : 4 ^ m ≤ 4 * k) :
    ((4 ^ m : ℕ) : ℝ) * ((2 ^ (2 * m - 1) + 1 : ℕ) : ℝ) /
        mubEigenvalue (4 ^ m) (2 ^ (2 * m - 1) + 1) ≤ 2 * √((k : ℝ) + 1) := by
  set s : ℝ := 2 ^ m with hs
  have hs1 : 2 ≤ s := by
    rw [hs]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hN : ((4 ^ m : ℕ) : ℝ) = s ^ 2 := by
    push_cast
    rw [hs, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hℓ : ((2 ^ (2 * m - 1) + 1 : ℕ) : ℝ) = s ^ 2 / 2 + 1 := by
    have h : (2 : ℝ) ^ (2 * m - 1) * 2 = s ^ 2 := by
      rw [hs, ← pow_succ, ← pow_mul]; congr 1; omega
    push_cast
    linarith
  have hE : mubEigenvalue (4 ^ m) (2 ^ (2 * m - 1) + 1) = s * (s ^ 2 / 2) + 1 := by
    rw [mubEigenvalue, hN, hℓ, Real.sqrt_sq (by linarith)]
    ring
  rw [hN, hℓ, hE]
  have hk : s ^ 2 ≤ 4 * (k : ℝ) := by
    rw [← hN]; exact_mod_cast hmk
  have h2 : 2 * √((k : ℝ) + 1) = √(4 * ((k : ℝ) + 1)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h2, Real.le_sqrt (by positivity) (by positivity), div_pow,
    div_le_iff₀ (by positivity)]
  have hs0 : 0 ≤ s ^ 4 * (s - 1) := mul_nonneg (by positivity) (by linarith)
  nlinarith [hs0, hk, sq_nonneg s, pow_pos (show (0 : ℝ) < s by linarith) 3]

/-- **Bukh–Cox bound** (Theorem 21 of arXiv:1803.02949, as Theorem 6 of arXiv:2106.14677): for
`k ≥ 1`, `p_{d−1+k}(ℝP^{d−1}) ≥ arccos((1 + ε(d)) 2√(k+1)/d)` with `ε(d) → 0`. -/
theorem exists_projective_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ d : ℕ, 1 ≤ d →
      Real.arccos ((1 + ε d) * (2 * √((k : ℝ) + 1)) / d) ≤ projCode (d - 1) (d - 1 + k) := by
  obtain ⟨m, hm1, hkm, hmk⟩ := exists_four_pow hk
  obtain ⟨B, hB⟩ := Kerdock.exists_mutuallyUnbiased m hm1
  obtain ⟨err, herr, hbound⟩ :=
    exists_projective_asymptotic_of_mutuallyUnbiased B (by positivity) (Nat.succ_pos _) hB
  refine ⟨fun d => |err d|, by simpa using herr.abs, fun d hd => ?_⟩
  have hc := kerdock_coeff_le hm1 hmk
  have hc0 : 0 ≤ ((4 ^ m : ℕ) : ℝ) * ((2 ^ (2 * m - 1) + 1 : ℕ) : ℝ) /
      mubEigenvalue (4 ^ m) (2 ^ (2 * m - 1) + 1) :=
    div_nonneg (by positivity) (mubEigenvalue_pos (Nat.succ_pos _)).le
  by_cases h2 : 2 ≤ d - 1 + k
  · calc Real.arccos ((1 + |err d|) * (2 * √((k : ℝ) + 1)) / d)
        ≤ Real.arccos ((1 + err d) * (((4 ^ m : ℕ) : ℝ) * ((2 ^ (2 * m - 1) + 1 : ℕ) : ℝ) /
            mubEigenvalue (4 ^ m) (2 ^ (2 * m - 1) + 1)) / d) := by
          apply Real.arccos_le_arccos
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
          calc _ ≤ (1 + |err d|) * (((4 ^ m : ℕ) : ℝ) * ((2 ^ (2 * m - 1) + 1 : ℕ) : ℝ) /
                mubEigenvalue (4 ^ m) (2 ^ (2 * m - 1) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [le_abs_self (err d)]) hc0
            _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ projCode (d - 1) (d + 4 ^ m) := hbound d hd
      _ ≤ projCode (d - 1) (d - 1 + k) := projCode_antitone h2 (by omega)
  · obtain rfl : d = 1 := by omega
    rw [Real.arccos_eq_zero.2 ?_]
    · exact projCode_nonneg _ _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ √((k : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h3 : (1 : ℝ) ≤ 1 + |err 1| := by linarith [abs_nonneg (err 1)]
    push_cast
    nlinarith

end TopComb.OddMaps.BukhCox
