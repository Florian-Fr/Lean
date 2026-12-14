module

public import UnitSphereFib.Chord

@[expose] public section

/-!
# Lemma 3.2

For distinct `y, z ∈ ℝ^{n+1}` with `‖y‖, ‖z‖ < 1`, with `ℓ = Q_y ∩ Q_z = ℝ v`, `c_y`, `c_z` the
points of `ℓ` nearest to `(y, 0)` and `(z, 0)`, `d = ‖c_y - c_z‖` and `r_y`, `r_z` the
half-lengths of the chords of `S_y` and `S_z` on `ℓ` (see `UnitSphereFib.Chord`):

* (a) `d < r_y + r_z` (`lemma_3_2_a`);
* (b) `r_z < r_y + d` (`lemma_3_2_b`);
* (c) `r_y < r_z + d` (`lemma_3_2_c`).

The proof of (b) follows the printed one. With `a = ‖y‖`, `b = ‖z‖`, `p = ⟪y, z⟫`, the squared
distance `D = ‖y - z‖² = a² - 2p + b²` and `K = a² b² - p² ≥ 0`, it reduces to
`√(D - b² K) < √(D - a² K) + D` (`sqrt_sub_lt_sqrt_sub_add`); for `a > b` this follows from
`(a - b)² ≤ D - a² K` (from `a³ b < 1`) and `(a + b) K ≤ 2D` (from
`(a² + b²) K - 2 a² b² D = -b² (a² - p)² - a² (p - b²)²`, the angle-free form of
`(a² + b²)(1 - cos² θ) - 2D ≤ 0`).
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace UnitSphereFib

/-- `q < √(ε + q²)` for `ε > 0`. -/
theorem lt_sqrt_add_sq {q ε : ℝ} (hε : 0 < ε) : q < √(ε + q ^ 2) :=
  calc q ≤ |q| := le_abs_self q
    _ < √(ε + q ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg q), sq_abs]
      linarith

/-- The inequality behind Lemma 3.2(b): for `0 ≤ a, b < 1`, `|p| ≤ ab`,
`D = a² - 2p + b² > 0` and `K = a² b² - p²`, `√(D - b² K) < √(D - a² K) + D`. -/
theorem sqrt_sub_lt_sqrt_sub_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a < 1)
    (hb1 : b < 1) (hp : |p| ≤ a * b) (hD : 0 < a ^ 2 - 2 * p + b ^ 2) :
    √(a ^ 2 - 2 * p + b ^ 2 - b ^ 2 * (a ^ 2 * b ^ 2 - p ^ 2)) <
      √(a ^ 2 - 2 * p + b ^ 2 - a ^ 2 * (a ^ 2 * b ^ 2 - p ^ 2)) + (a ^ 2 - 2 * p + b ^ 2) := by
  set D := a ^ 2 - 2 * p + b ^ 2 with hDdef
  set K := a ^ 2 * b ^ 2 - p ^ 2 with hKdef
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hK : 0 ≤ K := by nlinarith
  -- `(a - b)² ≤ D - a² K`, using `a³ b ≤ 1`
  have ha3b : a ^ 2 * (a * b) ≤ 1 := by
    have h1 : a ^ 2 ≤ 1 := by nlinarith
    have h2 : a * b ≤ 1 := by nlinarith
    nlinarith [mul_le_mul h1 h2 hab zero_le_one]
  have step1 : (a - b) ^ 2 ≤ D - a ^ 2 * K := by
    have e : D - a ^ 2 * K - (a - b) ^ 2 = (a * b - p) * (2 - a ^ 2 * (a * b + p)) := by
      rw [hDdef, hKdef]; ring
    have h1 : 0 ≤ a * b - p := by linarith
    have h2 : 0 ≤ 2 - a ^ 2 * (a * b + p) := by nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg h1 h2]
  have hR0 : 0 ≤ D - a ^ 2 * K := le_trans (sq_nonneg _) step1
  set R := √(D - a ^ 2 * K) with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = D - a ^ 2 * K := Real.sq_sqrt hR0
  rw [Real.sqrt_lt' (by positivity)]
  rcases le_or_gt a b with hle | hlt
  · have : a ^ 2 * K ≤ b ^ 2 * K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hle 2) hK
    nlinarith [mul_nonneg hR hD.le]
  · -- `a - b ≤ R`
    have step1' : a - b ≤ R := Real.le_sqrt_of_sq_le step1
    -- `(a + b) K ≤ 2D`
    have step2 : (a + b) * K ≤ 2 * D := by
      rcases eq_or_lt_of_le hab with h0 | h0
      · have hp0 : p = 0 := by
          have : |p| ≤ 0 := by rw [h0]; exact hp
          exact abs_nonpos_iff.1 this
        have : K = 0 := by rw [hKdef, hp0]; nlinarith [h0]
        rw [this]
        linarith
      · have iden : (a ^ 2 + b ^ 2) * K - 2 * (a ^ 2 * b ^ 2) * D =
            -(b ^ 2 * (a ^ 2 - p) ^ 2) - a ^ 2 * (p - b ^ 2) ^ 2 := by
          rw [hDdef, hKdef]; ring
        have h1 : (a ^ 2 + b ^ 2) * K ≤ 2 * (a ^ 2 * b ^ 2) * D := by
          nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (a ^ 2 - p)),
            mul_nonneg (sq_nonneg a) (sq_nonneg (p - b ^ 2))]
        have h2 : (a ^ 2 * b ^ 2) * ((a + b) * K) ≤ (a ^ 2 + b ^ 2) * K := by
          have e1 : a ^ 2 * (a * b ^ 2) ≤ a ^ 2 := by
            have : a * b ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg a]
          have e2 : b ^ 2 * (a ^ 2 * b) ≤ b ^ 2 := by
            have : a ^ 2 * b ≤ 1 := by nlinarith
            nlinarith [sq_nonneg b]
          have : (a ^ 2 * b ^ 2) * (a + b) ≤ a ^ 2 + b ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this hK]
        have hpos : 0 < a ^ 2 * b ^ 2 := by
          have : 0 < (a * b) ^ 2 := by positivity
          nlinarith
        have h5 : (a ^ 2 * b ^ 2) * ((a + b) * K) ≤ (a ^ 2 * b ^ 2) * (2 * D) := by
          linarith [h2.trans h1]
        exact le_of_mul_le_mul_left h5 hpos
    have hamb : 0 ≤ a - b := by linarith
    have h3 : (a - b) * ((a + b) * K) ≤ (a - b) * (2 * D) := mul_le_mul_of_nonneg_left step2 hamb
    have h4 : (a - b) * (2 * D) ≤ R * (2 * D) := mul_le_mul_of_nonneg_right step1' (by linarith)
    nlinarith [sq_nonneg D, mul_pos hD hD]

namespace Ex31

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

open TauCeti

theorem norm_v_swap (hJ : IsHurwitzRadonFamily n J) (y z : Euc (n + 1)) :
    ‖v J z y‖ = ‖v J y z‖ := by
  rw [v_swap hJ, norm_neg]

end Ex31

open Ex31 TauCeti

variable {n : ℕ} {J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1)}

/-- Lemma 3.2(a) of arXiv:2210.13981: for distinct `y, z` in the open unit ball of `ℝ^{n+1}`,
the distance `d = ‖c_y - c_z‖` is less than `r_y + r_z`. -/
theorem lemma_3_2_a (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hyz : y ≠ z) :
    dist (c J y z) (c J z y) < r J y z + r J z y := by
  have hN := norm_v_pos (J := J) hyz
  rw [dist_c hJ hyz, r_eq hyz, r_eq hyz.symm, norm_v_swap hJ y z, ← add_div,
    div_lt_div_iff_of_pos_right hN]
  have h1 : ⟪y, y - z⟫ < √(‖v J y z‖ ^ 2 * (1 - ‖y‖ ^ 2) + ⟪y, y - z⟫ ^ 2) :=
    lt_sqrt_add_sq (mul_pos (by positivity) (by nlinarith [norm_nonneg y]))
  have h2 : ⟪z, z - y⟫ < √(‖v J y z‖ ^ 2 * (1 - ‖z‖ ^ 2) + ⟪z, z - y⟫ ^ 2) :=
    lt_sqrt_add_sq (mul_pos (by positivity) (by nlinarith [norm_nonneg z]))
  have h3 : ⟪y, y - z⟫ + ⟪z, z - y⟫ = ‖y - z‖ ^ 2 := by
    rw [← neg_sub y z, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      real_inner_self_eq_norm_sq]
  linarith

/-- Lemma 3.2(b) of arXiv:2210.13981: for distinct `y, z` in the open unit ball of `ℝ^{n+1}`,
`r_z < r_y + d`, where `d = ‖c_y - c_z‖`. -/
theorem lemma_3_2_b (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hyz : y ≠ z) :
    r J z y < r J y z + dist (c J y z) (c J z y) := by
  have hN := norm_v_pos (J := J) hyz
  rw [dist_c hJ hyz, r_eq hyz, r_eq hyz.symm, norm_v_swap hJ y z, ← add_div,
    div_lt_div_iff_of_pos_right hN]
  have hD : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := norm_sub_sq_real y z
  have hN2 := norm_v_sq hJ y z
  have hy' : ⟪y, y - z⟫ = ‖y‖ ^ 2 - ⟪y, z⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hz' : ⟪z, z - y⟫ = ‖z‖ ^ 2 - ⟪y, z⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have e1 : ‖v J y z‖ ^ 2 * (1 - ‖y‖ ^ 2) + ⟪y, y - z⟫ ^ 2 =
      (‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2) -
        ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫ ^ 2) := by
    rw [hN2, hy', hD]; ring
  have e2 : ‖v J y z‖ ^ 2 * (1 - ‖z‖ ^ 2) + ⟪z, z - y⟫ ^ 2 =
      (‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2) -
        ‖z‖ ^ 2 * (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫ ^ 2) := by
    rw [hN2, hz', hD]; ring
  rw [e1, e2, hD]
  refine sqrt_sub_lt_sqrt_sub_add (norm_nonneg y) (norm_nonneg z) hy hz
    (abs_real_inner_le_norm y z) ?_
  rw [← hD]
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hyz)) 2

/-- Lemma 3.2(c) of arXiv:2210.13981: for distinct `y, z` in the open unit ball of `ℝ^{n+1}`,
`r_y < r_z + d`, where `d = ‖c_y - c_z‖`. -/
theorem lemma_3_2_c (hJ : IsHurwitzRadonFamily n J) {y z : Euc (n + 1)} (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hyz : y ≠ z) :
    r J y z < r J z y + dist (c J y z) (c J z y) := by
  rw [dist_comm]
  exact lemma_3_2_b hJ hz hy hyz.symm

end UnitSphereFib
