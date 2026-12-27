module

public import TopComb.ConvexVolume.EmpiricalAverages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Convex hulls of few points in a ball have small volume

Let `V` be a set of at most `N` points of the unit ball of an `n`-dimensional real inner product
space. The volume of its convex hull, divided by the volume of the ball, is at most
`(50 ln(N / n + 1) / n)^(n/2)`, and also at most `(10 ln N / n)^(n/2)`. So a polytope in the ball
whose number of vertices is polynomial in `n` has very small volume.

The proof uses the covering of the hull by balls around the means of the multisets of `k` points
from `TopComb.ConvexVolume.EmpiricalAverages`, with `k` about `n / (2 ln(N / n + 1))`, or about
`n / ln N`.

## Main results

* `TopComb.volume_convexHull_le_rpow_log_div`: the first bound.
* `TopComb.volume_convexHull_le_rpow_log`: the second bound.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 13.2.1 and (13.1).
* I. Bárány, Z. Füredi, *Computing the volume is difficult*, Discrete Comput. Geom. 2 (1987).
-/

public section

open MeasureTheory Metric Module Set Real

namespace TopComb

/-! ### Numerical bounds -/

/-- The number of multisets of `k` elements of a set with `N` elements is at most `N ^ k`. -/
theorem multichoose_le_pow (N k : ℕ) : N.multichoose k ≤ N ^ k := by
  induction N generalizing k with
  | zero => cases k <;> simp
  | succ N ih =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.multichoose_succ_succ]
      calc N.multichoose (k + 1) + (N + 1).multichoose k ≤ N ^ (k + 1) + (N + 1) ^ k :=
            add_le_add (ih _) ihk
        _ ≤ N * (N + 1) ^ k + (N + 1) ^ k := by
            rw [pow_succ']
            gcongr
            omega
        _ = (N + 1) ^ (k + 1) := by ring

/-- The number of multisets of `k` elements of a set with `N` elements is at most
`(e (1 + N / k))^k`. -/
theorem multichoose_le_exp (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (N.multichoose k : ℝ) ≤ exp (k * (1 + log (1 + N / k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < 1 + N / k := by positivity
  have h2 : ((N + k - 1 : ℕ) : ℝ) ≤ k * (1 + N / k) := by
    have : ((N + k - 1 : ℕ) : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast Nat.sub_le _ _
    rw [mul_add, mul_one, mul_div_cancel₀ _ hk'.ne']
    push_cast at this
    linarith
  calc (N.multichoose k : ℝ) ≤ ((N + k - 1 : ℕ) : ℝ) ^ k / k.factorial := by
        rw [Nat.multichoose_eq]
        exact Nat.choose_le_pow_div _ _
    _ ≤ (k * (1 + N / k)) ^ k / k.factorial := by gcongr
    _ = (k : ℝ) ^ k / k.factorial * (1 + N / k) ^ k := by rw [mul_pow]; ring
    _ ≤ exp k * (1 + N / k) ^ k := by
        gcongr
        exact pow_div_factorial_le_exp _ hk'.le _
    _ = exp (k * (1 + log (1 + N / k))) := by
        rw [mul_add, exp_add, mul_one, mul_comm (k : ℝ) (log _), exp_mul, exp_log h1, rpow_natCast]

/-- The form in which the parameter `k` enters. -/
private theorem mul_pow_le_rpow {M a c : ℝ} {k n : ℕ} (hk : 0 < k) (hc : 0 < c) (hM : M ≤ exp a)
    (ha : a ≤ n / 2 * log (c * k)) : M * (1 / √k) ^ n ≤ c ^ ((n : ℝ) / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 / √(k : ℝ)) ^ n * (k : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [sqrt_eq_rpow, one_div, inv_pow, ← rpow_natCast, ← rpow_mul hk'.le,
      show 1 / 2 * (n : ℝ) = n / 2 by ring]
    exact inv_mul_cancel₀ (by positivity)
  have h2 : M ≤ c ^ ((n : ℝ) / 2) * (k : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← mul_rpow hc.le hk'.le, rpow_def_of_pos (by positivity)]
    exact hM.trans (exp_le_exp.2 (by linarith))
  calc M * (1 / √k) ^ n ≤ c ^ ((n : ℝ) / 2) * (k : ℝ) ^ ((n : ℝ) / 2) * (1 / √k) ^ n := by gcongr
    _ = c ^ ((n : ℝ) / 2) * ((1 / √k) ^ n * (k : ℝ) ^ ((n : ℝ) / 2)) := by ring
    _ = c ^ ((n : ℝ) / 2) := by rw [h1, mul_one]

private theorem one_add_log_le {x : ℝ} (hx : 1 ≤ x) :
    1 + log (1 + 2 * x * log (x + 1)) ≤ 61 / 20 * log (x + 1) := by
  have hx0 : 0 < x + 1 := by linarith
  have h2 := log_two_gt_d9
  have hL : log 2 ≤ log (x + 1) := log_le_log two_pos (by linarith)
  have hL' : log (x + 1) ≤ x := by linarith [log_le_sub_one_of_pos hx0]
  have h3 : log 3 ≤ 8 / 5 * log 2 := by
    have h : log ((3 : ℝ) ^ 5) ≤ log (2 ^ 8) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith
  have h4 : 1 + 2 * x * log (x + 1) ≤ 3 / 2 ^ 3 * (x + 1) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by nlinarith [sq_nonneg (x - 1)] :
      0 ≤ 3 * x ^ 2 - 4 * x + 5), mul_le_mul_of_nonneg_left hL' (by linarith : 0 ≤ 2 * x)]
  have h5 : log (1 + 2 * x * log (x + 1)) ≤ log 3 - 3 * log 2 + 3 * log (x + 1) := by
    refine (log_le_log (by nlinarith) h4).trans (le_of_eq ?_)
    rw [log_mul (by norm_num) (by positivity), log_div (by norm_num) (by norm_num), log_pow,
      log_pow]
    push_cast
    ring
  linarith

/-! ### The bounds -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Set E} {N : ℕ}

private theorem volume_convexHull_le_ball (hVB : V ⊆ closedBall 0 1) :
    volume.real (convexHull ℝ V) ≤ volume.real (closedBall (0 : E) 1) :=
  measureReal_mono (convexHull_min hVB (convex_closedBall 0 1)) measure_closedBall_lt_top.ne

private theorem volume_convexHull_le_multichoose (hV : V.Finite) (hVB : V ⊆ closedBall 0 1)
    {k : ℕ} (hk : 0 < k) :
    volume.real (convexHull ℝ V) ≤ V.ncard.multichoose k * (1 / √k) ^ finrank ℝ E *
      volume.real (closedBall (0 : E) 1) := by
  have := hV.fintype
  have h := volume_convexHull_range_le (v := ((↑) : V → E)) zero_le_one
    (fun i ↦ mem_closedBall_zero_iff.1 (hVB i.2)) hk
  rwa [Subtype.range_coe, Nat.card_coe_set_eq] at h

/-- **Polytopes with few vertices have small volume.** Let `V` be a set of at most `N` points of
the unit ball of an `n`-dimensional space. The volume of the convex hull of `V` is at most
`(50 ln(N / n + 1) / n)^(n / 2)` times the volume of the ball. This is Theorem 13.2.1 of
J. Matoušek, *Lectures on Discrete Geometry*, with an explicit constant. -/
theorem volume_convexHull_le_rpow_log_div (hV : V.Finite) (hVB : V ⊆ closedBall 0 1)
    (hN : V.ncard ≤ N) :
    volume.real (convexHull ℝ V) ≤
      (50 * log (N / finrank ℝ E + 1) / finrank ℝ E) ^ ((finrank ℝ E : ℝ) / 2) *
        volume.real (closedBall (0 : E) 1) := by
  set n := finrank ℝ E with hn
  have hL0 : 0 ≤ log ((N : ℝ) / n + 1) :=
    log_nonneg (le_add_of_nonneg_left (by positivity))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simpa [h0] using volume_convexHull_le_ball hVB
  rcases le_or_gt N n with h1 | h1
  · rw [measureReal_def, volume_convexHull_eq_zero_of_card_le hV (hN.trans h1), ENNReal.toReal_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hx : (1 : ℝ) ≤ N / n := by
    rw [le_div_iff₀ hn0, one_mul]
    exact_mod_cast h1.le
  set x : ℝ := N / n with hxdef
  set L := log (x + 1) with hLdef
  have h2 := log_two_gt_d9
  have hL : log 2 ≤ L := log_le_log two_pos (by linarith)
  have hLp : 0 < L := by linarith
  rcases le_or_gt (n : ℝ) (50 * L) with h3 | h3
  · refine (volume_convexHull_le_ball hVB).trans (le_mul_of_one_le_left measureReal_nonneg ?_)
    exact one_le_rpow ((one_le_div hn0).2 h3) (by positivity)
  set k := ⌈(n : ℝ) / (2 * L)⌉₊ with hkdef
  have hk1 : (n : ℝ) / (2 * L) ≤ k := Nat.le_ceil _
  have hk0' : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hk2 : (k : ℝ) * L ≤ 13 / 25 * n := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / (2 * L) by positivity)).le
    calc (k : ℝ) * L ≤ (n / (2 * L) + 1) * L := by gcongr
      _ = n / 2 + L := by field_simp
      _ ≤ 13 / 25 * n := by linarith
  refine (volume_convexHull_le_multichoose hV hVB hk0).trans ?_
  gcongr
  refine mul_pow_le_rpow hk0 (by positivity) (multichoose_le_exp _ hk0) ?_
  have h25 : 23 / 5 * log 2 ≤ log (50 * L / n * k) := by
    have h : log ((2 : ℝ) ^ 23) ≤ log (25 ^ 5) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at h
    push_cast at h
    have h' : log 25 ≤ log (50 * L / n * k) := by
      refine log_le_log (by norm_num) ?_
      calc (25 : ℝ) = 50 * L / n * (n / (2 * L)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    linarith
  have hNk : (V.ncard : ℝ) / k ≤ 2 * x * L := by
    rw [div_le_iff₀ hk0']
    calc (V.ncard : ℝ) ≤ N := by exact_mod_cast hN
      _ = 2 * x * L * (n / (2 * L)) := by rw [hxdef]; field_simp
      _ ≤ _ := by gcongr
  calc (k : ℝ) * (1 + log (1 + V.ncard / k)) ≤ k * (1 + log (1 + 2 * x * L)) := by gcongr
    _ ≤ k * (61 / 20 * L) := by gcongr; exact one_add_log_le hx
    _ = 61 / 20 * (k * L) := by ring
    _ ≤ 61 / 20 * (13 / 25 * n) := by gcongr
    _ ≤ n / 2 * (23 / 5 * log 2) := by nlinarith
    _ ≤ _ := by gcongr

/-- **The bound with `ln N`.** Let `V` be a set of at most `N` points of the unit ball of an
`n`-dimensional space. The volume of the convex hull of `V` is at most `(10 ln N / n)^(n / 2)` times
the volume of the ball. This is (13.1) in J. Matoušek, *Lectures on Discrete Geometry*, with an
explicit constant. -/
theorem volume_convexHull_le_rpow_log (hV : V.Finite) (hVB : V ⊆ closedBall 0 1)
    (hN : V.ncard ≤ N) :
    volume.real (convexHull ℝ V) ≤
      (10 * log N / finrank ℝ E) ^ ((finrank ℝ E : ℝ) / 2) *
        volume.real (closedBall (0 : E) 1) := by
  set n := finrank ℝ E with hn
  have hL0 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simpa [h0] using volume_convexHull_le_ball hVB
  rcases le_or_gt N 1 with h1 | h1
  · rw [measureReal_def, volume_convexHull_eq_zero_of_card_le hV (hN.trans (h1.trans h0)),
      ENNReal.toReal_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans h1)
  have h2 := log_two_gt_d9
  have hL : log 2 ≤ log N := log_le_log two_pos (by exact_mod_cast h1)
  set L := log (N : ℝ) with hLdef
  have hLp : 0 < L := by linarith
  rcases le_or_gt (n : ℝ) (10 * L) with h3 | h3
  · refine (volume_convexHull_le_ball hVB).trans (le_mul_of_one_le_left measureReal_nonneg ?_)
    exact one_le_rpow ((one_le_div hn0).2 h3) (by positivity)
  set k := ⌈(n : ℝ) / L⌉₊ with hkdef
  have hk1 : (n : ℝ) / L ≤ k := Nat.le_ceil _
  have hk0' : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hk2 : (k : ℝ) * L ≤ 11 / 10 * n := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / L by positivity)).le
    calc (k : ℝ) * L ≤ (n / L + 1) * L := by gcongr
      _ = n + L := by field_simp
      _ ≤ 11 / 10 * n := by linarith
  refine (volume_convexHull_le_multichoose hV hVB hk0).trans ?_
  gcongr
  refine mul_pow_le_rpow (a := k * L) hk0 (by positivity) ?_ ?_
  · calc (V.ncard.multichoose k : ℝ) ≤ (V.ncard : ℝ) ^ k := by exact_mod_cast multichoose_le_pow _ _
      _ ≤ (N : ℝ) ^ k := by gcongr
      _ = exp (k * L) := by rw [mul_comm, exp_mul, hLdef, exp_log hN0, rpow_natCast]
  · have h10 : 33 / 10 * log 2 ≤ log (10 * L / n * k) := by
      have h : log ((2 : ℝ) ^ 33) ≤ log (10 ^ 10) := log_le_log (by norm_num) (by norm_num)
      rw [log_pow, log_pow] at h
      push_cast at h
      have h' : log 10 ≤ log (10 * L / n * k) := by
        refine log_le_log (by norm_num) ?_
        calc (10 : ℝ) = 10 * L / n * (n / L) := by field_simp
          _ ≤ _ := by gcongr
      linarith
    calc (k : ℝ) * L ≤ 11 / 10 * n := hk2
      _ ≤ n / 2 * (33 / 10 * log 2) := by nlinarith
      _ ≤ _ := by gcongr

end TopComb
