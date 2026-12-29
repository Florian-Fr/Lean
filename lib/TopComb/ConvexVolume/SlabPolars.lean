module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import TopComb.ConvexVolume.BallAsymptotics
import TopComb.ConvexVolume.BlaschkeSantalo
import TopComb.ConvexVolume.SlabVolumes
import TopComb.FinslerVolume.CubeVolumes

/-!
# Intersections of slabs and convex hulls

The polar of the convex hull of the points `± u i` is the intersection of the slabs
`|⟪u i, x⟫| ≤ 1`. The Blaschke–Santaló inequality turns lower bounds for the volume of the
intersection into upper bounds for the volume of the convex hull of the points `u i`.

## Main results

* `TopComb.volume_convexHull_mul_volume_slabs_le`: the product of the volume of the convex hull of
  the points `u i` and the volume of the intersection of the slabs is at most the square of the
  volume of the unit ball.
* `TopComb.volume_convexHull_le_rpow_twelve_mul_log_div`: the convex hull of `N` points of the unit
  ball of an `n`-dimensional space has at most the `(12 / n * log (N / n + 1)) ^ (n / 2)`-fold
  volume of the ball.
* `TopComb.volume_closedBall_sq_le`: the square of the volume of the `n`-dimensional unit ball is
  at most `(2 π) ^ n / n!`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2.
-/

public section

open MeasureTheory Set Real Module Metric
open scoped ENNReal RealInnerProductSpace Pointwise Nat

open TopComb.FinslerVolume

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Slabs and convex hulls** (J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2). The
product of the volume of the convex hull of finitely many points `u i` and of the volume of the
intersection of the slabs `|⟪u i, x⟫| ≤ 1` is at most the square of the volume of the unit ball. -/
theorem volume_convexHull_mul_volume_slabs_le {ι : Type*} [Finite ι] (u : ι → E) :
    volume (convexHull ℝ (range u)) * volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} ≤
      volume (closedBall (0 : E) 1) ^ 2 := by
  set V : Set E := range u ∪ range fun i ↦ -u i with hV
  have hVf : V.Finite := (finite_range _).union (finite_range _)
  have hneg : -V = V := by
    ext x
    simp only [hV, Set.mem_neg, mem_union, mem_range, neg_eq_iff_eq_neg, neg_neg]
    rw [or_comm]
  have hp : InnerProductSpace.oneSidedPolar (convexHull ℝ V) =
      {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
    rw [InnerProductSpace.oneSidedPolar_convexHull]
    ext x
    simp only [hV, InnerProductSpace.mem_oneSidedPolar, mem_union, mem_range, or_imp, forall_and,
      forall_exists_index, forall_apply_eq_imp_iff, inner_neg_left, mem_ofPred_eq, abs_le']
  rw [← hp]
  refine le_trans (mul_le_mul' (measure_mono (convexHull_mono subset_union_left)) le_rfl)
    (volume_mul_volume_oneSidedPolar_le_of_neg_mem (hVf.isCompact_convexHull (𝕜 := ℝ))
      (convex_convexHull ℝ V) fun x hx ↦ ?_)
  rwa [← Set.mem_neg, ← convexHull_neg (𝕜 := ℝ), hneg]

/-- **Convex hulls of few points in a ball** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 13.2.1). The convex hull of `N` points of the unit ball of an `n`-dimensional space has at
most the `(12 / n * log (N / n + 1)) ^ (n / 2)`-fold volume of the ball. The constant is smaller
than that of `TopComb.volume_convexHull_le_rpow_log_div`. -/
theorem volume_convexHull_le_rpow_twelve_mul_log_div {V : Set E} {N : ℕ} (hV : V.Finite)
    (hVB : V ⊆ closedBall 0 1) (hN : V.ncard ≤ N) :
    volume.real (convexHull ℝ V) ≤
      (12 * log (N / finrank ℝ E + 1) / finrank ℝ E) ^ ((finrank ℝ E : ℝ) / 2) *
        volume.real (closedBall (0 : E) 1) := by
  have : Fintype V := hV.fintype
  have hcard : (Fintype.card V : ℝ) ≤ N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact_mod_cast hN
  set q := (12 * log (N / finrank ℝ E + 1) / finrank ℝ E) ^ ((finrank ℝ E : ℝ) / 2) with hq
  have hlog {a : ℝ} (ha : 0 ≤ a) : 0 ≤ log (a / finrank ℝ E + 1) :=
    log_nonneg (le_add_of_nonneg_left (by positivity))
  have hq0 : 0 ≤ q := rpow_nonneg (by have := hlog (Nat.cast_nonneg N); positivity) _
  set B := volume (closedBall (0 : E) 1) with hB
  have hB0 : B ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have hBt : B ≠ ∞ := measure_closedBall_lt_top.ne
  set S := volume {x : E | ∀ i : V, |⟪(i : E), x⟫| ≤ 1} with hS
  have h1 : B / S ≤ ENNReal.ofReal q := by
    refine (volume_closedBall_div_volume_slabs_le (fun i : V ↦ (i : E))
      fun i ↦ by simpa using hVB i.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hlog (Nat.cast_nonneg (Fintype.card V))
    refine rpow_le_rpow (by positivity) ?_ (by positivity)
    gcongr
  have h2 : volume (convexHull ℝ V) * S ≤ B ^ 2 := by
    have h3 := volume_convexHull_mul_volume_slabs_le fun i : V ↦ (i : E)
    rwa [Subtype.range_coe] at h3
  have h3 : volume (convexHull ℝ V) ≤ ENNReal.ofReal q * B := by
    have hS0 : S ≠ 0 := by
      intro h
      rw [h, ENNReal.div_zero hB0] at h1
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
    refine le_trans ?_ (mul_le_mul' h1 le_rfl)
    rcases eq_or_ne S ∞ with hSt | hSt
    · have h4 : volume (convexHull ℝ V) = 0 := by
        by_contra h5
        rw [hSt, ENNReal.mul_top h5] at h2
        exact ENNReal.pow_ne_top hBt (top_le_iff.1 h2)
      rw [h4]
      exact zero_le
    · rw [← ENNReal.mul_div_right_comm, ← sq]
      exact (ENNReal.le_div_iff_mul_le (.inl hS0) (.inl hSt)).2 h2
  rw [Measure.real, Measure.real, ← ENNReal.toReal_ofReal hq0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) h3

private theorem euclideanBallVolume_sq_le :
    ∀ n : ℕ, euclideanBallVolume n ^ 2 ≤ (2 * π) ^ n / n !
  | 0 => by simp [euclideanBallVolume_eq]
  | 1 => by
    rw [euclideanBallVolume_one]
    norm_num
    linarith [pi_gt_three]
  | n + 2 => by
    have ih := euclideanBallVolume_sq_le n
    have h0 : (0 : ℝ) < n ! := by positivity
    rw [euclideanBallVolume_add_two, mul_pow]
    calc euclideanBallVolume n ^ 2 * (2 * π / (n + 2)) ^ 2
        ≤ (2 * π) ^ n / n ! * (2 * π / (n + 2)) ^ 2 := by gcongr
      _ = (2 * π) ^ (n + 2) / (n ! * ((n + 2) * (n + 2))) := by
        field_simp
        ring
      _ ≤ (2 * π) ^ (n + 2) / (n ! * ((n + 1) * (n + 2))) := by
        gcongr
        linarith
      _ = (2 * π) ^ (n + 2) / ((n + 2 : ℕ) ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring

variable (E) in
/-- The square of the volume of the unit ball of an `n`-dimensional Euclidean space is at most
`(2 π) ^ n / n!` (J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2). -/
theorem volume_closedBall_sq_le :
    volume (closedBall (0 : E) 1) ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ finrank ℝ E / (finrank ℝ E)!) := by
  rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume) (x := (0 : E))).ne,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := euclideanBallVolume_sq_le (finrank ℝ E)
  rwa [← volume_real_closedBall_eq_euclideanBallVolume] at h

end TopComb
