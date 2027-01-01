module

public import TopComb.SquareSnap.Board
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Data.Finset.Range

/-!
# A continuous compression of a subdivided interval

On each unit subinterval use one clipped affine ramp. The
thresholds decrease from one interval to the next. Thus any
unit separation covers a whole grid interval after compression.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- The affine function before clipping. -/
def slope (w i : ℕ) (x : ℝ) :=
  ((w : ℝ)+1) * (x-i) + i - w + 1

/-- One clipped ramp. -/
def ramp (w i : ℕ) (x : ℝ) := min 1 (max 0 (slope w i x))

/-- The sum of the contributions from the unit subintervals. -/
def snap (w : ℕ) (x : ℝ) := ∑ i ∈ Finset.range w, ramp w i x

theorem snap_continuous : Continuous (snap w) := by
  unfold snap ramp slope
  fun_prop

theorem ramp_nonnegative (i : ℕ) (x : ℝ) : 0 ≤ ramp w i x :=
  le_min zero_le_one (le_max_left _ _)

theorem snap_bounds (x : ℝ) : 0 ≤ snap w x ∧ snap w x ≤ w := by
  refine ⟨sum_nonneg (fun i _ => ramp_nonnegative i x),?_⟩
  have h : snap w x ≤ ∑ _ ∈ Finset.range w, (1:ℝ) :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  simpa using h

theorem slope_anti (x : ℝ) {i j : ℕ} (h : i ≤ j) : slope w j x ≤ slope w i x := by
  unfold slope
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w : 0 ≤ (w:ℝ))]

theorem below {x : ℝ} {i : ℕ} (hi : i ≤ w) (h : slope w i x ≤ 0) :
    snap w x ≤ i := by
  have he : (∑ j ∈ Finset.range i, ramp w j x) = snap w x := by
    refine sum_subset (Finset.range_mono hi) (fun j _ hj => ?_)
    have hl : i ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj)
    rw [ramp,max_eq_left ((slope_anti x hl).trans h),min_eq_right zero_le_one]
  rw [← he]
  exact (sum_le_sum (s := Finset.range i) (fun j _ =>
    show ramp w j x ≤ 1 from min_le_left _ _)).trans_eq (by simp)

theorem above {x : ℝ} {i : ℕ} (hi : i < w) (h : 1 ≤ slope w i x) :
    (i:ℝ)+1 ≤ snap w x := by
  have he : (∑ j ∈ Finset.range (i+1), ramp w j x) = ∑ _ ∈ Finset.range (i+1), (1:ℝ) := by
    refine sum_congr rfl (fun j hj => ?_)
    have hl : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact min_eq_left ((h.trans (slope_anti x hl)).trans (le_max_right _ _))
  have hs := sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show i+1 ≤ w from hi))
    (fun j _ _ => ramp_nonnegative (w := w) j x)
  rw [he] at hs
  simpa [snap] using hs

end TopComb.SquareSnap
