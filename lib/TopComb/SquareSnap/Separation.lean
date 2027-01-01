module

public import TopComb.SquareSnap.Ramp

/-!
# From unit separation to grid separation

Take the first ramp with value zero at the smaller coordinate.
It has value one at the larger coordinate. Every grid threshold
already separating a pair also separates its compressed positions.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace TopComb.SquareSnap

variable {n w h : ℕ}

variable {x y : ℝ} {i : ℕ}

theorem flat_left (hi : i < w) (hx : x ≤ i) : slope w i x ≤ 0 := by
  have hh : (i:ℝ)+1 ≤ w := by exact_mod_cast hi
  unfold slope
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (w:ℝ)+1) (sub_nonpos.mpr hx)]

theorem flat_right (w : ℕ) (hy : (i:ℝ)+1 ≤ y) : 1 ≤ slope w i y := by
  unfold slope
  linarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ y-i by linarith)
    (by positivity : 0 ≤ (w:ℝ)+1),Nat.cast_nonneg (α := ℝ) i]

theorem snap_step (hx : 0 ≤ x) (hy : y ≤ w) (h : x+1 ≤ y) :
    GridSep (snap w x) (snap w y) := by
  have hw : (0:ℝ) < w := by linarith
  have ht : 0 < w := by exact_mod_cast hw
  have hd : ∃ j : ℕ, j < w ∧ slope w j x ≤ 0 := by
    refine ⟨w-1,by omega,flat_left (by omega) ?_⟩
    rw [Nat.cast_sub ht,Nat.cast_one]
    linarith
  let k := Nat.find hd
  have hs : k < w ∧ slope w k x ≤ 0 := Nat.find_spec hd
  refine ⟨k,below hs.1.le hs.2,above hs.1 ?_⟩
  have hm (j : ℕ) (hj : j < k) : 0 < slope w j x :=
    lt_of_not_ge fun u => Nat.find_min hd hj ⟨hj.trans hs.1,u⟩
  generalize k = j at hm ⊢
  cases j with
  | zero => apply flat_right; simp; linarith
  | succ i =>
    have hp := hm i (by omega)
    unfold slope at hp ⊢
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ)+1 by positivity)]

theorem preserves (hy : y ≤ w) (hx : x ≤ i) (h : (i:ℝ)+1 ≤ y) :
    snap w x ≤ i ∧ (i:ℝ)+1 ≤ snap w y := by
  have hk : i < w := by exact_mod_cast (show (i:ℝ)+1 ≤ w from h.trans hy)
  exact ⟨below hk.le (flat_left hk hx),above hk (flat_right w h)⟩

end TopComb.SquareSnap
