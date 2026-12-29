module

public import TopComb.WheelPartitions.Geometry
public import TopComb.WheelPartitions.KKM

/-!
# A continuous family of parabolic wheels

For Theorem 1.2 of arXiv:2612.18899, consecutive horizontal spacings
are proportional to the lower-edge mass parameters. The gap below
the closing chord is controlled by the first interior vertex.
-/

@[expose] public section

noncomputable section

namespace TopComb.WheelPartitions

variable {m : ℕ} {x : Label m → ℝ} {R : ℝ}

/-- Normalization for the lower-edge parameters. -/
def den (x : Label m → ℝ) := max (1/3) (1 - x none)

/-- Half the span of the vertex parameters. -/
def width (x : Label m → ℝ) := ∑ i : Fin m, x (some (some i)) / den x

/-- Abscissa of the vertex with index k before dilation. -/
def param (x : Label m → ℝ) (k : ℕ) :=
  2 * (∑ i : Fin m, if i.val < k then x (some (some i)) / den x else 0) - width x

/-- Vertical distance below the closing chord before dilation. -/
def margin (x : Label m → ℝ) := width x * (width x - |param x 1|) / 8

/-- Height of the center in the parabolic model. -/
def height (x : Label m → ℝ) := width x ^ 2 - margin x

/-- Wheel parameters with a translation and dilation at scale R. -/
def shape (R : ℝ) (x : Label m → ℝ) : Frame m :=
  ⟨param x, width x, height x, R * (height x - 1/2),
    x none + max 0 (3 * x none - 1) * (10 * R / margin x)⟩

theorem den_pos (x : Label m → ℝ) : 0 < den x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/3) (le_max_left _ _)

theorem param_zero (x : Label m → ℝ) : param x 0 = -width x := by simp [param]

theorem param_end (x : Label m → ℝ) : param x m = width x := by
  simp only [param, Fin.isLt, ite_true, width]
  ring

theorem param_step (x : Label m → ℝ) (i : Fin m) :
    param x (i.val + 1) - param x i.val = 2*x (some (some i)) / den x := by
  unfold param
  rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [mul_div_assoc]
  · intro j _ hji
    rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hji (Fin.ext e)) with h | h
    · simp [h, Nat.lt_succ_of_lt h]
    · simp [h.not_gt, show ¬ j.val < i.val + 1 by omega]
  · simp

theorem param_lt (hx : x ∈ positive (Label m)) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    param x i < param x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := param_step x ⟨j, by omega⟩
    have he : param x j < param x (j + 1) :=
      sub_pos.mp (h.symm ▸ div_pos (mul_pos (by norm_num) (hx.1 _)) (den_pos _))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h'
    · exact he
    · exact (ih h' (by omega)).trans he

theorem width_eq (hx : x ∈ positive (Label m)) :
    width x = (1 - x none - x (some none)) / den x := by
  have he := hx.2
  rw [Fintype.sum_option, Fintype.sum_option] at he
  unfold width
  rw [← Finset.sum_div]
  congr 1
  linarith

theorem shape_width_le (hx : x ∈ positive (Label m)) : (shape R x).w ≤ 1 := by
  change width x ≤ 1
  rw [width_eq hx, div_le_iff₀ (den_pos x), one_mul]
  exact (sub_le_self _ (hx.1 _).le).trans (le_max_right _ _)

theorem shape_outer (hx : x ∈ positive (Label m)) (ht : x none ≤ 2/3) :
    (shape R x).w = 1 - x (some none) / (1 - x none) := by
  change width x = _
  rw [width_eq hx, den, max_eq_right (by linarith : 1/3 ≤ 1 - x none), sub_div,
    div_self (by linarith : 1 - x none ≠ 0)]

theorem shape_step (_hx : x ∈ positive (Label m)) (i : Fin m) :
    (shape R x).t (i.val + 1) - (shape R x).t i.val =
      2*x (some (some i)) / max (1/3) (1 - x none) := param_step x i

theorem param_interior (hm : 2 ≤ m) (hx : x ∈ positive (Label m)) :
    |param x 1| < width x := by
  apply abs_lt.mpr
  constructor
  · rw [← param_zero]
    exact param_lt hx (by decide) (by omega)
  · simpa only [param_end] using (param_lt hx (i := 1) (j := m) hm le_rfl)

theorem margin_pos (hm : 2 ≤ m) (hx : x ∈ positive (Label m)) : 0 < margin x :=
  div_pos (mul_pos ((abs_nonneg _).trans_lt (param_interior hm hx))
    (sub_pos.mpr (param_interior hm hx))) (by norm_num)

theorem lower_estimate (hm : 2 ≤ m) (hx : x ∈ positive (Label m)) {i : ℕ} (hi : i < m) :
    7 * margin x ≤ height x + param x i * param x (i+1) := by
  have hw := (abs_nonneg _).trans_lt (param_interior hm hx)
  suffices h : -(width x * |param x 1|) ≤ param x i * param x (i+1) by
    unfold height margin
    linarith
  rcases i with _ | k
  · rw [param_zero, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self _) hw.le)
  have h₁ : param x 1 ≤ param x (k+1) := by
    rcases k with _ | k
    · exact le_rfl
    · exact (param_lt hx (by omega) (by omega)).le
  have h₂ : param x (k+1+1) ≤ width x := by
    rcases Nat.eq_or_lt_of_le hi with he | he
    · rw [show k + 1 + 1 = m from he, param_end]
    · simpa only [param_end] using (param_lt hx he le_rfl).le
  have h₃ := param_lt hx (i := k+1) (j := k+1+1) (by omega) hi
  rcases le_total 0 (param x (k+1+1)) with hp | hn
  · have h₄ := mul_le_mul_of_nonneg_right ((neg_abs_le _).trans h₁) hp
    have h₅ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (param x 1))
    nlinarith
  · exact (neg_nonpos.mpr (mul_nonneg hw.le (abs_nonneg _))).trans
      (mul_nonneg_of_nonpos_of_nonpos (h₃.le.trans hn) hn)

theorem shape_valid (hm : 2 ≤ m) (hR : 0 < R) (hx : x ∈ positive (Label m)) :
    (shape R x).Valid := by
  have he := margin_pos hm hx
  refine ⟨hm, param_zero _, param_end _, fun _ _ => param_lt hx, fun i hi => ?_,
    sub_lt_self _ he, ?_⟩
  · exact (mul_pos (by norm_num : (0 : ℝ) < 7) he).trans_le (lower_estimate hm hx hi)
  · exact add_pos_of_pos_of_nonneg (hx.1 _)
      (mul_nonneg (le_max_left _ _) (div_nonneg (by positivity) he.le))

theorem shape_gap (hm : 2 ≤ m) (_hR : 0 < R) (hx : x ∈ positive (Label m)) (i : Edge m) :
    (shape R x).gap none ≤ (shape R x).gap i := by
  cases i with
  | none => exact le_rfl
  | some i =>
    change width x ^ 2 - height x ≤ height x + param x i.val * param x (i.val+1)
    have he : width x ^ 2 - height x = margin x := sub_sub_cancel _ _
    rw [he]
    exact le_trans (by linarith [margin_pos hm hx] : margin x ≤ 7 * margin x)
      (lower_estimate hm hx i.isLt)

end TopComb.WheelPartitions
