module

public import Drawable.SnakeDefs

/-! # The total dissection of the snake

The snake of Section 4 of arXiv:2004.01049 (with `r = 1.001`) is totally dissected by twelve
rays from the center `O` in the directions `k · 30°`, with `a = 2.964`, `b = 3.735` and
`d = 0.793` (Definition 4.5): both the interior region of the snake and its closure are.

Along each ray the snake has a segment covering the distances `[e r, K r] ⊇ [2.964, 3.735]`
from `O`. The twenty-four open rectangles miss the snake: the segments lie on the rays, which
meet at angles of at least `30°`; the circles of the arcs miss the rectangles, or the arcs
leave the rays beyond the rectangles or closer to `O` than them. The rectangles are connected, so
each lies in one component of the complement of the snake. On the side of the interior normal of
the segment on a ray the rectangle meets the interior region, so it lies in it; on the other side
the rectangle contains a point outside the closure of the interior region, so it misses this
closure. The snake runs outward and inward along consecutive rays, so the colors alternate.

The computations are done for the unit snake `snakeUnit`, with `snake t = r • snakeUnit (t / r)`.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace Drawable

/-! ### Regions near the rays -/

/-- The points near the ray from `O` in the unit direction `e`, at the scale of the unit snake:
scaled by `r = 1.001`, this set contains both rectangles with `a = 2.964`, `b = 3.735`,
`d = 0.793` on the two sides of the ray. -/
def snakeDissectBad (e : P) : Set P :=
  {x | 2.961 < along e x ∧ along e x < 3.7315 ∧ across e x ≠ 0 ∧
    -0.7923 < across e x ∧ across e x < 0.7923}

theorem snakeDissect_along_add (e x y : P) : along e (x + y) = along e x + along e y := by
  simp only [along, PiLp.add_apply]; ring

theorem snakeDissect_across_add (e x y : P) : across e (x + y) = across e x + across e y := by
  simp only [across, PiLp.add_apply]; ring

theorem snakeDissect_along_smul (e x : P) (c : ℝ) : along e (c • x) = c * along e x := by
  simp only [along, PiLp.smul_apply, smul_eq_mul]; ring

theorem snakeDissect_across_smul (e x : P) (c : ℝ) : across e (c • x) = c * across e x := by
  simp only [across, PiLp.smul_apply, smul_eq_mul]; ring

theorem snakeDissect_along_neg (e x : P) : along (-e) x = along e (-x) := by
  simp only [along, PiLp.neg_apply]; ring

theorem snakeDissect_across_neg (e x : P) : across (-e) x = across e (-x) := by
  simp only [across, PiLp.neg_apply]; ring

/-- The coordinate of a unit vector along another unit vector. -/
theorem snakeDissect_along_dir (θ ψ : ℝ) :
    along (angleDirection θ) (angleDirection ψ) = cos (ψ - θ) := by
  simp only [along, angleDirection, pt_zero, pt_one, cos_sub]

/-- The coordinate of a unit vector across another unit vector. -/
theorem snakeDissect_across_dir (θ ψ : ℝ) :
    across (angleDirection θ) (angleDirection ψ) = sin (ψ - θ) := by
  simp only [across, angleDirection, pt_zero, pt_one, sin_sub]

/-- The half-turn about `O` exchanges the regions near opposite rays. -/
theorem snakeDissect_bad_neg {e x : P} : -x ∈ snakeDissectBad e ↔ x ∈ snakeDissectBad (-e) := by
  simp only [snakeDissectBad, mem_ofPred_eq, snakeDissect_along_neg, snakeDissect_across_neg]

/-- `sin (m π / 6)` vanishes or has absolute value at least `1 / 2`. -/
theorem snakeDissect_sin (m : ℤ) : sin (m * π / 6) = 0 ∨ 1 / 2 ≤ |sin (m * π / 6)| := by
  have hm : m * π / 6 = ((m % 12 : ℤ) : ℝ) * π / 6 + ((m / 12 : ℤ) : ℝ) * (2 * π) := by
    have := Int.emod_add_mul_ediv m 12
    have h : (m : ℝ) = ((m % 12 : ℤ) : ℝ) + 12 * ((m / 12 : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [h]; ring
  rw [hm, sin_add_int_mul_two_pi]
  have h0 : 0 ≤ m % 12 := Int.emod_nonneg m (by norm_num)
  have h1 : m % 12 < 12 := Int.emod_lt_of_pos m (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
  generalize m % 12 = n at *
  have hs : ∀ x : ℝ, sin (x + π) = - sin x := sin_add_pi
  interval_cases n <;> push_cast
  · simp
  · right; rw [show (1:ℝ) * π / 6 = π / 6 by ring, sin_pi_div_six]; norm_num
  · right; rw [show (2:ℝ) * π / 6 = π / 3 by ring, sin_pi_div_three, abs_of_pos (by positivity)]
    linarith
  · right; rw [show (3:ℝ) * π / 6 = π / 2 by ring, sin_pi_div_two]; norm_num
  · right; rw [show (4:ℝ) * π / 6 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three,
      abs_of_pos (by positivity)]; linarith
  · right; rw [show (5:ℝ) * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]; norm_num
  · left; rw [show (6:ℝ) * π / 6 = π by ring, sin_pi]
  · right; rw [show (7:ℝ) * π / 6 = π / 6 + π by ring, hs, sin_pi_div_six]; norm_num
  · right; rw [show (8:ℝ) * π / 6 = π / 3 + π by ring, hs, sin_pi_div_three, abs_neg,
      abs_of_pos (by positivity)]; linarith
  · right; rw [show (9:ℝ) * π / 6 = π / 2 + π by ring, hs, sin_pi_div_two]; norm_num
  · right; rw [show (10:ℝ) * π / 6 = (π - π / 3) + π by ring, hs, sin_pi_sub, sin_pi_div_three,
      abs_neg, abs_of_pos (by positivity)]; linarith
  · right; rw [show (11:ℝ) * π / 6 = (π - π / 6) + π by ring, hs, sin_pi_sub, sin_pi_div_six]
    norm_num

/-- A point on a ray at an angle that is a multiple of `30°` to `e` is not near `e`. -/
theorem snakeDissect_seg {l θ ψ : ℝ} (hl : 0 ≤ l)
    (hs : sin (ψ - θ) = 0 ∨ 1 / 2 ≤ |sin (ψ - θ)|) :
    l • angleDirection ψ ∉ snakeDissectBad (angleDirection θ) := by
  rintro ⟨h1, -, h3, h4, h5⟩
  rw [snakeDissect_along_smul, snakeDissect_along_dir] at h1
  rw [snakeDissect_across_smul, snakeDissect_across_dir] at h3 h4 h5
  rcases hs with hs | hs
  · exact h3 (by rw [hs, mul_zero])
  · have hc := cos_le_one (ψ - θ)
    have hlc : l * cos (ψ - θ) ≤ l := by nlinarith
    have : l * (1 / 2) ≤ |l * sin (ψ - θ)| := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left hs hl
    have : |l * sin (ψ - θ)| < 0.7923 := abs_lt.2 ⟨h4, h5⟩
    linarith

/-- The rays in the directions `j π / 6` stay away from the regions near the rays in the
directions `k π / 6`. -/
theorem snakeDissect_seg_int {l : ℝ} (hl : 0 ≤ l) (j k : ℤ) :
    l • angleDirection (j * π / 6) ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  apply snakeDissect_seg hl
  have := snakeDissect_sin (j - k)
  push_cast at this
  rwa [show (j - k : ℝ) * π / 6 = j * π / 6 - k * π / 6 by ring] at this

/-- The directions `k π / 6` are periodic in `k` with period `12`. -/
theorem snakeDissect_dir_mod (k : ℤ) :
    angleDirection (k * π / 6) = angleDirection ((k % 12 : ℤ) * π / 6) := by
  have h : (k : ℝ) = ((k % 12 : ℤ) : ℝ) + 12 * ((k / 12 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k 12).symm
  rw [h, show (((k % 12 : ℤ) : ℝ) + 12 * ((k / 12 : ℤ) : ℝ)) * π / 6 =
    ((k % 12 : ℤ) : ℝ) * π / 6 + ((k / 12 : ℤ) : ℝ) * (2 * π) by ring]
  simp [angleDirection]

/-- Coordinates of a point on a circle of radius `ρ` relative to a ray. -/
theorem snakeDissect_arc {c : P} {ρ ψ θ : ℝ}
    (h : c + ρ • angleDirection ψ ∈ snakeDissectBad (angleDirection θ)) :
    2.961 < along (angleDirection θ) c + ρ * cos (ψ - θ) ∧
      along (angleDirection θ) c + ρ * cos (ψ - θ) < 3.7315 ∧
      -0.7923 < across (angleDirection θ) c + ρ * sin (ψ - θ) ∧
      across (angleDirection θ) c + ρ * sin (ψ - θ) < 0.7923 := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  simp only [snakeDissect_along_add, snakeDissect_across_add, snakeDissect_along_smul,
    snakeDissect_across_smul, snakeDissect_along_dir, snakeDissect_across_dir] at h1 h2 h4 h5
  exact ⟨h1, h2, h4, h5⟩

/-! ### The twelve directions -/

theorem snakeDissect_dir0 : angleDirection (((0 : ℤ) : ℝ) * π / 6) = pt 1 0 := by
  simpa using angleDirection_zero
theorem snakeDissect_dir1 : angleDirection (((1 : ℤ) : ℝ) * π / 6) = pt (√3 / 2) (1 / 2) := by
  simpa using angleDirection_pi_div_six
theorem snakeDissect_dir2 : angleDirection (((2 : ℤ) : ℝ) * π / 6) = pt (1 / 2) (√3 / 2) := by
  rw [← angleDirection_pi_div_three]; congr 1; push_cast; ring
theorem snakeDissect_dir3 : angleDirection (((3 : ℤ) : ℝ) * π / 6) = pt 0 1 := by
  rw [← angleDirection_pi_div_two]; congr 1; push_cast; ring
theorem snakeDissect_dir4 : angleDirection (((4 : ℤ) : ℝ) * π / 6) = pt (-(1 / 2)) (√3 / 2) := by
  rw [← angleDirection_two_pi_div_three]; congr 1; push_cast; ring
theorem snakeDissect_dir5 : angleDirection (((5 : ℤ) : ℝ) * π / 6) = pt (-(√3 / 2)) (1 / 2) := by
  rw [← angleDirection_five_pi_div_six]; congr 1
theorem snakeDissect_dir6 : angleDirection (((6 : ℤ) : ℝ) * π / 6) = pt (-1) 0 := by
  rw [← angleDirection_pi]; congr 1; push_cast; ring
theorem snakeDissect_dir7 :
    angleDirection (((7 : ℤ) : ℝ) * π / 6) = pt (-(√3 / 2)) (-(1 / 2)) := by
  rw [show ((7 : ℤ) : ℝ) * π / 6 = π / 6 + π by push_cast; ring, angleDirection_add_pi,
    angleDirection_pi_div_six]; snake_coords
theorem snakeDissect_dir8 :
    angleDirection (((8 : ℤ) : ℝ) * π / 6) = pt (-(1 / 2)) (-(√3 / 2)) := by
  rw [← angleDirection_four_pi_div_three]; congr 1; push_cast; ring
theorem snakeDissect_dir9 : angleDirection (((9 : ℤ) : ℝ) * π / 6) = pt 0 (-1) := by
  rw [show ((9 : ℤ) : ℝ) * π / 6 = π / 2 + π by push_cast; ring, angleDirection_add_pi,
    angleDirection_pi_div_two]; snake_coords
theorem snakeDissect_dir10 :
    angleDirection (((10 : ℤ) : ℝ) * π / 6) = pt (1 / 2) (-(√3 / 2)) := by
  rw [show ((10 : ℤ) : ℝ) * π / 6 = 2 * π / 3 + π by push_cast; ring, angleDirection_add_pi,
    angleDirection_two_pi_div_three]; snake_coords
theorem snakeDissect_dir11 :
    angleDirection (((11 : ℤ) : ℝ) * π / 6) = pt (√3 / 2) (-(1 / 2)) := by
  rw [show ((11 : ℤ) : ℝ) * π / 6 = 5 * π / 6 + π by push_cast; ring, angleDirection_add_pi,
    angleDirection_five_pi_div_six]; snake_coords

/-! ### Elementary bounds on the cosine and the sine -/

theorem snakeDissect_cos_or_sin {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π) :
    0 ≤ cos φ ∨ 0 ≤ sin φ := by
  rcases le_total φ (π / 2) with h | h
  · exact Or.inl (cos_nonneg_of_mem_Icc ⟨h1, h⟩)
  · exact Or.inr (sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) h2)

theorem snakeDissect_cos_or_neg_sin {φ : ℝ} (h1 : -π ≤ φ) (h2 : φ ≤ π / 2) :
    0 ≤ cos φ ∨ sin φ ≤ 0 := by
  rcases le_total (-(π / 2)) φ with h | h
  · exact Or.inl (cos_nonneg_of_mem_Icc ⟨h, h2⟩)
  · refine Or.inr ?_
    have := sin_nonneg_of_nonneg_of_le_pi (x := -φ) (by linarith [pi_pos]) (by linarith)
    rw [sin_neg] at this; linarith

theorem snakeDissect_cos_nonpos {φ : ℝ} (h1 : π / 2 ≤ |φ|) (h2 : |φ| ≤ π) : cos φ ≤ 0 := by
  rw [← cos_abs]; exact cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [pi_pos])

theorem snakeDissect_cos_le {φ : ℝ} (h1 : 2 * π / 3 ≤ |φ|) (h2 : |φ| ≤ π) :
    cos φ ≤ -(1 / 2) := by
  rw [← cos_abs]
  have := cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  rwa [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this

theorem snakeDissect_sqrt_three_pow_three : √3 ^ 3 = 3 * √3 := by
  rw [pow_succ, sq_sqrt_three]

/-- Expresses the coordinates of the centers of the arcs relative to the twelve rays as linear
expressions in `√2`, `√3`, `√2 * √3`. -/
macro "snake_dissect_simp" : tactic =>
  `(tactic| (
    simp only [snakeDissect_dir0, snakeDissect_dir1, snakeDissect_dir2,
      snakeDissect_dir3, snakeDissect_dir4, snakeDissect_dir5, snakeDissect_dir6,
      snakeDissect_dir7, snakeDissect_dir8, snakeDissect_dir9, snakeDissect_dir10,
      snakeDissect_dir11, along, across, pt_zero, pt_one, snakeK, snakeE] at *
    ring_nf at *
    try simp only [sq_sqrt_two, sq_sqrt_three, snakeDissect_sqrt_three_pow_three] at *
    try ring_nf at *))

/-- Coordinates of a point on a circle of radius `1` relative to a ray. -/
theorem snakeDissect_arc1 {c : P} {ψ θ : ℝ}
    (h : c + angleDirection ψ ∈ snakeDissectBad (angleDirection θ)) :
    2.961 < along (angleDirection θ) c + cos (ψ - θ) ∧
      along (angleDirection θ) c + cos (ψ - θ) < 3.7315 ∧
      -0.7923 < across (angleDirection θ) c + sin (ψ - θ) ∧
      across (angleDirection θ) c + sin (ψ - θ) < 0.7923 := by
  rw [← one_smul ℝ (angleDirection ψ)] at h
  simpa using snakeDissect_arc h

/-! ### The arcs avoid the regions near the rays -/

/-- The arc `a₅` stays away from the rays. -/
theorem snakeDissect_on1 {t : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 2 = snakeT 1 + π / 6 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on1 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (-(π / 2) + (t - snakeT 1) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (-(π / 2) + (t - snakeT 1) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (-(π / 2) + (t - snakeT 1) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (-(π / 2) + (t - snakeT 1) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₇` turns from `ℓ₄` to `ℓ₃` beyond the rectangles. -/
theorem snakeDissect_on3 {t : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 4 = snakeT 3 + 7 * π / 6 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on3 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (-(π / 3) + (t - snakeT 3) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (-(π / 3) + (t - snakeT 3) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (-(π / 3) + (t - snakeT 3) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (-(π / 3) + (t - snakeT 3) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_or_sin (φ := -(π / 3) + (t - snakeT 3) - ((1 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    snake_dissect_simp
    rcases h with h | h <;> linarith [sqrt_three_gt, sqrt_three_lt]
  · have h := snakeDissect_cos_or_neg_sin (φ := -(π / 3) + (t - snakeT 3) - ((2 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    snake_dissect_simp
    rcases h with h | h <;> linarith [sqrt_three_gt, sqrt_three_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₄` stays away from the rays. -/
theorem snakeDissect_on5 {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 6 = snakeT 5 + π / 2 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on5 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (11 * π / 6 - (t - snakeT 5) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (11 * π / 6 - (t - snakeT 5) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (11 * π / 6 - (t - snakeT 5) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (11 * π / 6 - (t - snakeT 5) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₆` turns from `ℓ₁₂` to `ℓ₁` beyond the rectangles. -/
theorem snakeDissect_on7 {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 8 = snakeT 7 + 7 * π / 6 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on7 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (4 * π / 3 - (t - snakeT 7) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (4 * π / 3 - (t - snakeT 7) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (4 * π / 3 - (t - snakeT 7) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (4 * π / 3 - (t - snakeT 7) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_or_sin (φ := 4 * π / 3 - (t - snakeT 7) - ((4 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    snake_dissect_simp
    rcases h with h | h <;> linarith [sqrt_three_gt, sqrt_three_lt]
  · have h := snakeDissect_cos_or_neg_sin (φ := 4 * π / 3 - (t - snakeT 7) - ((5 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    snake_dissect_simp
    rcases h with h | h <;> linarith [sqrt_three_gt, sqrt_three_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₁` runs from `E` closer to `O` than the rectangles. -/
theorem snakeDissect_on9 {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 10 = snakeT 9 + π / 4 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on9 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (π / 6 - (t - snakeT 9) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (π / 6 - (t - snakeT 9) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (π / 6 - (t - snakeT 9) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (π / 6 - (t - snakeT 9) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_nonpos (φ := π / 6 - (t - snakeT 9) - ((4 : ℤ) : ℝ) * π / 6)
      (by push_cast; rw [abs_of_nonpos (by linarith [pi_pos])]; linarith)
      (by push_cast; rw [abs_of_nonpos (by linarith [pi_pos])]; linarith [pi_pos])
    snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_le (φ := π / 6 - (t - snakeT 9) - ((5 : ℤ) : ℝ) * π / 6)
      (by push_cast; rw [abs_of_nonpos (by linarith [pi_pos])]; linarith)
      (by push_cast; rw [abs_of_nonpos (by linarith [pi_pos])]; linarith [pi_pos])
    snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₂` stays away from the rays. -/
theorem snakeDissect_on10 {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 11 = snakeT 10 + 4 * π / 3 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on10 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (-(13 * π / 12) + (t - snakeT 10) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (-(13 * π / 12) + (t - snakeT 10) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (-(13 * π / 12) + (t - snakeT 10) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (-(13 * π / 12) + (t - snakeT 10) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₃` reaches `F` closer to `O` than the rectangles. -/
theorem snakeDissect_on11 {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 12 = snakeT 11 + π / 4 := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeDissect_dir_mod, snakeUnit_on11 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc1 h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  have hc := cos_le_one (5 * π / 4 - (t - snakeT 11) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hc' := neg_one_le_cos (5 * π / 4 - (t - snakeT 11) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs := sin_le_one (5 * π / 4 - (t - snakeT 11) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have hs' := neg_one_le_sin (5 * π / 4 - (t - snakeT 11) - ((k % 12 : ℤ) : ℝ) * π / 6)
  have ht1 := ht.1
  have ht2 := ht.2
  generalize k % 12 = j at *
  interval_cases j
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_le (φ := 5 * π / 4 - (t - snakeT 11) - ((2 : ℤ) : ℝ) * π / 6)
      (by push_cast; rw [abs_of_nonneg (by linarith [pi_pos])]; linarith)
      (by push_cast; rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos])
    snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · have h := snakeDissect_cos_nonpos (φ := 5 * π / 4 - (t - snakeT 11) - ((3 : ℤ) : ℝ) * π / 6)
      (by push_cast; rw [abs_of_nonneg (by linarith [pi_pos])]; linarith)
      (by push_cast; rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos])
    snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]
  · snake_dissect_simp
    linarith [sqrt_two_gt, sqrt_two_lt, sqrt_three_gt, sqrt_three_lt, sqrt_six_gt, sqrt_six_lt]

/-- The arc `a₈` of radius `K` turns from `ℓ₂` to `ℓ₅` beyond the rectangles. -/
theorem snakeDissect_on13 {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hK := snakeK_pos
  have hT : snakeT 14 = snakeT 13 + 3 * π * snakeK / 2 := by rw [snakeT_succ]; simp [snakeLen]
  have hσ0 : 0 ≤ (t - snakeT 13) / snakeK := div_nonneg (by linarith [ht.1]) hK.le
  have hσ1 : (t - snakeT 13) / snakeK ≤ 3 * π / 2 := by
    rw [div_le_iff₀ hK]; linarith [ht.2]
  rw [snakeDissect_dir_mod, snakeUnit_on13 ht]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := snakeDissect_arc h
  have hk0 : 0 ≤ k % 12 := Int.emod_nonneg k (by norm_num)
  have hk1 : k % 12 < 12 := Int.emod_lt_of_pos k (by norm_num)
  generalize (t - snakeT 13) / snakeK = σ at *
  have hKK : snakeK ^ 2 = 7 + 4 * √3 := by unfold snakeK; ring_nf; simp; ring
  generalize k % 12 = j at *
  have key : ∀ φ : ℝ, (snakeK * cos φ) ^ 2 + (snakeK * sin φ) ^ 2 = 7 + 4 * √3 ∧
      -snakeK ≤ snakeK * cos φ ∧ snakeK * cos φ ≤ snakeK ∧
      -snakeK ≤ snakeK * sin φ ∧ snakeK * sin φ ≤ snakeK := by
    intro φ
    refine ⟨by rw [← hKK]; linear_combination snakeK ^ 2 * sin_sq_add_cos_sq φ, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [neg_one_le_cos φ, cos_le_one φ, neg_one_le_sin φ, sin_le_one φ]
  have hs3 := sqrt_three_gt
  have hs3' := sqrt_three_lt
  interval_cases j
  · have h := snakeDissect_cos_or_sin (φ := π - σ - ((0 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    have h' : 0 ≤ snakeK * cos (π - σ - ((0 : ℤ) : ℝ) * π / 6) ∨
        0 ≤ snakeK * sin (π - σ - ((0 : ℤ) : ℝ) * π / 6) := by
      rcases h with h | h
      · exact Or.inl (mul_nonneg hK.le h)
      · exact Or.inr (mul_nonneg hK.le h)
    generalize snakeK * cos (π - σ - ((0 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((0 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    rcases h' with h' | h' <;> linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((1 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((1 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((1 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    have hX1 : -2.2 < X := by linarith
    have hX2 : X < -1.3 := by linarith
    have hY1 : -2.2 < Y := by linarith
    have hY2 : Y < -0.5 := by linarith
    nlinarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((2 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((2 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((2 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    have hX1 : -2.2 < X := by linarith
    have hX2 : X < -1.3 := by linarith
    have hY1 : 0.5 < Y := by linarith
    have hY2 : Y < 2.2 := by linarith
    nlinarith
  · have h := snakeDissect_cos_or_neg_sin (φ := π - σ - ((3 : ℤ) : ℝ) * π / 6)
      (by push_cast; linarith [pi_pos]) (by push_cast; linarith [pi_pos])
    have h' : 0 ≤ snakeK * cos (π - σ - ((3 : ℤ) : ℝ) * π / 6) ∨
        snakeK * sin (π - σ - ((3 : ℤ) : ℝ) * π / 6) ≤ 0 := by
      rcases h with h | h
      · exact Or.inl (mul_nonneg hK.le h)
      · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hK.le h)
    generalize snakeK * cos (π - σ - ((3 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((3 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    rcases h' with h' | h' <;> linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((4 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((4 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((4 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((5 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((5 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((5 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((6 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((6 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((6 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((7 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((7 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((7 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((8 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((8 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((8 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((9 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((9 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((9 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((10 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((10 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((10 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith
  · obtain ⟨hsq, hx1, hx2, hy1, hy2⟩ := key (π - σ - ((11 : ℤ) : ℝ) * π / 6)
    generalize snakeK * cos (π - σ - ((11 : ℤ) : ℝ) * π / 6) = X at *
    generalize snakeK * sin (π - σ - ((11 : ℤ) : ℝ) * π / 6) = Y at *
    snake_dissect_simp
    linarith

/-! ### The segments lie on the rays -/

/-- A segment piece along the ray in direction `j π / 6`. -/
theorem snakeDissect_seg_piece {l ψ : ℝ} (j : ℤ) (hψ : ψ = j * π / 6) (hl : 0 ≤ l) (k : ℤ) :
    l • angleDirection ψ ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  rw [hψ]; exact snakeDissect_seg_int hl j k

theorem snakeDissect_snakeE_pos : 0 < snakeE := by
  unfold snakeE; linarith [sqrt_two_gt, sqrt_six_gt, sqrt_three_lt]

/-- The segment from `S` along `ℓ₁₁`. -/
theorem snakeDissect_on0 {t : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  rw [snakeUnit_on0 ht]
  refine snakeDissect_seg_piece 6 (by push_cast; ring) ?_ k
  have := ht.2
  rw [snakeT_1] at this
  unfold snakeK; linarith [sqrt_three_lt]

/-- The segment along `ℓ₄`. -/
theorem snakeDissect_on2 {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  rw [snakeUnit_on2 ht]
  refine snakeDissect_seg_piece 1 (by push_cast; ring) ?_ k
  linarith [ht.1, sqrt_three_lt]

/-- The segment along `ℓ₃`. -/
theorem snakeDissect_on4 {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 5 = snakeT 4 + (1 + √3) := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeUnit_on4 ht]
  refine snakeDissect_seg_piece 2 (by push_cast; ring) ?_ k
  unfold snakeK; linarith [ht.2]

/-- The segment along `ℓ₁₂`. -/
theorem snakeDissect_on6 {t : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  rw [snakeUnit_on6 ht]
  refine snakeDissect_seg_piece 5 (by push_cast; ring) ?_ k
  linarith [ht.1]

/-- The segment `E'E` along `ℓ₁`. -/
theorem snakeDissect_on8 {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hT : snakeT 9 = snakeT 8 + (snakeK - snakeE) := by rw [snakeT_succ]; simp [snakeLen]
  rw [snakeUnit_on8 ht]
  refine snakeDissect_seg_piece 4 (by push_cast; ring) ?_ k
  linarith [ht.2, snakeDissect_snakeE_pos]

/-- The segment `FF'` along `ℓ₂`. -/
theorem snakeDissect_on12 {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) (k : ℤ) :
    snakeUnit t ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  rw [snakeUnit_on12 ht]
  refine snakeDissect_seg_piece 3 (by push_cast; ring) ?_ k
  linarith [ht.1, snakeDissect_snakeE_pos]

/-! ### The whole snake -/

/-- Every parameter of the first half lies on one of the fourteen pieces. -/
theorem snakeDissect_exists_piece {s : ℝ} (hs : s ∈ Icc 0 snakeHalf) :
    ∃ n < 14, s ∈ Icc (snakeT n) (snakeT (n + 1)) := by
  classical
  have hex : ∃ n, s ≤ snakeT (n + 1) := ⟨13, hs.2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    exact Nat.find_min hex (show 13 < Nat.find hex by omega) hs.2
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, snakeT_zero]; exact hs.1
    · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      have := Nat.find_min hex (show m < Nat.find hex by omega)
      rw [hm]; exact (not_le.1 this).le

/-- The first half of the unit snake stays away from the twelve rays. -/
theorem snakeDissect_half {s : ℝ} (hs : s ∈ Icc 0 snakeHalf) (k : ℤ) :
    snakeUnit s ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  obtain ⟨n, hn, hsn⟩ := snakeDissect_exists_piece hs
  interval_cases n
  · exact snakeDissect_on0 hsn k
  · exact snakeDissect_on1 hsn k
  · exact snakeDissect_on2 hsn k
  · exact snakeDissect_on3 hsn k
  · exact snakeDissect_on4 hsn k
  · exact snakeDissect_on5 hsn k
  · exact snakeDissect_on6 hsn k
  · exact snakeDissect_on7 hsn k
  · exact snakeDissect_on8 hsn k
  · exact snakeDissect_on9 hsn k
  · exact snakeDissect_on10 hsn k
  · exact snakeDissect_on11 hsn k
  · exact snakeDissect_on12 hsn k
  · exact snakeDissect_on13 hsn k

/-- The unit snake stays away from the twelve families of rectangles. -/
theorem snakeDissect_unit (s : ℝ) (k : ℤ) :
    snakeUnit s ∉ snakeDissectBad (angleDirection (k * π / 6)) := by
  have hH := snakeHalf_pos
  obtain ⟨y, hy, hsy⟩ := snakeUnit_periodic.exists_mem_Ico₀ (by positivity) s
  rw [hsy]
  rcases le_or_gt y snakeHalf with h | h
  · exact snakeDissect_half ⟨hy.1, h⟩ k
  · have hneg := snakeUnit_antiperiodic (y - snakeHalf)
    rw [sub_add_cancel] at hneg
    rw [hneg, snakeDissect_bad_neg, ← angleDirection_add_pi,
      show (k : ℝ) * π / 6 + π = ((k + 6 : ℤ) : ℝ) * π / 6 by push_cast; ring]
    exact snakeDissect_half ⟨by linarith, by linarith [hy.2]⟩ (k + 6)

/-! ### The rectangles -/

theorem snakeDissect_along_frame (θ u v : ℝ) :
    along (angleDirection θ) (frame 0 (angleDirection θ) u v) = u := by
  simp only [along, frame_apply_zero, frame_apply_one, angleDirection, pt_zero, pt_one,
    PiLp.zero_apply]
  linear_combination u * sin_sq_add_cos_sq θ

theorem snakeDissect_across_frame (θ u v : ℝ) :
    across (angleDirection θ) (frame 0 (angleDirection θ) u v) = v := by
  simp only [across, frame_apply_zero, frame_apply_one, angleDirection, pt_zero, pt_one,
    PiLp.zero_apply]
  linear_combination v * sin_sq_add_cos_sq θ

/-- A point of a rectangle of the dissection, scaled down by `r`, lies near the ray. -/
theorem snakeDissect_of_frame {y : P} {θ u v : ℝ} (hu : u ∈ Ioo 2.964 3.735)
    (hv : v ≠ 0) (hv' : v ∈ Ioo (-0.793) 0.793)
    (h : snakeRadius • y = frame 0 (angleDirection θ) u v) :
    y ∈ snakeDissectBad (angleDirection θ) := by
  have hr : snakeRadius = 1.001 := by norm_num [snakeRadius]
  have h1 := congrArg (along (angleDirection θ)) h
  have h2 := congrArg (across (angleDirection θ)) h
  rw [snakeDissect_along_smul, snakeDissect_along_frame, hr] at h1
  rw [snakeDissect_across_smul, snakeDissect_across_frame, hr] at h2
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv'
  refine ⟨by linarith, by linarith, fun h0 => hv ?_, by linarith, by linarith⟩
  rw [← h2, h0, mul_zero]

/-- The snake misses the rectangles of the total dissection. -/
theorem snakeDissect_not_mem_rectangle (t : ℝ) (k : ℤ) :
    snake t ∉ positiveRectangle 0 (angleDirection (k * π / 6)) 2.964 3.735 0.793 ∧
      snake t ∉ negativeRectangle 0 (angleDirection (k * π / 6)) 2.964 3.735 0.793 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, h⟩
    exact snakeDissect_unit (t / snakeRadius) k
      (snakeDissect_of_frame hu hv.1.ne' ⟨by linarith [hv.1], hv.2⟩ h)
  · rintro ⟨u, hu, v, hv, h⟩
    exact snakeDissect_unit (t / snakeRadius) k
      (snakeDissect_of_frame hu (neg_ne_zero.2 hv.1.ne') ⟨by linarith [hv.2], by linarith [hv.1]⟩ h)

/-! ### The colors of the rectangles -/

theorem snakeDissect_isPreconnected_positiveRectangle (e : P) (a b d : ℝ) :
    IsPreconnected (positiveRectangle 0 e a b d) := by
  have : positiveRectangle 0 e a b d =
      (fun p : ℝ × ℝ => frame 0 e p.1 p.2) '' (Ioo a b ×ˢ Ioo 0 d) := by
    ext x
    simp only [positiveRectangle, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (Continuous.continuousOn (by unfold frame; fun_prop))

theorem snakeDissect_isPreconnected_negativeRectangle (e : P) (a b d : ℝ) :
    IsPreconnected (negativeRectangle 0 e a b d) := by
  have : negativeRectangle 0 e a b d =
      (fun p : ℝ × ℝ => frame 0 e p.1 (-p.2)) '' (Ioo a b ×ˢ Ioo 0 d) := by
    ext x
    simp only [negativeRectangle, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (Continuous.continuousOn (by unfold frame; fun_prop))

/-- The side test: a preconnected set `R` off the trace that contains a point of the interior
region lies in it, and a preconnected set `R'` off the trace that contains a point outside the
closure of the interior region misses that closure. -/
theorem snakeDissect_sides {γ : ℝ → P} (hF : IsClosed (range γ)) {R R' : Set P}
    (hR : IsPreconnected R) (hR' : IsPreconnected R') (hRF : R ⊆ (range γ)ᶜ)
    (hRF' : R' ⊆ (range γ)ᶜ) {p q : P} (hp : p ∈ R) (hpI : p ∈ interiorRegion γ) (hq : q ∈ R')
    (hqI : q ∉ closure (interiorRegion γ)) :
    R ⊆ interiorRegion γ ∧ R ⊆ closure (interiorRegion γ) ∧
      (∀ x ∈ R', x ∉ interiorRegion γ) ∧ ∀ x ∈ R', x ∉ closure (interiorRegion γ) := by
  have h1 := subset_interiorRegion_of_isPreconnected hR hRF ⟨p, hp, hpI⟩
  have h2 := disjoint_interiorRegion_of_isPreconnected hR' hRF' hq
    (fun h => hqI (subset_closure h))
  refine ⟨h1, h1.trans subset_closure, fun x hx hxI => disjoint_left.1 h2 hx hxI,
    fun x hx hxc => ?_⟩
  rcases closure_interiorRegion_subset hF hxc with h | h
  · exact disjoint_left.1 h2 hx h
  · exact hRF' hx h

theorem snakeDissect_perp_smul (c : ℝ) (e : P) : perp (c • e) = c • perp e := by
  ext i
  fin_cases i <;> simp [perp, pt]

/-- One ray of the dissection: the snake runs along the ray through `μ e` with unit tangent
`ε e`, and misses both rectangles. -/
theorem snakeDissect_dissected {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ s, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      snake s + (σ * l) • nrm snake s ∈ interiorRegion snake ∧
        snake s - (σ * l) • nrm snake s ∉ closure (interiorRegion snake))
    (hclosed : IsClosed (range snake)) {θ s μ ε : ℝ} (hμ : μ ∈ Ioo 2.964 3.735)
    (hε : ε = 1 ∨ ε = -1) (hs : snake s = μ • angleDirection θ)
    (hd : deriv snake s = ε • angleDirection θ)
    (hpos : ∀ t, snake t ∉ positiveRectangle 0 (angleDirection θ) 2.964 3.735 0.793)
    (hneg : ∀ t, snake t ∉ negativeRectangle 0 (angleDirection θ) 2.964 3.735 0.793) :
    Dissected (interiorRegion snake) 0 (angleDirection θ) 2.964 3.735 0.793
        (decide (σ * ε = 1)) ∧
      Dissected (closure (interiorRegion snake)) 0 (angleDirection θ) 2.964 3.735 0.793
        (decide (σ * ε = 1)) := by
  set e := angleDirection θ with he_def
  have he : ‖e‖ = 1 := norm_angleDirection θ
  have hPF : positiveRectangle 0 e 2.964 3.735 0.793 ⊆ (range snake)ᶜ := by
    rintro x hx ⟨t, rfl⟩; exact hpos t hx
  have hNF : negativeRectangle 0 e 2.964 3.735 0.793 ⊆ (range snake)ᶜ := by
    rintro x hx ⟨t, rfl⟩; exact hneg t hx
  have hP := snakeDissect_isPreconnected_positiveRectangle e 2.964 3.735 0.793
  have hN := snakeDissect_isPreconnected_negativeRectangle e 2.964 3.735 0.793
  obtain ⟨l, ⟨hp, hq⟩, hl0, hld⟩ :=
    ((hside s).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 0.793 by norm_num))).exists
  have hn : nrm snake s = ε • perp e := by rw [nrm, hd, snakeDissect_perp_smul]
  have hframe : ∀ w : ℝ, snake s + (w * l) • nrm snake s = frame 0 e μ (w * ε * l) := by
    intro w
    rw [hs, hn, frame, smul_smul, zero_add]
    congr 2
    ring
  have hframe' : snake s - (σ * l) • nrm snake s = frame 0 e μ (-σ * ε * l) := by
    rw [sub_eq_add_neg, ← neg_smul, ← neg_mul, hframe]
  rw [hframe] at hp
  rw [hframe'] at hq
  have hσε : σ * ε = 1 ∨ σ * ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  rcases hσε with h1 | h1
  · have hpR : frame 0 e μ (σ * ε * l) ∈ positiveRectangle 0 e 2.964 3.735 0.793 :=
      ⟨μ, hμ, l, ⟨hl0, hld⟩, by rw [h1, one_mul]⟩
    have hqR : frame 0 e μ (-σ * ε * l) ∈ negativeRectangle 0 e 2.964 3.735 0.793 :=
      ⟨μ, hμ, l, ⟨hl0, hld⟩, by rw [neg_mul, neg_mul, h1, one_mul]⟩
    obtain ⟨hA, hB, hC, hD⟩ := snakeDissect_sides hclosed hP hN hPF hNF hpR hp hqR hq
    simp only [h1, decide_true]
    exact ⟨⟨he, fun x hx => iff_of_true (hA hx) rfl, fun x hx => iff_of_false (hC x hx)
        (by decide)⟩,
      ⟨he, fun x hx => iff_of_true (hB hx) rfl, fun x hx => iff_of_false (hD x hx)
        (by decide)⟩⟩
  · have hpR : frame 0 e μ (σ * ε * l) ∈ negativeRectangle 0 e 2.964 3.735 0.793 :=
      ⟨μ, hμ, l, ⟨hl0, hld⟩, by rw [h1]; ring_nf⟩
    have hqR : frame 0 e μ (-σ * ε * l) ∈ positiveRectangle 0 e 2.964 3.735 0.793 :=
      ⟨μ, hμ, l, ⟨hl0, hld⟩, by rw [neg_mul, neg_mul, h1]; ring_nf⟩
    obtain ⟨hA, hB, hC, hD⟩ := snakeDissect_sides hclosed hN hP hNF hPF hpR hp hqR hq
    have h2 : ¬ σ * ε = 1 := by rw [h1]; norm_num
    simp only [h2, decide_false]
    exact ⟨⟨he, fun x hx => iff_of_false (hC x hx) (by decide), fun x hx => iff_of_true (hA hx)
        rfl⟩,
      ⟨he, fun x hx => iff_of_false (hD x hx) (by decide), fun x hx => iff_of_true (hB hx)
        rfl⟩⟩

/-- The direction of the tangent of the snake along the ray in direction `n π / 6`: outward for
odd `n`, inward for even `n`. -/
def snakeDissectSign (n : ℕ) : ℝ := if n % 2 = 1 then 1 else -1

theorem snakeDissectSign_of_odd {n : ℕ} (h : n % 2 = 1) : snakeDissectSign n = 1 := by
  simp [snakeDissectSign, h]

theorem snakeDissectSign_of_even {n : ℕ} (h : n % 2 = 0) : snakeDissectSign n = -1 := by
  simp [snakeDissectSign, h]

theorem snakeDissectSign_eq (n : ℕ) : snakeDissectSign n = 1 ∨ snakeDissectSign n = -1 := by
  unfold snakeDissectSign; split_ifs <;> simp

/-- Parameters of the snake on a piece. -/
theorem snakeDissect_param {n : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : snakeT n + τ ≤ snakeT (n + 1)) :
    snakeRadius * (snakeT n + τ) ∈ Icc (snakeRadius * snakeT n) (snakeRadius * snakeT (n + 1)) ∧
      snakeRadius * (snakeT n + τ) / snakeRadius = snakeT n + τ := by
  have hr := snakeRadius_pos
  refine ⟨⟨by nlinarith, by nlinarith⟩, by field_simp⟩

/-- On the first half, the snake runs along the rays in the directions `j π / 6`, `1 ≤ j ≤ 6`,
through the point at distance `3.3 r`. -/
theorem snakeDissect_ray_first {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    ∃ s, snake s = (3.3 * snakeRadius) • angleDirection (j * π / 6) ∧
      deriv snake s = snakeDissectSign j • angleDirection (j * π / 6) := by
  have h3 := sqrt_three_gt
  have h3' := sqrt_three_lt
  have hE := snakeDissect_snakeE_pos
  have hE' : snakeE < 3 := by unfold snakeE; linarith [sqrt_two_lt, sqrt_six_lt]
  interval_cases j
  · have hT : snakeT 3 = snakeT 2 + 2 * √3 := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 2) (τ := 1.3 + √3) (by linarith) (by linarith)
    refine ⟨snakeRadius * (snakeT 2 + (1.3 + √3)), ?_, ?_⟩
    · rw [snake_on2 hm, hd, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · ring
      · push_cast; ring_nf
    · rw [deriv_snake_on2 hm, snakeDissectSign_of_odd (by norm_num), one_smul]
      push_cast; ring_nf
  · have hT : snakeT 5 = snakeT 4 + (1 + √3) := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 4) (τ := √3 - 1.3) (by linarith) (by linarith)
    refine ⟨snakeRadius * (snakeT 4 + (√3 - 1.3)), ?_, ?_⟩
    · rw [snake_on4 hm, hd, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · unfold snakeK; ring
      · push_cast; ring_nf
    · rw [deriv_snake_on4 hm, snakeDissectSign_of_even (by norm_num), neg_one_smul,
        show 4 * π / 3 = ((2 : ℕ) : ℝ) * π / 6 + π by push_cast; ring, angleDirection_add_pi]
  · have hT : snakeT 13 = snakeT 12 + (snakeK - snakeE) := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 12) (τ := 3.3 - snakeE) (by linarith)
      (by unfold snakeK at hT; linarith)
    refine ⟨snakeRadius * (snakeT 12 + (3.3 - snakeE)), ?_, ?_⟩
    · rw [snake_on12 hm, hd, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · ring
      · push_cast; ring_nf
    · rw [deriv_snake_on12 hm, snakeDissectSign_of_odd (by norm_num), one_smul]
      push_cast; ring_nf
  · have hT : snakeT 9 = snakeT 8 + (snakeK - snakeE) := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 8) (τ := snakeK - 3.3)
      (by unfold snakeK; linarith) (by linarith)
    refine ⟨snakeRadius * (snakeT 8 + (snakeK - 3.3)), ?_, ?_⟩
    · rw [snake_on8 hm, hd, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · ring
      · push_cast; ring_nf
    · rw [deriv_snake_on8 hm, snakeDissectSign_of_even (by norm_num), neg_one_smul,
        ← angleDirection_sub_pi]
      congr 1
      push_cast; ring
  · have hT : snakeT 7 = snakeT 6 + (1 + √3) := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 6) (τ := 2.3) (by norm_num) (by linarith)
    refine ⟨snakeRadius * (snakeT 6 + (2.3)), ?_, ?_⟩
    · rw [snake_on6 hm, hd, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · ring
      · push_cast; ring_nf
    · rw [deriv_snake_on6 hm, snakeDissectSign_of_odd (by norm_num), one_smul]
      push_cast; ring_nf
  · have hT : snakeT 1 = snakeT 0 + 2 * √3 := by rw [snakeT_succ]; simp [snakeLen]
    obtain ⟨hm, hd⟩ := snakeDissect_param (n := 0) (τ := snakeK - 3.3)
      (by unfold snakeK; linarith) (by unfold snakeK; linarith)
    refine ⟨snakeRadius * (snakeT 0 + (snakeK - 3.3)), ?_, ?_⟩
    · rw [snake_on0 hm, hd, smul_smul, snakeT_zero]
      refine congrArg₂ (· • ·) ?_ ?_
      · ring
      · push_cast; ring_nf
    · rw [deriv_snake_on0 hm, snakeDissectSign_of_even (by norm_num), neg_one_smul,
        ← angleDirection_sub_pi]
      congr 1
      push_cast; ring

/-- The half-turn symmetry reverses the tangent. -/
theorem snakeDissect_deriv_add_half (s : ℝ) :
    deriv snake (s + snakePeriod / 2) = -deriv snake s := by
  have hr := snakeRadius_pos.ne'
  rw [deriv_snake, deriv_snake, show (s + snakePeriod / 2) / snakeRadius =
    s / snakeRadius + snakeHalf by rw [snakePeriod]; field_simp, snakeHeading_add_half,
    angleDirection_sub_pi]

/-- The snake runs along each of the twelve rays in the directions `i π / 6` through the point
at distance `3.3 r`, outward for odd `i` and inward for even `i`. -/
theorem snakeDissect_ray {i : ℕ} (hi : i < 12) :
    ∃ s, snake s = (3.3 * snakeRadius) • angleDirection (i * π / 6) ∧
      deriv snake s = snakeDissectSign i • angleDirection (i * π / 6) := by
  have second : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ∃ s, snake s =
      (3.3 * snakeRadius) • angleDirection ((j + 6 : ℕ) * π / 6) ∧
      deriv snake s = snakeDissectSign (j + 6) • angleDirection ((j + 6 : ℕ) * π / 6) := by
    intro j hj1 hj6
    obtain ⟨s, hs, hd⟩ := snakeDissect_ray_first hj1 hj6
    have hsign : snakeDissectSign (j + 6) = snakeDissectSign j := by
      unfold snakeDissectSign
      rw [show (j + 6) % 2 = j % 2 by omega]
    have hdir : angleDirection ((j + 6 : ℕ) * π / 6) = -angleDirection (j * π / 6) := by
      rw [← angleDirection_add_pi]; congr 1; push_cast; ring
    refine ⟨s + snakePeriod / 2, ?_, ?_⟩
    · rw [snake_add_half_period, hs, hdir, smul_neg]
    · rw [snakeDissect_deriv_add_half, hd, hsign, hdir, smul_neg]
  rcases Nat.lt_or_ge i 7 with h | h
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      obtain ⟨s, hs, hd⟩ := second 6 (by norm_num) le_rfl
      have hdir : angleDirection (((6 + 6 : ℕ) : ℝ) * π / 6) =
          angleDirection (((0 : ℕ) : ℝ) * π / 6) := by
        rw [show ((6 + 6 : ℕ) : ℝ) * π / 6 = ((0 : ℕ) : ℝ) * π / 6 + 2 * π by push_cast; ring,
          angleDirection_add_two_pi]
      refine ⟨s, by rw [hs, hdir], by rw [hd, hdir]; rfl⟩
    · exact snakeDissect_ray_first h0 (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 6 := ⟨i - 6, by omega⟩
    exact second j (by omega) (by omega)

/-- The snake is totally dissected with twelve rays at the center `O`, both as the interior
region and as its closure, provided the interior region lies on a fixed side `σ n` of the snake
and the trace is closed. -/
theorem snake_totallyDissected {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ s, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      snake s + (σ * l) • nrm snake s ∈ interiorRegion snake ∧
        snake s - (σ * l) • nrm snake s ∉ closure (interiorRegion snake))
    (hclosed : IsClosed (range snake)) :
    TotallyDissected (interiorRegion snake) 12 2.964 3.735 0.793 ∧
      TotallyDissected (closure (interiorRegion snake)) 12 2.964 3.735 0.793 := by
  let color : Fin 12 → Bool := fun i => decide (σ * snakeDissectSign i.val = 1)
  have key : ∀ i : Fin 12,
      Dissected (interiorRegion snake) 0
        (angleDirection (0 + (2 * π / (12 : ℕ)) * i.val)) 2.964 3.735 0.793 (color i) ∧
      Dissected (closure (interiorRegion snake)) 0
        (angleDirection (0 + (2 * π / (12 : ℕ)) * i.val)) 2.964 3.735 0.793 (color i) := by
    intro i
    obtain ⟨s, hs, hd⟩ := snakeDissect_ray i.isLt
    have hθ : (0 : ℝ) + (2 * π / (12 : ℕ)) * i.val = ((i.val : ℤ) : ℝ) * π / 6 := by
      push_cast; ring
    have hθ' : (i.val : ℝ) * π / 6 = ((i.val : ℤ) : ℝ) * π / 6 := by push_cast; ring
    rw [hθ', ← hθ] at hs hd
    have hR := fun t => snakeDissect_not_mem_rectangle t (i.val : ℤ)
    rw [← hθ] at hR
    exact snakeDissect_dissected hσ hside hclosed
      (by norm_num [snakeRadius]) (snakeDissectSign_eq _) hs hd (fun t => (hR t).1)
      (fun t => (hR t).2)
  have hrot : ∀ i : Fin 12,
      snakeDissectSign (finRotate 12 i).val = -snakeDissectSign i.val := by
    intro i
    rw [coe_finRotate (n := 11)]
    split_ifs with h
    · subst h; simp [snakeDissectSign]
    · rcases Nat.mod_two_eq_zero_or_one i.val with h2 | h2
      · rw [snakeDissectSign_of_odd (by omega), snakeDissectSign_of_even h2, neg_neg]
      · rw [snakeDissectSign_of_even (by omega), snakeDissectSign_of_odd h2]
  have hcolor : ∀ i, color (finRotate 12 i) = !(color i) := by
    intro i
    simp only [color, hrot]
    rcases hσ with rfl | rfl <;> rcases snakeDissectSign_eq i.val with h | h <;> rw [h] <;>
      norm_num
  exact ⟨totallyDissected_of_angles (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0 0 color hcolor fun i => (key i).1,
    totallyDissected_of_angles (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 0 0 color hcolor fun i => (key i).2⟩

end Drawable
