module

public import Drawable.Curve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Floor

/-! # The snake

The boundary curve of the snake of Section 4 of arXiv:2004.01049, with `r = 1.001`.

The center `O` of the construction is the origin, and the rays `ℓ₁, …, ℓ₁₂` point in the
directions `120° - 30° (k - 1)`. Write `K = 2 + √3 = cot 15°` and `e = 3√2 + √6 - 2 - √3`, so that
`|OE'| = K r` and `|OE| = e r`. The curve `snakeUnit` is the snake for `r = 1`, parametrized by
arc length and running clockwise. Its first half starts at `S = (-K, 0)` with heading `0` and
consists of fourteen pieces:

* the segment from `S` along `ℓ₁₁`, the arc `a₅`, the segment along `ℓ₄`, the arc `a₇`,
* the segment along `ℓ₃`, the arc `a₄`, the segment along `ℓ₁₂`, the arc `a₆`,
* the segment `E'E` along `ℓ₁`, the arcs `a₁`, `a₂`, `a₃` with centers `B`, `D`, `C`,
* the segment `FF'` along `ℓ₂`, and the arc `a₈` of radius `K` ending at `T = (K, 0)`.

The second half is the rotation of the first half by `180°` about `O`.

The heading is a continuous piecewise linear function `snakeHeading` (its slope is the signed
curvature: `0` on segments, `±1` on arcs of radius `1`, `-1 / K` on `a₈`), and the curve is
`S + ∫₀ᵗ (cos θ(u), sin θ(u)) du`. The snake is `snake t = r • snakeUnit (t / r)`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory

namespace Drawable

/-! ### Constants -/

/-- The radius `r = 1.001` of the arcs of the snake. -/
def snakeRadius : ℝ := 1001 / 1000

/-- `K = 2 + √3 = cot 15°`, the distance `|OE'| / r`. -/
def snakeK : ℝ := 2 + √3

/-- `e = 3√2 + √6 - 2 - √3 = (4√3 - √6 - √2) / (√6 - √2)`, the distance `|OE| / r`. -/
def snakeE : ℝ := 3 * √2 + √2 * √3 - 2 - √3

theorem snakeRadius_pos : 0 < snakeRadius := by norm_num [snakeRadius]

theorem sqrt_two_gt : (1.4142 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_two_lt : √2 < (1.4143 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_three_gt : (1.7320 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_three_lt : √3 < (1.7321 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_two_mul_sqrt_three : √2 * √3 = √6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

theorem sqrt_six_gt : (2.4494 : ℝ) < √2 * √3 := by
  rw [sqrt_two_mul_sqrt_three, Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_six_lt : √2 * √3 < (2.4495 : ℝ) := by
  rw [sqrt_two_mul_sqrt_three, Real.sqrt_lt' (by norm_num)]; norm_num

@[simp] theorem sq_sqrt_two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

@[simp] theorem sq_sqrt_three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem snakeK_pos : 0 < snakeK := by unfold snakeK; positivity

theorem snakeK_sub_snakeE_pos : 0 < snakeK - snakeE := by
  unfold snakeK snakeE
  linarith [sqrt_two_lt, sqrt_six_lt, sqrt_three_gt]

/-! ### Pieces, junctions and heading of the unit snake -/

/-- The lengths of the fourteen pieces of the first half of the unit snake. -/
def snakeLen : ℕ → ℝ
  | 0 => 2 * √3
  | 1 => π / 6
  | 2 => 2 * √3
  | 3 => 7 * π / 6
  | 4 => 1 + √3
  | 5 => π / 2
  | 6 => 1 + √3
  | 7 => 7 * π / 6
  | 8 => snakeK - snakeE
  | 9 => π / 4
  | 10 => 4 * π / 3
  | 11 => π / 4
  | 12 => snakeK - snakeE
  | 13 => 3 * π * snakeK / 2
  | _ => 0

/-- The signed curvatures of the fourteen pieces of the first half of the unit snake. -/
def snakeCurvature : ℕ → ℝ
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | 13 => -1 / snakeK
  | _ => 0

/-- The junction parameters of the unit snake: piece `n` is parametrized by
`[snakeT n, snakeT (n + 1)]`. -/
def snakeT (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, snakeLen j

/-- The heading of the unit snake at the junction parameter `snakeT n`. -/
def snakeTurn (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, snakeCurvature j * snakeLen j

/-- Half of the period of the unit snake. -/
def snakeHalf : ℝ := snakeT 14

/-- The heading of the first half of the unit snake, as a function on `ℝ` that is constant
outside `[0, snakeHalf]`. -/
def headingHalf (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 14,
    snakeCurvature j * (min (max x (snakeT j)) (snakeT (j + 1)) - snakeT j)

/-- The heading of the unit snake: it decreases by `π` over each half period. -/
def snakeHeading (t : ℝ) : ℝ :=
  headingHalf (snakeHalf * Int.fract (t / snakeHalf)) + π * Int.fract (t / snakeHalf) -
    π * (t / snakeHalf)

/-- The snake for `r = 1`, parametrized by arc length. -/
def snakeUnit (t : ℝ) : P := pt (-snakeK) 0 + ∫ u in (0 : ℝ)..t, angleDirection (snakeHeading u)

/-- The boundary curve of the snake of arXiv:2004.01049, with `r = 1.001`, parametrized by arc
length. -/
def snake (t : ℝ) : P := snakeRadius • snakeUnit (t / snakeRadius)

/-- The length of the snake. -/
def snakePeriod : ℝ := 2 * snakeRadius * snakeHalf

theorem snakeLen_nonneg (j : ℕ) : 0 ≤ snakeLen j := by
  have hK := snakeK_pos
  have hKe := snakeK_sub_snakeE_pos
  unfold snakeLen
  split <;> first | linarith | positivity

theorem snakeT_succ (n : ℕ) : snakeT (n + 1) = snakeT n + snakeLen n :=
  Finset.sum_range_succ _ _

theorem snakeTurn_succ (n : ℕ) :
    snakeTurn (n + 1) = snakeTurn n + snakeCurvature n * snakeLen n :=
  Finset.sum_range_succ _ _

@[simp] theorem snakeT_zero : snakeT 0 = 0 := by simp [snakeT]

@[simp] theorem snakeTurn_zero : snakeTurn 0 = 0 := by simp [snakeTurn]

theorem snakeT_mono : Monotone snakeT :=
  monotone_nat_of_le_succ fun n => by rw [snakeT_succ]; linarith [snakeLen_nonneg n]

theorem snakeT_nonneg (n : ℕ) : 0 ≤ snakeT n := by
  simpa using snakeT_mono (Nat.zero_le n)

theorem snakeT_le_succ (n : ℕ) : snakeT n ≤ snakeT (n + 1) := snakeT_mono (Nat.le_succ n)


theorem snakeHalf_pos : 0 < snakeHalf := by
  have h := snakeT_mono (show 1 ≤ 14 by norm_num)
  have h1 : snakeT 1 = 2 * √3 := by simp [snakeT, snakeLen]
  have : 0 < √3 := by positivity
  unfold snakeHalf
  linarith

/-- On piece `n`, the heading of the first half is affine with slope `snakeCurvature n`. -/
theorem headingHalf_eq {n : ℕ} (hn : n < 14) {x : ℝ}
    (hx : x ∈ Icc (snakeT n) (snakeT (n + 1))) :
    headingHalf x = snakeTurn n + snakeCurvature n * (x - snakeT n) := by
  let g : ℕ → ℝ := fun j => if j < n then snakeCurvature j * snakeLen j
    else if j = n then snakeCurvature n * (x - snakeT n) else 0
  have key : ∀ j ∈ Finset.range 14,
      snakeCurvature j * (min (max x (snakeT j)) (snakeT (j + 1)) - snakeT j) = g j := by
    intro j _
    simp only [g]
    rcases lt_trichotomy j n with h | rfl | h
    · have h1 : snakeT (j + 1) ≤ snakeT n := snakeT_mono (by omega)
      have h2 : snakeT j ≤ snakeT (j + 1) := snakeT_le_succ j
      rw [max_eq_left (by linarith [hx.1]), min_eq_right (by linarith [hx.1]), snakeT_succ]
      simp only [h, ite_true]
      ring
    · rw [max_eq_left hx.1, min_eq_left hx.2]
      simp
    · have h1 : snakeT (n + 1) ≤ snakeT j := snakeT_mono (by omega)
      have h2 : snakeT j ≤ snakeT (j + 1) := snakeT_le_succ j
      rw [max_eq_right (by linarith [hx.2]), min_eq_left h2]
      simp only [show ¬ j < n by omega, show j ≠ n by omega, ite_false]
      ring
  have h1 : ∑ j ∈ Finset.range n, g j = snakeTurn n :=
    Finset.sum_congr rfl fun j hj => by simp [g, Finset.mem_range.1 hj]
  have h2 : ∑ j ∈ Finset.Ico n 14, g j = g n := by
    refine Finset.sum_eq_single_of_mem n (by simp [hn]) fun j hj hjn => ?_
    have := (Finset.mem_Ico.1 hj).1
    simp [g, show ¬ j < n by omega, hjn]
  rw [headingHalf, Finset.sum_congr rfl key, ← Finset.sum_range_add_sum_Ico g hn.le, h1, h2]
  simp [g]

theorem headingHalf_zero : headingHalf 0 = 0 := by
  have := headingHalf_eq (n := 0) (by norm_num) (x := 0) (by simp [snakeT_nonneg])
  simpa using this

theorem continuous_headingHalf : Continuous headingHalf := by
  unfold headingHalf
  fun_prop

/-! ### Values at the junctions -/

/-! ### Values at the junctions -/

theorem snakeT_1 : snakeT 1 = 2 * √3 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_2 : snakeT 2 = 2 * √3 + π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_3 : snakeT 3 = 4 * √3 + π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_4 : snakeT 4 = 4 * √3 + 4 * π / 3 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_5 : snakeT 5 = 1 + 5 * √3 + 4 * π / 3 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_6 : snakeT 6 = 1 + 5 * √3 + 11 * π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_7 : snakeT 7 = 2 + 6 * √3 + 11 * π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_8 : snakeT 8 = 2 + 6 * √3 + 3 * π := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_9 : snakeT 9 = 6 + 8 * √3 - 3 * √2 - √2 * √3 + 3 * π := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_10 : snakeT 10 = 6 + 8 * √3 - 3 * √2 - √2 * √3 + 13 * π / 4 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_11 : snakeT 11 = 6 + 8 * √3 - 3 * √2 - √2 * √3 + 55 * π / 12 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_12 : snakeT 12 = 6 + 8 * √3 - 3 * √2 - √2 * √3 + 29 * π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_13 : snakeT 13 = 10 + 10 * √3 - 6 * √2 - 2 * (√2 * √3) + 29 * π / 6 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeT_14 :
    snakeT 14 = 10 + 10 * √3 - 6 * √2 - 2 * (√2 * √3) + 47 * π / 6 + 3 * √3 * π / 2 := by
  simp only [snakeT, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeK, snakeE]
  ring

theorem snakeTurn_1 : snakeTurn 1 = 0 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_2 : snakeTurn 2 = π / 6 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_3 : snakeTurn 3 = π / 6 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_4 : snakeTurn 4 = 4 * π / 3 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_5 : snakeTurn 5 = 4 * π / 3 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_6 : snakeTurn 6 = 5 * π / 6 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_7 : snakeTurn 7 = 5 * π / 6 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_8 : snakeTurn 8 = -(π / 3) := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_9 : snakeTurn 9 = -(π / 3) := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_10 : snakeTurn 10 = -(7 * π / 12) := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_11 : snakeTurn 11 = 3 * π / 4 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_12 : snakeTurn 12 = π / 2 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_13 : snakeTurn 13 = π / 2 := by
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  ring

theorem snakeTurn_14 : snakeTurn 14 = -π := by
  have hK := snakeK_pos.ne'
  simp only [snakeTurn, Finset.sum_range_succ, Finset.sum_range_zero, snakeLen, snakeCurvature]
  field_simp
  ring

theorem snakeCurvature_0 : snakeCurvature 0 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_1 : snakeCurvature 1 = 1 := by simp [snakeCurvature]

theorem snakeCurvature_2 : snakeCurvature 2 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_3 : snakeCurvature 3 = 1 := by simp [snakeCurvature]

theorem snakeCurvature_4 : snakeCurvature 4 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_5 : snakeCurvature 5 = -1 := by simp [snakeCurvature]

theorem snakeCurvature_6 : snakeCurvature 6 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_7 : snakeCurvature 7 = -1 := by simp [snakeCurvature]

theorem snakeCurvature_8 : snakeCurvature 8 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_9 : snakeCurvature 9 = -1 := by simp [snakeCurvature]

theorem snakeCurvature_10 : snakeCurvature 10 = 1 := by simp [snakeCurvature]

theorem snakeCurvature_11 : snakeCurvature 11 = -1 := by simp [snakeCurvature]

theorem snakeCurvature_12 : snakeCurvature 12 = 0 := by simp [snakeCurvature]

theorem snakeCurvature_13 : snakeCurvature 13 = -1 / snakeK := by simp [snakeCurvature]

theorem headingHalf_snakeHalf : headingHalf snakeHalf = -π := by
  rw [snakeHalf, headingHalf_eq (n := 13) (by norm_num) ⟨snakeT_le_succ 13, le_rfl⟩,
    show snakeT 14 = snakeT 13 + snakeLen 13 from snakeT_succ 13, add_sub_cancel_left,
    ← snakeTurn_succ]
  exact snakeTurn_14


/-! ### The heading -/

theorem snakeHeading_eq_headingHalf {t : ℝ} (ht : t ∈ Icc 0 snakeHalf) :
    snakeHeading t = headingHalf t := by
  have hh := snakeHalf_pos
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [snakeHeading, div_self hh.ne', Int.fract_one, headingHalf_snakeHalf]
    simp [headingHalf_zero]
  · have hfr : Int.fract (t / snakeHalf) = t / snakeHalf :=
      Int.fract_eq_self.2 ⟨div_nonneg ht.1 hh.le, (div_lt_one hh).2 hlt⟩
    rw [snakeHeading, hfr, mul_div_cancel₀ _ hh.ne']
    ring

/-- On piece `n`, the heading is affine with slope `snakeCurvature n`. -/
theorem snakeHeading_piece {n : ℕ} (hn : n < 14) {t : ℝ}
    (ht : t ∈ Icc (snakeT n) (snakeT (n + 1))) :
    snakeHeading t = snakeTurn n + snakeCurvature n * (t - snakeT n) := by
  rw [snakeHeading_eq_headingHalf ⟨(snakeT_nonneg n).trans ht.1,
    ht.2.trans (snakeT_mono (by omega))⟩, headingHalf_eq hn ht]

theorem snakeHeading_add_half (t : ℝ) : snakeHeading (t + snakeHalf) = snakeHeading t - π := by
  have hh := snakeHalf_pos
  have h : (t + snakeHalf) / snakeHalf = t / snakeHalf + 1 := by
    rw [add_div, div_self hh.ne']
  rw [snakeHeading, snakeHeading, h, Int.fract_add_one]
  ring

theorem continuous_snakeHeading : Continuous snakeHeading := by
  have hf : Continuous fun x : ℝ => headingHalf (snakeHalf * x) + π * x :=
    (continuous_headingHalf.comp (continuous_const.mul continuous_id)).add
      (continuous_const.mul continuous_id)
  have h01 : (fun x : ℝ => headingHalf (snakeHalf * x) + π * x) 0 =
      (fun x : ℝ => headingHalf (snakeHalf * x) + π * x) 1 := by
    simp [headingHalf_zero, headingHalf_snakeHalf]
  have h := (ContinuousOn.comp_fract'' hf.continuousOn h01).comp
    (continuous_id.div_const snakeHalf)
  exact h.sub (continuous_const.mul (continuous_id.div_const snakeHalf))

/-! ### Unit directions -/

theorem angleDirection_eq_smul (θ : ℝ) :
    angleDirection θ = Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
  ext i
  fin_cases i <;> simp [angleDirection, pt]

theorem angleDirection_eq_pt {θ x y : ℝ} (hx : Real.cos θ = x) (hy : Real.sin θ = y) :
    angleDirection θ = pt x y := by
  rw [angleDirection, hx, hy]

theorem continuous_angleDirection : Continuous angleDirection := by
  simp_rw [funext angleDirection_eq_smul]
  fun_prop

theorem hasDerivAt_angleDirection (θ : ℝ) :
    HasDerivAt angleDirection (angleDirection (θ + π / 2)) θ := by
  have h := ((Real.hasDerivAt_cos θ).smul_const (pt 1 0 : P)).add
    ((Real.hasDerivAt_sin θ).smul_const (pt 0 1 : P))
  convert h using 1
  · funext x
    simp [angleDirection_eq_smul]
  · rw [angleDirection_eq_smul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem angleDirection_add_pi (θ : ℝ) : angleDirection (θ + π) = -angleDirection θ := by
  ext i
  fin_cases i <;> simp [angleDirection, pt]

theorem angleDirection_sub_pi (θ : ℝ) : angleDirection (θ - π) = -angleDirection θ := by
  ext i
  fin_cases i <;> simp [angleDirection, pt]

/-- The integral of the unit direction along an arc of constant nonzero curvature `κ`. -/
theorem integral_angleDirection_affine (θ κ a b : ℝ) (hκ : κ ≠ 0) :
    ∫ u in a..b, angleDirection (θ + κ * (u - a)) =
      κ⁻¹ • (angleDirection (θ + κ * (b - a) - π / 2) - angleDirection (θ - π / 2)) := by
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt
      (fun u => κ⁻¹ • angleDirection (θ + κ * (u - a) - π / 2))
      (angleDirection (θ + κ * (u - a))) u := by
    intro u _
    have hlin : HasDerivAt (fun u : ℝ => θ + κ * (u - a) - π / 2) κ u := by
      have := ((hasDerivAt_id u).sub_const a).const_mul κ
      simpa using (this.const_add θ).sub_const (π / 2)
    have := ((hasDerivAt_angleDirection _).scomp u hlin).const_smul κ⁻¹
    rw [smul_smul, inv_mul_cancel₀ hκ, one_smul, sub_add_cancel] at this
    exact this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_angleDirection.comp (by fun_prop)).intervalIntegrable _ _)]
  simp [smul_sub]

/-! ### The unit snake -/

theorem continuous_angleDirection_snakeHeading :
    Continuous fun u => angleDirection (snakeHeading u) :=
  continuous_angleDirection.comp continuous_snakeHeading

theorem hasDerivAt_snakeUnit (t : ℝ) :
    HasDerivAt snakeUnit (angleDirection (snakeHeading t)) t :=
  ((continuous_angleDirection_snakeHeading.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _

theorem deriv_snakeUnit (t : ℝ) : deriv snakeUnit t = angleDirection (snakeHeading t) :=
  (hasDerivAt_snakeUnit t).deriv

theorem continuous_snakeUnit : Continuous snakeUnit :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_snakeUnit t).continuousAt

@[simp] theorem snakeUnit_zero : snakeUnit 0 = pt (-snakeK) 0 := by simp [snakeUnit]

theorem snakeUnit_sub (a b : ℝ) :
    snakeUnit b - snakeUnit a = ∫ u in a..b, angleDirection (snakeHeading u) := by
  have hi := fun x y => continuous_angleDirection_snakeHeading.intervalIntegrable (μ := volume) x y
  rw [snakeUnit, snakeUnit, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]

/-- On piece `n`, the unit snake is the integral of an affinely turning unit direction. -/
theorem snakeUnit_piece {n : ℕ} (hn : n < 14) {t : ℝ}
    (ht : t ∈ Icc (snakeT n) (snakeT (n + 1))) :
    snakeUnit t = snakeUnit (snakeT n) +
      ∫ u in snakeT n..t, angleDirection (snakeTurn n + snakeCurvature n * (u - snakeT n)) := by
  rw [← sub_eq_iff_eq_add', snakeUnit_sub]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht.1] at hu
  rw [snakeHeading_piece hn ⟨hu.1, hu.2.trans ht.2⟩]

/-- On a segment piece, the unit snake moves along a line with constant heading. -/
theorem snakeUnit_segment {n : ℕ} (hn : n < 14) (hκ : snakeCurvature n = 0) {t : ℝ}
    (ht : t ∈ Icc (snakeT n) (snakeT (n + 1))) :
    snakeUnit t = snakeUnit (snakeT n) + (t - snakeT n) • angleDirection (snakeTurn n) := by
  rw [snakeUnit_piece hn ht, hκ]
  simp

/-- On an arc piece, the unit snake moves along a circle of radius `1 / |snakeCurvature n|`. -/
theorem snakeUnit_arc {n : ℕ} (hn : n < 14) (hκ : snakeCurvature n ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (snakeT n) (snakeT (n + 1))) :
    snakeUnit t = snakeUnit (snakeT n) + (snakeCurvature n)⁻¹ •
      (angleDirection (snakeTurn n + snakeCurvature n * (t - snakeT n) - π / 2) -
        angleDirection (snakeTurn n - π / 2)) := by
  rw [snakeUnit_piece hn ht, integral_angleDirection_affine _ _ _ _ hκ]


/-! ### Unit directions at multiples of `15°` -/

theorem angleDirection_zero : angleDirection 0 = pt 1 0 :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_pi_div_two : angleDirection (π / 2) = pt 0 1 :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_neg_pi_div_two : angleDirection (-(π / 2)) = pt 0 (-1) :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_pi : angleDirection π = pt (-1) 0 :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_pi_div_six : angleDirection (π / 6) = pt (√3 / 2) (1 / 2) :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_pi_div_three : angleDirection (π / 3) = pt (1 / 2) (√3 / 2) :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_neg_pi_div_three : angleDirection (-(π / 3)) = pt (1 / 2) (-(√3 / 2)) :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_two_pi_div_three :
    angleDirection (2 * π / 3) = pt (-(1 / 2)) (√3 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring]
  exact angleDirection_eq_pt (by simp [Real.cos_pi_sub]) (by simp [Real.sin_pi_sub])

theorem angleDirection_five_pi_div_six :
    angleDirection (5 * π / 6) = pt (-(√3 / 2)) (1 / 2) := by
  rw [show 5 * π / 6 = π - π / 6 by ring]
  exact angleDirection_eq_pt (by simp [Real.cos_pi_sub]) (by simp [Real.sin_pi_sub])

theorem angleDirection_four_pi_div_three :
    angleDirection (4 * π / 3) = pt (-(1 / 2)) (-(√3 / 2)) := by
  rw [show 4 * π / 3 = π / 3 + π by ring]
  exact angleDirection_eq_pt (by simp [Real.cos_add_pi]) (by simp [Real.sin_add_pi])

theorem angleDirection_neg_five_pi_div_six :
    angleDirection (-(5 * π / 6)) = pt (-(√3 / 2)) (-(1 / 2)) := by
  rw [show -(5 * π / 6) = -(π - π / 6) by ring]
  exact angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_pi_div_four : angleDirection (π / 4) = pt (√2 / 2) (√2 / 2) :=
  angleDirection_eq_pt (by simp) (by simp)

theorem angleDirection_neg_pi_div_twelve :
    angleDirection (-(π / 12)) = pt ((√2 + √2 * √3) / 4) ((√2 - √2 * √3) / 4) := by
  rw [show -(π / 12) = -(π / 3 - π / 4) by ring]
  refine angleDirection_eq_pt ?_ ?_
  · rw [Real.cos_neg, Real.cos_sub]
    simp only [Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring
  · rw [Real.sin_neg, Real.sin_sub]
    simp only [Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring


/-! ### The fourteen pieces of the first half -/

/-- Proves an identity between points of the plane given by coordinates that are polynomials in
`√2` and `√3`. -/
macro "snake_coords" : tactic =>
  `(tactic| (ext i; fin_cases i <;> simp [pt, snakeK, snakeE] <;> (try ring_nf) <;>
    (try simp only [sq_sqrt_two, sq_sqrt_three]) <;> (try ring_nf)))

/-- The segment from `S` along `ℓ₁₁`. -/
theorem snakeUnit_on0 {t : ℝ} (ht : t ∈ Icc (snakeT 0) (snakeT 1)) :
    snakeUnit t = (snakeK - t) • angleDirection π := by
  rw [snakeUnit_segment (n := 0) (by norm_num) snakeCurvature_0 ht, snakeT_zero, snakeUnit_zero,
    snakeTurn_zero, angleDirection_zero, angleDirection_pi]
  snake_coords

theorem snakeUnit_T1 : snakeUnit (snakeT 1) = pt (√3 - 2) 0 := by
  rw [snakeUnit_on0 ⟨snakeT_le_succ 0, le_rfl⟩, snakeT_1, angleDirection_pi]
  snake_coords

/-- The arc `a₅`. -/
theorem snakeUnit_on1 {t : ℝ} (ht : t ∈ Icc (snakeT 1) (snakeT 2)) :
    snakeUnit t = pt (√3 - 2) 1 + angleDirection (-(π / 2) + (t - snakeT 1)) := by
  rw [snakeUnit_arc (n := 1) (by norm_num) (by norm_num [snakeCurvature_1]) ht, snakeUnit_T1,
    snakeTurn_1, snakeCurvature_1,
    show (0 : ℝ) + 1 * (t - snakeT 1) - π / 2 = -(π / 2) + (t - snakeT 1) by ring,
    show (0 : ℝ) - π / 2 = -(π / 2) by ring, angleDirection_neg_pi_div_two]
  snake_coords

theorem snakeUnit_T2 : snakeUnit (snakeT 2) = pt (√3 - 3 / 2) (1 - √3 / 2) := by
  rw [snakeUnit_on1 ⟨snakeT_le_succ 1, le_rfl⟩,
    show -(π / 2) + (snakeT 2 - snakeT 1) = -(π / 3) by rw [snakeT_1, snakeT_2]; ring,
    angleDirection_neg_pi_div_three]
  snake_coords

/-- The segment along `ℓ₄`, outward. -/
theorem snakeUnit_on2 {t : ℝ} (ht : t ∈ Icc (snakeT 2) (snakeT 3)) :
    snakeUnit t = (2 - √3 + (t - snakeT 2)) • angleDirection (π / 6) := by
  rw [snakeUnit_segment (n := 2) (by norm_num) snakeCurvature_2 ht, snakeUnit_T2, snakeTurn_2,
    angleDirection_pi_div_six]
  snake_coords

theorem snakeUnit_T3 : snakeUnit (snakeT 3) = pt (3 / 2 + √3) (1 + √3 / 2) := by
  rw [snakeUnit_on2 ⟨snakeT_le_succ 2, le_rfl⟩, snakeT_2, snakeT_3, angleDirection_pi_div_six]
  snake_coords

/-- The arc `a₇`. -/
theorem snakeUnit_on3 {t : ℝ} (ht : t ∈ Icc (snakeT 3) (snakeT 4)) :
    snakeUnit t = pt (1 + √3) (1 + √3) + angleDirection (-(π / 3) + (t - snakeT 3)) := by
  rw [snakeUnit_arc (n := 3) (by norm_num) (by norm_num [snakeCurvature_3]) ht, snakeUnit_T3,
    snakeTurn_3, snakeCurvature_3,
    show π / 6 + 1 * (t - snakeT 3) - π / 2 = -(π / 3) + (t - snakeT 3) by ring,
    show π / 6 - π / 2 = -(π / 3) by ring, angleDirection_neg_pi_div_three]
  snake_coords

theorem snakeUnit_T4 : snakeUnit (snakeT 4) = pt (1 + √3 / 2) (3 / 2 + √3) := by
  rw [snakeUnit_on3 ⟨snakeT_le_succ 3, le_rfl⟩,
    show -(π / 3) + (snakeT 4 - snakeT 3) = 5 * π / 6 by rw [snakeT_3, snakeT_4]; ring,
    angleDirection_five_pi_div_six]
  snake_coords

/-- The segment along `ℓ₃`, inward. -/
theorem snakeUnit_on4 {t : ℝ} (ht : t ∈ Icc (snakeT 4) (snakeT 5)) :
    snakeUnit t = (snakeK - (t - snakeT 4)) • angleDirection (π / 3) := by
  rw [snakeUnit_segment (n := 4) (by norm_num) snakeCurvature_4 ht, snakeUnit_T4, snakeTurn_4,
    angleDirection_four_pi_div_three, angleDirection_pi_div_three]
  snake_coords

theorem snakeUnit_T5 : snakeUnit (snakeT 5) = pt (1 / 2) (√3 / 2) := by
  rw [snakeUnit_on4 ⟨snakeT_le_succ 4, le_rfl⟩, snakeT_4, snakeT_5, angleDirection_pi_div_three]
  snake_coords

/-- The arc `a₄`. -/
theorem snakeUnit_on5 {t : ℝ} (ht : t ∈ Icc (snakeT 5) (snakeT 6)) :
    snakeUnit t = pt ((1 - √3) / 2) ((1 + √3) / 2) +
      angleDirection (11 * π / 6 - (t - snakeT 5)) := by
  rw [snakeUnit_arc (n := 5) (by norm_num) (by norm_num [snakeCurvature_5]) ht, snakeUnit_T5,
    snakeTurn_5, snakeCurvature_5,
    show angleDirection (4 * π / 3 + -1 * (t - snakeT 5) - π / 2) =
      -angleDirection (11 * π / 6 - (t - snakeT 5)) by
        rw [← angleDirection_sub_pi]; congr 1; ring,
    show 4 * π / 3 - π / 2 = 5 * π / 6 by ring, angleDirection_five_pi_div_six]
  snake_coords

theorem snakeUnit_T6 : snakeUnit (snakeT 6) = pt (-(√3 / 2)) (1 / 2) := by
  rw [snakeUnit_on5 ⟨snakeT_le_succ 5, le_rfl⟩,
    show 11 * π / 6 - (snakeT 6 - snakeT 5) = 4 * π / 3 by rw [snakeT_5, snakeT_6]; ring,
    angleDirection_four_pi_div_three]
  snake_coords

/-- The segment along `ℓ₁₂`, outward. -/
theorem snakeUnit_on6 {t : ℝ} (ht : t ∈ Icc (snakeT 6) (snakeT 7)) :
    snakeUnit t = (1 + (t - snakeT 6)) • angleDirection (5 * π / 6) := by
  rw [snakeUnit_segment (n := 6) (by norm_num) snakeCurvature_6 ht, snakeUnit_T6, snakeTurn_6,
    angleDirection_five_pi_div_six]
  snake_coords

theorem snakeUnit_T7 : snakeUnit (snakeT 7) = pt (-(3 / 2) - √3) (1 + √3 / 2) := by
  rw [snakeUnit_on6 ⟨snakeT_le_succ 6, le_rfl⟩, snakeT_6, snakeT_7,
    angleDirection_five_pi_div_six]
  snake_coords

/-- The arc `a₆`. -/
theorem snakeUnit_on7 {t : ℝ} (ht : t ∈ Icc (snakeT 7) (snakeT 8)) :
    snakeUnit t = pt (-1 - √3) (1 + √3) + angleDirection (4 * π / 3 - (t - snakeT 7)) := by
  rw [snakeUnit_arc (n := 7) (by norm_num) (by norm_num [snakeCurvature_7]) ht, snakeUnit_T7,
    snakeTurn_7, snakeCurvature_7,
    show angleDirection (5 * π / 6 + -1 * (t - snakeT 7) - π / 2) =
      -angleDirection (4 * π / 3 - (t - snakeT 7)) by
        rw [← angleDirection_sub_pi]; congr 1; ring,
    show 5 * π / 6 - π / 2 = π / 3 by ring, angleDirection_pi_div_three]
  snake_coords

theorem snakeUnit_T8 : snakeUnit (snakeT 8) = pt (-1 - √3 / 2) (3 / 2 + √3) := by
  rw [snakeUnit_on7 ⟨snakeT_le_succ 7, le_rfl⟩,
    show 4 * π / 3 - (snakeT 8 - snakeT 7) = π / 6 by rw [snakeT_7, snakeT_8]; ring,
    angleDirection_pi_div_six]
  snake_coords

/-- The segment `E'E` along `ℓ₁`, inward. -/
theorem snakeUnit_on8 {t : ℝ} (ht : t ∈ Icc (snakeT 8) (snakeT 9)) :
    snakeUnit t = (snakeK - (t - snakeT 8)) • angleDirection (2 * π / 3) := by
  rw [snakeUnit_segment (n := 8) (by norm_num) snakeCurvature_8 ht, snakeUnit_T8, snakeTurn_8,
    angleDirection_neg_pi_div_three, angleDirection_two_pi_div_three]
  snake_coords

/-- The point `E`. -/
theorem snakeUnit_T9 : snakeUnit (snakeT 9) = pt (-(snakeE / 2)) (snakeE * √3 / 2) := by
  rw [snakeUnit_on8 ⟨snakeT_le_succ 8, le_rfl⟩, snakeT_8, snakeT_9,
    angleDirection_two_pi_div_three]
  snake_coords

/-- The arc `a₁`, with center `B`. -/
theorem snakeUnit_on9 {t : ℝ} (ht : t ∈ Icc (snakeT 9) (snakeT 10)) :
    snakeUnit t = pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2) +
      angleDirection (π / 6 - (t - snakeT 9)) := by
  rw [snakeUnit_arc (n := 9) (by norm_num) (by norm_num [snakeCurvature_9]) ht, snakeUnit_T9,
    snakeTurn_9, snakeCurvature_9,
    show angleDirection (-(π / 3) + -1 * (t - snakeT 9) - π / 2) =
      -angleDirection (π / 6 - (t - snakeT 9)) by
        rw [← angleDirection_sub_pi]; congr 1; ring,
    show -(π / 3) - π / 2 = -(5 * π / 6) by ring, angleDirection_neg_five_pi_div_six]
  snake_coords

/-- The point `M`. -/
theorem snakeUnit_T10 : snakeUnit (snakeT 10) =
    pt (-(snakeE + √3) / 2 + (√2 + √2 * √3) / 4) ((snakeE * √3 - 1) / 2 + (√2 - √2 * √3) / 4) := by
  rw [snakeUnit_on9 ⟨snakeT_le_succ 9, le_rfl⟩,
    show π / 6 - (snakeT 10 - snakeT 9) = -(π / 12) by rw [snakeT_9, snakeT_10]; ring,
    angleDirection_neg_pi_div_twelve]
  snake_coords

/-- The arc `a₂`, with center `D`. -/
theorem snakeUnit_on10 {t : ℝ} (ht : t ∈ Icc (snakeT 10) (snakeT 11)) :
    snakeUnit t =
      pt (1 - √2) (snakeE - √2) + angleDirection (-(13 * π / 12) + (t - snakeT 10)) := by
  rw [snakeUnit_arc (n := 10) (by norm_num) (by norm_num [snakeCurvature_10]) ht, snakeUnit_T10,
    snakeTurn_10, snakeCurvature_10,
    show -(7 * π / 12) + 1 * (t - snakeT 10) - π / 2 = -(13 * π / 12) + (t - snakeT 10) by ring,
    show -(7 * π / 12) - π / 2 = -(π / 12) - π by ring, angleDirection_sub_pi,
    angleDirection_neg_pi_div_twelve]
  snake_coords

/-- The point `N`. -/
theorem snakeUnit_T11 : snakeUnit (snakeT 11) = pt (1 - √2 / 2) (snakeE - √2 / 2) := by
  rw [snakeUnit_on10 ⟨snakeT_le_succ 10, le_rfl⟩,
    show -(13 * π / 12) + (snakeT 11 - snakeT 10) = π / 4 by rw [snakeT_10, snakeT_11]; ring,
    angleDirection_pi_div_four]
  snake_coords

/-- The arc `a₃`, with center `C`. -/
theorem snakeUnit_on11 {t : ℝ} (ht : t ∈ Icc (snakeT 11) (snakeT 12)) :
    snakeUnit t = pt 1 snakeE + angleDirection (5 * π / 4 - (t - snakeT 11)) := by
  rw [snakeUnit_arc (n := 11) (by norm_num) (by norm_num [snakeCurvature_11]) ht, snakeUnit_T11,
    snakeTurn_11, snakeCurvature_11,
    show angleDirection (3 * π / 4 + -1 * (t - snakeT 11) - π / 2) =
      -angleDirection (5 * π / 4 - (t - snakeT 11)) by
        rw [← angleDirection_sub_pi]; congr 1; ring,
    show 3 * π / 4 - π / 2 = π / 4 by ring, angleDirection_pi_div_four]
  snake_coords

/-- The point `F`. -/
theorem snakeUnit_T12 : snakeUnit (snakeT 12) = pt 0 snakeE := by
  rw [snakeUnit_on11 ⟨snakeT_le_succ 11, le_rfl⟩,
    show 5 * π / 4 - (snakeT 12 - snakeT 11) = π by rw [snakeT_11, snakeT_12]; ring,
    angleDirection_pi]
  snake_coords

/-- The segment `FF'` along `ℓ₂`, outward. -/
theorem snakeUnit_on12 {t : ℝ} (ht : t ∈ Icc (snakeT 12) (snakeT 13)) :
    snakeUnit t = (snakeE + (t - snakeT 12)) • angleDirection (π / 2) := by
  rw [snakeUnit_segment (n := 12) (by norm_num) snakeCurvature_12 ht, snakeUnit_T12, snakeTurn_12,
    angleDirection_pi_div_two]
  snake_coords

/-- The point `F'`. -/
theorem snakeUnit_T13 : snakeUnit (snakeT 13) = pt 0 snakeK := by
  rw [snakeUnit_on12 ⟨snakeT_le_succ 12, le_rfl⟩, snakeT_12, snakeT_13,
    angleDirection_pi_div_two]
  snake_coords

/-- The arc `a₈`, of radius `K`. -/
theorem snakeUnit_on13 {t : ℝ} (ht : t ∈ Icc (snakeT 13) (snakeT 14)) :
    snakeUnit t = pt snakeK snakeK + snakeK • angleDirection (π - (t - snakeT 13) / snakeK) := by
  have hK := snakeK_pos.ne'
  rw [snakeUnit_arc (n := 13) (by norm_num) (by rw [snakeCurvature_13]; simp [hK]) ht,
    snakeUnit_T13, snakeTurn_13, snakeCurvature_13,
    show angleDirection (π / 2 + -1 / snakeK * (t - snakeT 13) - π / 2) =
      -angleDirection (π - (t - snakeT 13) / snakeK) by
        rw [← angleDirection_sub_pi]; congr 1; ring,
    show π / 2 - π / 2 = 0 by ring, angleDirection_zero,
    show (-1 / snakeK)⁻¹ = -snakeK by rw [inv_div, div_neg, div_one]]
  snake_coords

/-- The point `T`. -/
theorem snakeUnit_T14 : snakeUnit (snakeT 14) = pt snakeK 0 := by
  have hK := snakeK_pos.ne'
  rw [snakeUnit_on13 ⟨snakeT_le_succ 13, le_rfl⟩,
    show π - (snakeT 14 - snakeT 13) / snakeK = -(π / 2) by
      rw [snakeT_succ 13, add_sub_cancel_left]; simp only [snakeLen]; field_simp; ring,
    angleDirection_neg_pi_div_two]
  snake_coords


/-! ### The half-turn symmetry -/

/-- The second half of the unit snake is the rotation of the first half by `180°` about `O`. -/
theorem snakeUnit_antiperiodic : Function.Antiperiodic snakeUnit snakeHalf := by
  intro t
  have hi := fun x y => continuous_angleDirection_snakeHeading.intervalIntegrable (μ := volume) x y
  have h1 := snakeUnit_sub snakeHalf (t + snakeHalf)
  have h2 : ∫ u in snakeHalf..t + snakeHalf, angleDirection (snakeHeading u) =
      -(snakeUnit t - snakeUnit 0) := by
    rw [snakeUnit_sub, ← intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_add_right
      (fun u => angleDirection (snakeHeading u)) (a := 0) (b := t) snakeHalf
    rw [zero_add] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [snakeHeading_add_half, angleDirection_sub_pi]
  have hT : snakeUnit snakeHalf = pt snakeK 0 := snakeUnit_T14
  rw [h2, hT, snakeUnit_zero] at h1
  rw [sub_eq_iff_eq_add] at h1
  rw [h1]
  ext i
  fin_cases i <;> simp [pt]
  ring

theorem snakeUnit_periodic : Function.Periodic snakeUnit (2 * snakeHalf) :=
  snakeUnit_antiperiodic.periodic_two_mul

/-! ### The snake -/

theorem snake_eq (t : ℝ) : snake t = snakeRadius • snakeUnit (t / snakeRadius) := rfl

theorem snakeHalf_eq : snakeHalf =
    10 + 10 * √3 - 6 * √2 - 2 * √6 + 47 * π / 6 + 3 * √3 * π / 2 := by
  rw [snakeHalf, snakeT_14, sqrt_two_mul_sqrt_three]

theorem snakePeriod_eq : snakePeriod =
    2 * snakeRadius * (10 + 10 * √3 - 6 * √2 - 2 * √6 + 47 * π / 6 + 3 * √3 * π / 2) := by
  rw [snakePeriod, snakeHalf_eq]

theorem snakePeriod_pos : 0 < snakePeriod := by
  have := snakeHalf_pos
  have := snakeRadius_pos
  unfold snakePeriod
  positivity

/-- The rotation by `180°` about `O` maps the snake to itself, exchanging its two halves. -/
theorem snake_add_half_period (t : ℝ) : snake (t + snakePeriod / 2) = -snake t := by
  have hr := snakeRadius_pos.ne'
  rw [snake, snake, show (t + snakePeriod / 2) / snakeRadius = t / snakeRadius + snakeHalf by
    rw [snakePeriod]; field_simp, snakeUnit_antiperiodic, smul_neg]

theorem snake_antiperiodic : Function.Antiperiodic snake (snakePeriod / 2) :=
  snake_add_half_period

theorem snake_periodic : Function.Periodic snake snakePeriod := by
  simpa [mul_div_cancel₀] using snake_antiperiodic.periodic_two_mul

theorem hasDerivAt_snake (t : ℝ) :
    HasDerivAt snake (angleDirection (snakeHeading (t / snakeRadius))) t := by
  have hr := snakeRadius_pos.ne'
  have h := ((hasDerivAt_snakeUnit (t / snakeRadius)).scomp t
    (hasDerivAt_id t |>.div_const snakeRadius)).const_smul snakeRadius
  rw [smul_smul, one_div, mul_inv_cancel₀ hr, one_smul] at h
  exact h

theorem deriv_snake (t : ℝ) :
    deriv snake t = angleDirection (snakeHeading (t / snakeRadius)) :=
  (hasDerivAt_snake t).deriv

theorem continuous_snake : Continuous snake :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_snake t).continuousAt

/-- The snake is parametrized by arc length. -/
theorem norm_deriv_snake (t : ℝ) : ‖deriv snake t‖ = 1 := by
  rw [deriv_snake, norm_angleDirection]

/-- The snake is continuously differentiable. -/
theorem contDiff_snake : ContDiff ℝ 1 snake := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_snake t).differentiableAt, ?_⟩
  rw [funext deriv_snake]
  exact continuous_angleDirection.comp
    (continuous_snakeHeading.comp (continuous_id.div_const _))

theorem div_snakeRadius_mem_Icc {a b t : ℝ}
    (ht : t ∈ Icc (snakeRadius * a) (snakeRadius * b)) : t / snakeRadius ∈ Icc a b := by
  have hr := snakeRadius_pos
  constructor
  · rw [le_div_iff₀ hr]; linarith [ht.1]
  · rw [div_le_iff₀ hr]; linarith [ht.2]

/-- On piece `n`, the heading of the snake is affine. -/
theorem deriv_snake_piece {n : ℕ} (hn : n < 14) {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT n) (snakeRadius * snakeT (n + 1))) :
    deriv snake t =
      angleDirection (snakeTurn n + snakeCurvature n * (t / snakeRadius - snakeT n)) := by
  rw [deriv_snake, snakeHeading_piece hn (div_snakeRadius_mem_Icc ht)]


/-! ### The pieces of the snake -/

/-- The segment from `S` along `ℓ₁₁`. -/
theorem snake_on0 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 0) (snakeRadius * snakeT 1)) :
    snake t = snakeRadius • ((snakeK - t / snakeRadius) • angleDirection π) := by
  rw [snake_eq, snakeUnit_on0 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₅`. -/
theorem snake_on1 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 1) (snakeRadius * snakeT 2)) :
    snake t = snakeRadius •
      (pt (√3 - 2) 1 + angleDirection (-(π / 2) + (t / snakeRadius - snakeT 1))) := by
  rw [snake_eq, snakeUnit_on1 (div_snakeRadius_mem_Icc ht)]

/-- The segment along `ℓ₄`, outward. -/
theorem snake_on2 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 2) (snakeRadius * snakeT 3)) :
    snake t = snakeRadius • ((2 - √3 + (t / snakeRadius - snakeT 2)) • angleDirection (π / 6)) := by
  rw [snake_eq, snakeUnit_on2 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₇`. -/
theorem snake_on3 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 3) (snakeRadius * snakeT 4)) :
    snake t = snakeRadius •
      (pt (1 + √3) (1 + √3) + angleDirection (-(π / 3) + (t / snakeRadius - snakeT 3))) := by
  rw [snake_eq, snakeUnit_on3 (div_snakeRadius_mem_Icc ht)]

/-- The segment along `ℓ₃`, inward. -/
theorem snake_on4 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 4) (snakeRadius * snakeT 5)) :
    snake t = snakeRadius • ((snakeK - (t / snakeRadius - snakeT 4)) • angleDirection (π / 3)) := by
  rw [snake_eq, snakeUnit_on4 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₄`. -/
theorem snake_on5 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 5) (snakeRadius * snakeT 6)) :
    snake t = snakeRadius •
      (pt ((1 - √3) / 2) ((1 + √3) / 2) +
        angleDirection (11 * π / 6 - (t / snakeRadius - snakeT 5))) := by
  rw [snake_eq, snakeUnit_on5 (div_snakeRadius_mem_Icc ht)]

/-- The segment along `ℓ₁₂`, outward. -/
theorem snake_on6 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 6) (snakeRadius * snakeT 7)) :
    snake t = snakeRadius • ((1 + (t / snakeRadius - snakeT 6)) • angleDirection (5 * π / 6)) := by
  rw [snake_eq, snakeUnit_on6 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₆`. -/
theorem snake_on7 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 7) (snakeRadius * snakeT 8)) :
    snake t = snakeRadius •
      (pt (-1 - √3) (1 + √3) + angleDirection (4 * π / 3 - (t / snakeRadius - snakeT 7))) := by
  rw [snake_eq, snakeUnit_on7 (div_snakeRadius_mem_Icc ht)]

/-- The segment `E'E` along `ℓ₁`, inward. -/
theorem snake_on8 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 8) (snakeRadius * snakeT 9)) :
    snake t = snakeRadius •
      ((snakeK - (t / snakeRadius - snakeT 8)) • angleDirection (2 * π / 3)) := by
  rw [snake_eq, snakeUnit_on8 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₁`, with center `B`. -/
theorem snake_on9 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 9) (snakeRadius * snakeT 10)) :
    snake t = snakeRadius •
      (pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2) +
        angleDirection (π / 6 - (t / snakeRadius - snakeT 9))) := by
  rw [snake_eq, snakeUnit_on9 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₂`, with center `D`. -/
theorem snake_on10 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 10) (snakeRadius * snakeT 11)) :
    snake t = snakeRadius •
      (pt (1 - √2) (snakeE - √2) +
        angleDirection (-(13 * π / 12) + (t / snakeRadius - snakeT 10))) := by
  rw [snake_eq, snakeUnit_on10 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₃`, with center `C`. -/
theorem snake_on11 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 11) (snakeRadius * snakeT 12)) :
    snake t = snakeRadius •
      (pt 1 snakeE + angleDirection (5 * π / 4 - (t / snakeRadius - snakeT 11))) := by
  rw [snake_eq, snakeUnit_on11 (div_snakeRadius_mem_Icc ht)]

/-- The segment `FF'` along `ℓ₂`, outward. -/
theorem snake_on12 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 12) (snakeRadius * snakeT 13)) :
    snake t = snakeRadius •
      ((snakeE + (t / snakeRadius - snakeT 12)) • angleDirection (π / 2)) := by
  rw [snake_eq, snakeUnit_on12 (div_snakeRadius_mem_Icc ht)]

/-- The arc `a₈`, of radius `K`. -/
theorem snake_on13 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 13) (snakeRadius * snakeT 14)) :
    snake t = snakeRadius •
      (pt snakeK snakeK +
        snakeK • angleDirection (π - (t / snakeRadius - snakeT 13) / snakeK)) := by
  rw [snake_eq, snakeUnit_on13 (div_snakeRadius_mem_Icc ht)]

theorem deriv_snake_on0 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 0) (snakeRadius * snakeT 1)) :
    deriv snake t = angleDirection (0) := by
  rw [deriv_snake_piece (n := 0) (by norm_num) ht, snakeTurn_zero, snakeCurvature_0]
  congr 1
  ring

theorem deriv_snake_on1 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 1) (snakeRadius * snakeT 2)) :
    deriv snake t = angleDirection (t / snakeRadius - snakeT 1) := by
  rw [deriv_snake_piece (n := 1) (by norm_num) ht, snakeTurn_1, snakeCurvature_1]
  congr 1
  ring

theorem deriv_snake_on2 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 2) (snakeRadius * snakeT 3)) :
    deriv snake t = angleDirection (π / 6) := by
  rw [deriv_snake_piece (n := 2) (by norm_num) ht, snakeTurn_2, snakeCurvature_2]
  congr 1
  ring

theorem deriv_snake_on3 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 3) (snakeRadius * snakeT 4)) :
    deriv snake t = angleDirection (π / 6 + (t / snakeRadius - snakeT 3)) := by
  rw [deriv_snake_piece (n := 3) (by norm_num) ht, snakeTurn_3, snakeCurvature_3]
  congr 1
  ring

theorem deriv_snake_on4 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 4) (snakeRadius * snakeT 5)) :
    deriv snake t = angleDirection (4 * π / 3) := by
  rw [deriv_snake_piece (n := 4) (by norm_num) ht, snakeTurn_4, snakeCurvature_4]
  congr 1
  ring

theorem deriv_snake_on5 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 5) (snakeRadius * snakeT 6)) :
    deriv snake t = angleDirection (4 * π / 3 - (t / snakeRadius - snakeT 5)) := by
  rw [deriv_snake_piece (n := 5) (by norm_num) ht, snakeTurn_5, snakeCurvature_5]
  congr 1
  ring

theorem deriv_snake_on6 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 6) (snakeRadius * snakeT 7)) :
    deriv snake t = angleDirection (5 * π / 6) := by
  rw [deriv_snake_piece (n := 6) (by norm_num) ht, snakeTurn_6, snakeCurvature_6]
  congr 1
  ring

theorem deriv_snake_on7 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 7) (snakeRadius * snakeT 8)) :
    deriv snake t = angleDirection (5 * π / 6 - (t / snakeRadius - snakeT 7)) := by
  rw [deriv_snake_piece (n := 7) (by norm_num) ht, snakeTurn_7, snakeCurvature_7]
  congr 1
  ring

theorem deriv_snake_on8 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 8) (snakeRadius * snakeT 9)) :
    deriv snake t = angleDirection (-(π / 3)) := by
  rw [deriv_snake_piece (n := 8) (by norm_num) ht, snakeTurn_8, snakeCurvature_8]
  congr 1
  ring

theorem deriv_snake_on9 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 9) (snakeRadius * snakeT 10)) :
    deriv snake t = angleDirection (-(π / 3) - (t / snakeRadius - snakeT 9)) := by
  rw [deriv_snake_piece (n := 9) (by norm_num) ht, snakeTurn_9, snakeCurvature_9]
  congr 1
  ring

theorem deriv_snake_on10 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 10) (snakeRadius * snakeT 11)) :
    deriv snake t = angleDirection (-(7 * π / 12) + (t / snakeRadius - snakeT 10)) := by
  rw [deriv_snake_piece (n := 10) (by norm_num) ht, snakeTurn_10, snakeCurvature_10]
  congr 1
  ring

theorem deriv_snake_on11 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 11) (snakeRadius * snakeT 12)) :
    deriv snake t = angleDirection (3 * π / 4 - (t / snakeRadius - snakeT 11)) := by
  rw [deriv_snake_piece (n := 11) (by norm_num) ht, snakeTurn_11, snakeCurvature_11]
  congr 1
  ring

theorem deriv_snake_on12 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 12) (snakeRadius * snakeT 13)) :
    deriv snake t = angleDirection (π / 2) := by
  rw [deriv_snake_piece (n := 12) (by norm_num) ht, snakeTurn_12, snakeCurvature_12]
  congr 1
  ring

theorem deriv_snake_on13 {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 13) (snakeRadius * snakeT 14)) :
    deriv snake t = angleDirection (π / 2 - (t / snakeRadius - snakeT 13) / snakeK) := by
  rw [deriv_snake_piece (n := 13) (by norm_num) ht, snakeTurn_13, snakeCurvature_13]
  congr 1
  ring

end Drawable
