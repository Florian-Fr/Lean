module

public import Drawable.SnakeDefs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-! # The kite and the printed lengths of the snake

The named points of the construction of the snake in Section 4 of arXiv:2004.01049, for
`r = 1.001`, with `O` at the origin: the kite `ABDC` with `∠ABC = 15°`, `∠CBD = 30°` and
`|BD| = |CD| = 2r`, the tangent points `M`, `N` of the circles of radius `r` about `B`, `D`, `C`,
the points `E`, `F` with `OE ⊥ AB`, `OF ⊥ AC`, and the tangent point `E'` of the arc `a₆` with
`ℓ₁`. We check the lengths printed in the proof of Theorem 1.2 and that the arcs `a₁`, `a₂`, `a₃`
of the snake have centers `B`, `D`, `C`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Drawable

theorem sqrt_two_pow_three : √2 ^ 3 = 2 * √2 := by
  rw [pow_succ, sq_sqrt_two]

theorem sqrt_three_pow_three : √3 ^ 3 = 3 * √3 := by
  rw [pow_succ, sq_sqrt_three]

theorem sqrt_two_pow_four : √2 ^ 4 = 4 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt_two]; norm_num

theorem sqrt_three_pow_four : √3 ^ 4 = 9 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt_three]; norm_num

/-- Proves a polynomial identity in `√2` and `√3`. -/
macro "sqrt_ring" : tactic =>
  `(tactic| ((try simp only [snakeE, snakeK]) <;> ring_nf <;>
    (try simp only [sq_sqrt_two, sq_sqrt_three, sqrt_two_pow_three, sqrt_three_pow_three,
      sqrt_two_pow_four, sqrt_three_pow_four]) <;> (try ring_nf)))

theorem dist_pt_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  have h := dist_sq_coordinates (pt a b) (pt c d)
  simp only [pt_zero, pt_one] at h
  rw [← h, Real.sqrt_sq dist_nonneg]

theorem norm_pt (a b : ℝ) : ‖pt a b‖ = √(a ^ 2 + b ^ 2) := by
  have h := norm_sq_coordinates (pt a b)
  simp only [pt_zero, pt_one] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem dist_snakeRadius_smul (x y : P) :
    dist (snakeRadius • x) (snakeRadius • y) = dist x y * snakeRadius := by
  rw [dist_smul₀, Real.norm_of_nonneg snakeRadius_pos.le, mul_comm]

theorem norm_snakeRadius_smul (x : P) : ‖snakeRadius • x‖ = ‖x‖ * snakeRadius := by
  rw [norm_smul, Real.norm_of_nonneg snakeRadius_pos.le, mul_comm]

theorem snakeE_pos : 0 < snakeE := by
  unfold snakeE; linarith [sqrt_two_gt, sqrt_three_lt, sqrt_six_gt]

theorem angleDirection_pi_div_twelve :
    angleDirection (π / 12) = pt ((√2 + √2 * √3) / 4) ((√2 * √3 - √2) / 4) := by
  rw [show π / 12 = π / 3 - π / 4 by ring]
  refine angleDirection_eq_pt ?_ ?_
  · rw [Real.cos_sub]
    simp only [Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring
  · rw [Real.sin_sub]
    simp only [Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring

/-! ### The named points -/

/-- The apex `A` of the kite. -/
def snakePointA : P := snakeRadius • pt (snakeE * (√3 - 2)) snakeE

/-- The vertex `B` of the kite, the center of the arc `a₁`. -/
def snakePointB : P := snakeRadius • pt (-(snakeE + √3) / 2) ((snakeE * √3 - 1) / 2)

/-- The vertex `C` of the kite, the center of the arc `a₃`. -/
def snakePointC : P := snakeRadius • pt 1 snakeE

/-- The vertex `D` of the kite, the center of the arc `a₂`. -/
def snakePointD : P := snakeRadius • pt (1 - √2) (snakeE - √2)

/-- The point `E` on `ℓ₁`. -/
def snakePointE : P := snakeRadius • pt (-(snakeE / 2)) (snakeE * √3 / 2)

/-- The point `F` on `ℓ₂`. -/
def snakePointF : P := snakeRadius • pt 0 snakeE

/-- The tangent point `M` of the circles about `B` and `D`. -/
def snakePointM : P := snakeRadius •
  pt (-(snakeE + √3) / 2 + (√2 + √2 * √3) / 4) ((snakeE * √3 - 1) / 2 + (√2 - √2 * √3) / 4)

/-- The tangent point `N` of the circles about `C` and `D`. -/
def snakePointN : P := snakeRadius • pt (1 - √2 / 2) (snakeE - √2 / 2)

/-- The tangent point `E'` of the arc `a₆` with `ℓ₁`. -/
def snakePointE' : P := snakeRadius • pt (-1 - √3 / 2) (3 / 2 + √3)

/-- The point `F'` on `ℓ₂`. -/
def snakePointF' : P := snakeRadius • pt 0 snakeK

/-- The starting point `S` on `ℓ₁₁`. -/
def snakePointS : P := snakeRadius • pt (-snakeK) 0

/-- The point `T` on `ℓ₅`. -/
def snakePointT : P := snakeRadius • pt snakeK 0

/-! ### The snake passes through the named points -/

theorem snake_zero : snake 0 = snakePointS := by
  rw [snake_eq, zero_div, snakeUnit_zero, snakePointS]

theorem snake_T8 : snake (snakeRadius * snakeT 8) = snakePointE' := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T8, snakePointE']

theorem snake_T9 : snake (snakeRadius * snakeT 9) = snakePointE := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T9, snakePointE]

theorem snake_T10 : snake (snakeRadius * snakeT 10) = snakePointM := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T10, snakePointM]

theorem snake_T11 : snake (snakeRadius * snakeT 11) = snakePointN := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T11, snakePointN]

theorem snake_T12 : snake (snakeRadius * snakeT 12) = snakePointF := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T12, snakePointF]

theorem snake_T13 : snake (snakeRadius * snakeT 13) = snakePointF' := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T13, snakePointF']

theorem snake_T14 : snake (snakeRadius * snakeT 14) = snakePointT := by
  rw [snake_eq, mul_div_cancel_left₀ _ snakeRadius_pos.ne', snakeUnit_T14, snakePointT]

/-- The arc `a₁` of the snake lies on the circle of radius `r` about `B`. -/
theorem dist_snake_snakePointB {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 9) (snakeRadius * snakeT 10)) :
    dist (snake t) snakePointB = snakeRadius := by
  rw [snake_on9 ht, snakePointB, dist_snakeRadius_smul, dist_eq_norm, add_sub_cancel_left,
    norm_angleDirection, one_mul]

/-- The arc `a₂` of the snake lies on the circle of radius `r` about `D`. -/
theorem dist_snake_snakePointD {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 10) (snakeRadius * snakeT 11)) :
    dist (snake t) snakePointD = snakeRadius := by
  rw [snake_on10 ht, snakePointD, dist_snakeRadius_smul, dist_eq_norm, add_sub_cancel_left,
    norm_angleDirection, one_mul]

/-- The arc `a₃` of the snake lies on the circle of radius `r` about `C`. -/
theorem dist_snake_snakePointC {t : ℝ}
    (ht : t ∈ Icc (snakeRadius * snakeT 11) (snakeRadius * snakeT 12)) :
    dist (snake t) snakePointC = snakeRadius := by
  rw [snake_on11 ht, snakePointC, dist_snakeRadius_smul, dist_eq_norm, add_sub_cancel_left,
    norm_angleDirection, one_mul]

/-! ### The kite -/

theorem snakePointA_sub_snakePointB : snakePointA - snakePointB =
    snakeRadius • ((1 + snakeE * (2 - √3)) • angleDirection (π / 6)) := by
  rw [snakePointA, snakePointB, ← smul_sub, angleDirection_pi_div_six]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

theorem snakePointC_sub_snakePointB : snakePointC - snakePointB =
    snakeRadius • ((2 * √3) • angleDirection (π / 12)) := by
  rw [snakePointC, snakePointB, ← smul_sub, angleDirection_pi_div_twelve]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

theorem snakePointD_sub_snakePointB : snakePointD - snakePointB =
    snakeRadius • ((2 : ℝ) • angleDirection (-(π / 12))) := by
  rw [snakePointD, snakePointB, ← smul_sub, angleDirection_neg_pi_div_twelve]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

theorem inner_angleDirection (α β : ℝ) :
    inner ℝ (angleDirection α) (angleDirection β) = Real.cos (α - β) := by
  rw [Real.cos_sub]
  simp [angleDirection, pt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

/-- The angle between two vectors given in polar form. -/
theorem angle_smul_angleDirection {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 ≤ α - β) (hπ : α - β ≤ π) :
    InnerProductGeometry.angle (a • angleDirection α) (b • angleDirection β) = α - β := by
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hb, InnerProductGeometry.angle,
    inner_angleDirection, norm_angleDirection, norm_angleDirection, mul_one, div_one,
    Real.arccos_cos h0 hπ]

theorem angle_snakeRadius_smul (x y : P) :
    InnerProductGeometry.angle (snakeRadius • x) (snakeRadius • y) =
      InnerProductGeometry.angle x y := by
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ snakeRadius_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ snakeRadius_pos]

theorem one_add_snakeE_mul_pos : 0 < 1 + snakeE * (2 - √3) := by
  have := snakeE_pos
  have : 0 < 2 - √3 := by linarith [sqrt_three_lt]
  positivity

/-- The angle `∠ABC = 15°` of the kite. -/
theorem angle_snakePointA_B_C :
    EuclideanGeometry.angle snakePointA snakePointB snakePointC = π / 12 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, snakePointA_sub_snakePointB,
    snakePointC_sub_snakePointB, angle_snakeRadius_smul,
    angle_smul_angleDirection one_add_snakeE_mul_pos (by positivity)] <;>
  linarith [Real.pi_pos]

/-- The angle `∠CBD = 30°` of the kite. -/
theorem angle_snakePointC_B_D :
    EuclideanGeometry.angle snakePointC snakePointB snakePointD = π / 6 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, snakePointC_sub_snakePointB,
    snakePointD_sub_snakePointB, angle_snakeRadius_smul,
    angle_smul_angleDirection (by positivity) (by norm_num)] <;>
  linarith [Real.pi_pos]

/-- The angle `∠ABD = 45°` of the kite. -/
theorem angle_snakePointA_B_D :
    EuclideanGeometry.angle snakePointA snakePointB snakePointD = π / 4 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, snakePointA_sub_snakePointB,
    snakePointD_sub_snakePointB, angle_snakeRadius_smul,
    angle_smul_angleDirection one_add_snakeE_mul_pos (by norm_num)] <;>
  linarith [Real.pi_pos]

/-- `|BD| = 2r`. -/
theorem dist_snakePointB_snakePointD : dist snakePointB snakePointD = 2 * snakeRadius := by
  rw [dist_comm, dist_eq_norm, snakePointD_sub_snakePointB, norm_smul, norm_smul,
    norm_angleDirection, Real.norm_of_nonneg snakeRadius_pos.le]
  norm_num
  ring

theorem sqrt_eq_of_eq_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : √x = y := by
  rw [h, Real.sqrt_sq hy]

/-- `|CD| = 2r`: the kite is symmetric about `AD`. -/
theorem dist_snakePointC_snakePointD : dist snakePointC snakePointD = 2 * snakeRadius := by
  rw [snakePointC, snakePointD, dist_snakeRadius_smul, dist_pt_pt]
  congr 1
  exact sqrt_eq_of_eq_sq (by norm_num) (by sqrt_ring)

/-- `|AB| = |AC|`: the kite is symmetric about `AD`. -/
theorem dist_snakePointA_snakePointB_eq :
    dist snakePointA snakePointB = dist snakePointA snakePointC := by
  rw [snakePointA, snakePointB, snakePointC, dist_snakeRadius_smul, dist_snakeRadius_smul,
    dist_pt_pt, dist_pt_pt]
  congr 2
  sqrt_ring

/-- `M` is the midpoint of `BD`, so the circles of radius `r` about `B` and `D` touch at `M`. -/
theorem snakePointM_eq_midpoint : snakePointM = midpoint ℝ snakePointB snakePointD := by
  rw [midpoint_eq_smul_add, snakePointM, snakePointB, snakePointD, ← smul_add, smul_comm]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

/-- `N` is the midpoint of `CD`, so the circles of radius `r` about `C` and `D` touch at `N`. -/
theorem snakePointN_eq_midpoint : snakePointN = midpoint ℝ snakePointC snakePointD := by
  rw [midpoint_eq_smul_add, snakePointN, snakePointC, snakePointD, ← smul_add, smul_comm]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

theorem snakePointE_sub_snakePointB :
    snakePointE - snakePointB = snakeRadius • angleDirection (π / 6) := by
  rw [snakePointE, snakePointB, ← smul_sub, angleDirection_pi_div_six]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

/-- `E` lies on the circle of radius `r` about `B`. -/
theorem dist_snakePointB_snakePointE : dist snakePointB snakePointE = snakeRadius := by
  rw [dist_comm, dist_eq_norm, snakePointE_sub_snakePointB, norm_snakeRadius_smul,
    norm_angleDirection, one_mul]

/-- `F` lies on the circle of radius `r` about `C`. -/
theorem dist_snakePointC_snakePointF : dist snakePointC snakePointF = snakeRadius := by
  rw [snakePointC, snakePointF, dist_snakeRadius_smul, dist_pt_pt]
  norm_num

/-- `E` lies on the segment `AB`. -/
theorem snakePointE_mem_segment : snakePointE ∈ segment ℝ snakePointB snakePointA := by
  have hp := one_add_snakeE_mul_pos
  have hθ : 1 / (1 + snakeE * (2 - √3)) ≤ 1 := by
    rw [div_le_one hp]
    have := snakeE_pos
    have : 0 < 2 - √3 := by linarith [sqrt_three_lt]
    nlinarith
  refine ⟨1 - 1 / (1 + snakeE * (2 - √3)), 1 / (1 + snakeE * (2 - √3)), sub_nonneg.2 hθ,
    by positivity, by ring, ?_⟩
  have hE : snakePointE = snakePointB +
      (1 / (1 + snakeE * (2 - √3))) • (snakePointA - snakePointB) := by
    rw [snakePointA_sub_snakePointB, smul_comm, smul_smul (1 / (1 + snakeE * (2 - √3))),
      one_div, inv_mul_cancel₀ hp.ne', one_smul, ← snakePointE_sub_snakePointB]
    abel
  rw [hE, sub_smul, one_smul, smul_sub]
  abel

theorem snakePointF_sub_snakePointC :
    snakePointF - snakePointC = snakeRadius • angleDirection π := by
  rw [snakePointF, snakePointC, ← smul_sub, angleDirection_pi]
  congr 1
  ext i
  fin_cases i <;> simp [pt]

theorem snakePointA_sub_snakePointC :
    snakePointA - snakePointC = snakeRadius • ((1 + snakeE * (2 - √3)) • angleDirection π) := by
  rw [snakePointA, snakePointC, ← smul_sub, angleDirection_pi]
  congr 1
  ext i
  fin_cases i <;> simp [pt]
  ring

/-- `F` lies on the segment `AC`. -/
theorem snakePointF_mem_segment : snakePointF ∈ segment ℝ snakePointC snakePointA := by
  have hp := one_add_snakeE_mul_pos
  have hθ : 1 / (1 + snakeE * (2 - √3)) ≤ 1 := by
    rw [div_le_one hp]
    have := snakeE_pos
    have : 0 < 2 - √3 := by linarith [sqrt_three_lt]
    nlinarith
  refine ⟨1 - 1 / (1 + snakeE * (2 - √3)), 1 / (1 + snakeE * (2 - √3)), sub_nonneg.2 hθ,
    by positivity, by ring, ?_⟩
  have hF : snakePointF = snakePointC +
      (1 / (1 + snakeE * (2 - √3))) • (snakePointA - snakePointC) := by
    rw [snakePointA_sub_snakePointC, smul_comm, smul_smul (1 / (1 + snakeE * (2 - √3))),
      one_div, inv_mul_cancel₀ hp.ne', one_smul, ← snakePointF_sub_snakePointC]
    abel
  rw [hF, sub_smul, one_smul, smul_sub]
  abel

theorem snakePointE_eq : snakePointE = snakeRadius • (snakeE • angleDirection (2 * π / 3)) := by
  rw [snakePointE, angleDirection_two_pi_div_three]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> ring

theorem snakePointF_eq : snakePointF = snakeRadius • (snakeE • angleDirection (π / 2)) := by
  rw [snakePointF, angleDirection_pi_div_two]
  congr 1
  ext i
  fin_cases i <;> simp [pt]

/-- `OE ⊥ AB`. -/
theorem inner_snakePointE_sub : inner ℝ snakePointE (snakePointA - snakePointB) = 0 := by
  rw [snakePointE_eq, snakePointA_sub_snakePointB, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_angleDirection,
    show 2 * π / 3 - π / 6 = π / 2 by ring, Real.cos_pi_div_two]
  ring

/-- `OF ⊥ AC`. -/
theorem inner_snakePointF_sub : inner ℝ snakePointF (snakePointA - snakePointC) = 0 := by
  rw [snakePointF_eq, snakePointA_sub_snakePointC, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_angleDirection,
    show π / 2 - π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  ring

/-- `∠EOF = 30°`. -/
theorem angle_snakePointE_O_F :
    EuclideanGeometry.angle snakePointE 0 snakePointF = π / 6 := by
  have := snakeE_pos
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, snakePointE_eq,
    snakePointF_eq, angle_snakeRadius_smul, angle_smul_angleDirection this this] <;>
  linarith [Real.pi_pos]

/-! ### The printed lengths -/

theorem sqrt_two_gt' : (1.41421 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_two_lt' : √2 < (1.41422 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_three_gt' : (1.73205 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_three_lt' : √3 < (1.73206 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_six_gt' : (2.44948 : ℝ) < √2 * √3 := by
  rw [sqrt_two_mul_sqrt_three, Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_six_lt' : √2 * √3 < (2.44950 : ℝ) := by
  rw [sqrt_two_mul_sqrt_three, Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_six_sub_sqrt_two_pos : 0 < √6 - √2 := by
  rw [← sqrt_two_mul_sqrt_three]; linarith [sqrt_six_gt, sqrt_two_lt]

/-- `|BC| = 2√3 r`, as in the proof of Theorem 1.2 of arXiv:2004.01049. -/
theorem dist_snakePointB_snakePointC : dist snakePointB snakePointC = 2 * √3 * snakeRadius := by
  rw [dist_comm, dist_eq_norm, snakePointC_sub_snakePointB, norm_snakeRadius_smul, norm_smul,
    norm_angleDirection, Real.norm_of_nonneg (by positivity), mul_one]

theorem snakePointA_sub_snakePointE :
    snakePointA - snakePointE = snakeRadius • ((snakeE * (2 - √3)) • angleDirection (π / 6)) := by
  rw [snakePointA, snakePointE, ← smul_sub, angleDirection_pi_div_six]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

theorem snakeE_mul : snakeE * (2 - √3) = 3 * √2 - √2 * √3 - 1 := by
  sqrt_ring

/-- `|AE| = (4√3 - √6 - √2) / (√6 + √2) · r`, as in the proof of Theorem 1.2 of
arXiv:2004.01049. -/
theorem dist_snakePointA_snakePointE :
    dist snakePointA snakePointE = (4 * √3 - √6 - √2) / (√6 + √2) * snakeRadius := by
  have h23 : 0 < 2 - √3 := by linarith [sqrt_three_lt]
  rw [dist_eq_norm, snakePointA_sub_snakePointE, norm_snakeRadius_smul, norm_smul,
    norm_angleDirection, mul_one, Real.norm_of_nonneg (mul_pos snakeE_pos h23).le]
  congr 1
  rw [eq_div_iff (by positivity), ← sqrt_two_mul_sqrt_three]
  sqrt_ring

/-- `|OE| = (4√3 - √6 - √2) / (√6 - √2) · r`, as in the proof of Theorem 1.2 of
arXiv:2004.01049. -/
theorem norm_snakePointE : ‖snakePointE‖ = (4 * √3 - √6 - √2) / (√6 - √2) * snakeRadius := by
  rw [snakePointE_eq, norm_snakeRadius_smul, norm_smul, norm_angleDirection, mul_one,
    Real.norm_of_nonneg snakeE_pos.le]
  congr 1
  rw [eq_div_iff sqrt_six_sub_sqrt_two_pos.ne', ← sqrt_two_mul_sqrt_three]
  sqrt_ring

theorem snakePointE'_eq :
    snakePointE' = snakeRadius • (snakeK • angleDirection (2 * π / 3)) := by
  rw [snakePointE', angleDirection_two_pi_div_three]
  congr 1
  ext i
  fin_cases i <;> simp [pt] <;> sqrt_ring

/-- `|OE'| = r cot 15° = (√6 + √2) / (√6 - √2) · r`, as in the proof of Theorem 1.2 of
arXiv:2004.01049. -/
theorem norm_snakePointE' : ‖snakePointE'‖ = (√6 + √2) / (√6 - √2) * snakeRadius := by
  rw [snakePointE'_eq, norm_snakeRadius_smul, norm_smul, norm_angleDirection, mul_one,
    Real.norm_of_nonneg snakeK_pos.le]
  congr 1
  rw [eq_div_iff sqrt_six_sub_sqrt_two_pos.ne', ← sqrt_two_mul_sqrt_three]
  sqrt_ring

/-- `cot 15° = 2 + √3`. -/
theorem cot_pi_div_twelve : Real.cot (π / 12) = snakeK := by
  rw [Real.cot_eq_cos_div_sin]
  have hc : Real.cos (π / 12) = (√2 + √2 * √3) / 4 := by
    simpa [angleDirection, pt] using congrArg (· 0) angleDirection_pi_div_twelve
  have hs : Real.sin (π / 12) = (√2 * √3 - √2) / 4 := by
    simpa [angleDirection, pt] using congrArg (· 1) angleDirection_pi_div_twelve
  rw [hc, hs, div_eq_iff (by linarith [sqrt_six_gt, sqrt_two_lt])]
  sqrt_ring

theorem norm_snakePointE'_eq : ‖snakePointE'‖ = snakeK * snakeRadius := by
  rw [snakePointE'_eq, norm_snakeRadius_smul, norm_smul, norm_angleDirection, mul_one,
    Real.norm_of_nonneg snakeK_pos.le]

/-- `|OE| = |OF|`. -/
theorem norm_snakePointF : ‖snakePointF‖ = ‖snakePointE‖ := by
  rw [snakePointF_eq, snakePointE_eq, norm_snakeRadius_smul, norm_snakeRadius_smul, norm_smul,
    norm_smul, norm_angleDirection, norm_angleDirection]

/-- `|OE'| = |OF'| = |OS| = |OT|`. -/
theorem norm_snakePointF'_S_T :
    ‖snakePointF'‖ = ‖snakePointE'‖ ∧ ‖snakePointS‖ = ‖snakePointE'‖ ∧
      ‖snakePointT‖ = ‖snakePointE'‖ := by
  rw [norm_snakePointE'_eq, snakePointF', snakePointS, snakePointT, norm_snakeRadius_smul,
    norm_snakeRadius_smul, norm_snakeRadius_smul, norm_pt, norm_pt, norm_pt]
  have hK := snakeK_pos.le
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> exact sqrt_eq_of_eq_sq hK (by ring)

/-- The numerical values printed in the proof of Theorem 1.2 of arXiv:2004.01049:
`|AE| ≈ 0.793`, `|OE| ≈ 2.963`, `|OE'| ≈ 3.735`. -/
theorem snake_printed_bounds :
    0.793 < dist snakePointA snakePointE ∧ dist snakePointA snakePointE < 0.794 ∧
    2.963 < ‖snakePointE‖ ∧ ‖snakePointE‖ < 2.964 ∧
    3.735 < ‖snakePointE'‖ ∧ ‖snakePointE'‖ < 3.736 := by
  have h23 : 0 < 2 - √3 := by linarith [sqrt_three_lt]
  have hAE : dist snakePointA snakePointE = (3 * √2 - √2 * √3 - 1) * snakeRadius := by
    rw [dist_eq_norm, snakePointA_sub_snakePointE, norm_snakeRadius_smul, norm_smul,
      norm_angleDirection, mul_one, Real.norm_of_nonneg (mul_pos snakeE_pos h23).le, snakeE_mul]
  have hOE : ‖snakePointE‖ = snakeE * snakeRadius := by
    rw [snakePointE_eq, norm_snakeRadius_smul, norm_smul, norm_angleDirection, mul_one,
      Real.norm_of_nonneg snakeE_pos.le]
  rw [hAE, hOE, norm_snakePointE'_eq]
  simp only [snakeE, snakeK, snakeRadius]
  have := sqrt_two_gt'
  have := sqrt_two_lt'
  have := sqrt_three_gt'
  have := sqrt_three_lt'
  have := sqrt_six_gt'
  have := sqrt_six_lt'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Drawable
