module

public import TopComb.FlatStrips.Strip

/-!
# Parallel lines in spaces of negative curvature

In a CAT(0) space whose curvature is at most `κ < 0` near every point, two lines `γ` and `σ` for
which the distance of `γ t` and `σ t` is bounded coincide (`exists_eq_of_bounded`). Otherwise the
two lines bound a flat strip, and small triangles in this strip do not satisfy the comparison with
the plane of curvature `κ`.

This is the second part of Theorem 9.2.29 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthSpaces TopComb.SplittingTheorem

namespace TopComb.FlatStrips

/-- A right triangle with legs `3 y` and `4 y` in the hyperbolic plane has a hypotenuse longer than
`5 y`. -/
theorem cosh_five_mul_lt {y : ℝ} (hy : 0 < y) :
    Real.cosh (5 * y) < Real.cosh (3 * y) * Real.cosh (4 * y) := by
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  have hc : 0 < Real.cosh y := Real.cosh_pos y
  have h1 := Real.cosh_sq y
  have h2 : Real.cosh (2 * y) = 1 + 2 * Real.sinh y ^ 2 := by
    rw [Real.cosh_two_mul, h1]
    ring
  have h3 : Real.cosh (3 * y) = Real.cosh y * (1 + 4 * Real.sinh y ^ 2) := by
    rw [Real.cosh_three_mul]
    linear_combination 4 * Real.cosh y * h1
  have h4 : Real.cosh (4 * y) = 1 + 8 * Real.sinh y ^ 2 + 8 * Real.sinh y ^ 4 := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cosh_two_mul, Real.sinh_sq, h2]
    ring
  have h5 : Real.cosh (5 * y) =
      Real.cosh y * (1 + 12 * Real.sinh y ^ 2 + 16 * Real.sinh y ^ 4) := by
    rw [show 5 * y = 3 * y + 2 * y by ring, Real.cosh_add, h3, h2, Real.sinh_three_mul,
      Real.sinh_two_mul]
    ring
  rw [h3, h4, h5]
  have : 0 < Real.cosh y * (24 * Real.sinh y ^ 4 + 32 * Real.sinh y ^ 6) := by positivity
  linear_combination this

/-- **Parallel lines in spaces of negative curvature coincide** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 9.2.29): let `X` be a CAT(0) space in which the triangle
comparison with the plane of curvature `κ < 0` holds near every point, and let `γ` and `σ` be lines
such that the distance of `γ t` and `σ t` is bounded. Then `γ t = σ (t + a)` for some `a` and all
`t`. -/
theorem exists_eq_of_bounded {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {κ : ℝ} (hκ : κ < 0)
    [CurvatureLE κ X] {γ σ : ℝ → X} (hγ : Isometry γ) (hσ : Isometry σ)
    (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) : ∃ a, ∀ t, γ t = σ (t + a) := by
  obtain ⟨w, hw, a, Φ, hΦ, -, h0, h1⟩ := exists_flatStrip hγ hσ h
  rcases hw.eq_or_lt with rfl | hw'
  · exact ⟨a, fun t => (h0 t).symm.trans (h1 t)⟩
  exfalso
  obtain ⟨ε, hε, hU⟩ := CurvatureLE.exists_ball (κ := κ) (γ 0)
  set r := min (w / 4) (ε / 5)
  have hr : 0 < r := by positivity
  have hrw : 4 * r ≤ w := by linarith [min_le_left (w / 4) (ε / 5)]
  have hrε : 5 * r ≤ ε := by linarith [min_le_right (w / 4) (ε / 5)]
  -- The triangle with a side on `γ` and the opposite vertex in the strip.
  let z : X := Φ (WithLp.toLp 2 (0, ⟨4 * r, by positivity, hrw⟩))
  have hz (s : ℝ) : dist z (γ s) ^ 2 = s ^ 2 + (4 * r) ^ 2 := by
    rw [← h0, hΦ.dist_eq, prod_dist_sq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    change (0 - s) ^ 2 + (4 * r - 0) ^ 2 = _
    ring
  have hzx : dist z (γ (-(3 * r))) = 5 * r :=
    (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by rw [hz]; ring)
  have hzy : dist z (γ (3 * r)) = 5 * r :=
    (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by rw [hz]; ring)
  have hzm : dist z (γ 0) = 4 * r :=
    (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by rw [hz]; ring)
  have hxm : dist (γ (-(3 * r))) (γ 0) = 3 * r := by
    rw [hγ.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
  have hmy : dist (γ 0) (γ (3 * r)) = 3 * r := by
    rw [hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
  have hxy : dist (γ (-(3 * r))) (γ (3 * r)) = 3 * r + 3 * r := by
    rw [hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring
  have key := hU.dist_le (x := γ (-(3 * r))) (y := γ (3 * r)) (z := z) (m := γ 0)
    (by rw [mem_ball, hxm]; linarith) (by rw [mem_ball, dist_comm, hmy]; linarith)
    (by rw [mem_ball, hzm]; linarith) (by rw [hxm, hmy, hxy]) (by
      rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
      positivity)
  rw [hzx, hzy, hzm, hxm, hmy] at key
  have ht : IsModelTriangle κ (5 * r) (3 * r + 3 * r) (5 * r) :=
    .of_nonpos hκ.le (by linarith) (by linarith) (by linarith)
  have h2 := ht.stewart_cs (by positivity) (by positivity)
  set d := cevianDist κ (5 * r) (5 * r) (3 * r) (3 * r)
  have h3 := hav_le_hav (κ := κ) (by positivity) key (by
    rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    exact Real.pi_pos.le)
  have h4 : curvatureCosine κ (4 * r) ≤ curvatureCosine κ d := by
    have e1 := mul_hav κ (4 * r)
    have e2 := mul_hav κ d
    linarith [mul_le_mul_of_nonpos_left h3 hκ.le]
  have h5 : 0 < curvatureSine κ (3 * r) := sn_pos (by positivity) (by
    rw [Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]
    exact Real.pi_pos)
  have h6 : curvatureCosine κ (3 * r) * curvatureCosine κ d = curvatureCosine κ (5 * r) := by
    rw [sn_add] at h2
    refine mul_left_cancel₀ (mul_pos two_pos h5).ne' ?_
    linear_combination h2
  have hs : 0 < √(-κ) * r := mul_pos (Real.sqrt_pos.2 (neg_pos.2 hκ)) hr
  have h7 := cosh_five_mul_lt hs
  rw [curvatureCosine_of_neg hκ] at h4
  rw [curvatureCosine_of_neg hκ, curvatureCosine_of_neg hκ (5 * r)] at h6
  rw [show 5 * (√(-κ) * r) = √(-κ) * (5 * r) by ring, ← h6,
    show 3 * (√(-κ) * r) = √(-κ) * (3 * r) by ring,
    show 4 * (√(-κ) * r) = √(-κ) * (4 * r) by ring] at h7
  exact absurd (lt_of_mul_lt_mul_left h7 (Real.cosh_pos _).le) (not_lt.2 h4)

end TopComb.FlatStrips
