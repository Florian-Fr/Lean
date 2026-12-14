module

public import Drawable.SnakeDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Regularity of the snake

The snake of Section 4 of arXiv:2004.01049 is a continuously differentiable loop parametrized by
arc length; off its junctions it is a line segment or a circular arc of radius at least
`r = 1.001` (Remark 4.3), and its trace is closed.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace Drawable

theorem snakeHeading_add_int_mul (t : ℝ) (k : ℤ) :
    snakeHeading (t + k * snakeHalf) = snakeHeading t - k * π := by
  have hh := snakeHalf_pos.ne'
  have h : (t + k * snakeHalf) / snakeHalf = t / snakeHalf + k := by field_simp
  rw [snakeHeading, snakeHeading, h, Int.fract_add_intCast]
  ring

theorem exists_piece {v : ℝ} (h0 : 0 ≤ v) (h1 : v < snakeHalf) :
    ∃ n < 14, v ∈ Ico (snakeT n) (snakeT (n + 1)) := by
  classical
  have hex : ∃ m, v < snakeT (m + 1) := ⟨13, h1⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, v < snakeT (n + 1) ∧ ∀ m < n, ¬ v < snakeT (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hle : n ≤ 13 := by
    by_contra h
    exact hmin 13 (by omega) h1
  refine ⟨n, by omega, ?_, hn⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, snakeT_zero]
    exact h0
  · have := hmin (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    exact not_lt.1 this

theorem abs_snakeCurvature_le {n : ℕ} (hn : n < 14) : |snakeCurvature n| ≤ 1 := by
  have hK : 1 ≤ snakeK := by unfold snakeK; linarith [Real.sqrt_nonneg 3]
  interval_cases n <;> simp only [snakeCurvature] <;> try norm_num
  rw [abs_div, abs_neg, abs_one, abs_of_pos snakeK_pos, div_le_one snakeK_pos]
  exact hK

/-- Off the junctions, the heading of the unit snake is affine near each parameter, with slope of
absolute value at most `1`. -/
theorem snakeHeading_locally_affine {u : ℝ}
    (hu : ∀ n < 14, ∀ k : ℤ, u ≠ snakeT n + k * snakeHalf) :
    ∃ ε > 0, ∃ a κ : ℝ, |κ| ≤ 1 ∧ ∀ w ∈ Ioo (u - ε) (u + ε), snakeHeading w = a + κ * w := by
  have hh := snakeHalf_pos
  set k := ⌊u / snakeHalf⌋ with hk
  have hk1 : (k : ℝ) * snakeHalf ≤ u := by
    have := Int.floor_le (u / snakeHalf)
    rwa [le_div_iff₀ hh] at this
  have hk2 : u < ((k : ℝ) + 1) * snakeHalf := by
    have := Int.lt_floor_add_one (u / snakeHalf)
    rwa [div_lt_iff₀ hh] at this
  obtain ⟨n, hn, hvn⟩ := exists_piece (v := u - k * snakeHalf) (by linarith) (by linarith)
  have hne : snakeT n < u - k * snakeHalf :=
    lt_of_le_of_ne hvn.1 fun h => hu n hn k (by linarith)
  refine ⟨min (u - k * snakeHalf - snakeT n) (snakeT (n + 1) - (u - k * snakeHalf)),
    lt_min (by linarith) (by linarith [hvn.2]),
    snakeTurn n - snakeCurvature n * (k * snakeHalf + snakeT n) - k * π, snakeCurvature n,
    abs_snakeCurvature_le hn, fun w hw => ?_⟩
  have hm1 := min_le_left (u - k * snakeHalf - snakeT n) (snakeT (n + 1) - (u - k * snakeHalf))
  have hm2 := min_le_right (u - k * snakeHalf - snakeT n) (snakeT (n + 1) - (u - k * snakeHalf))
  have hw1 : w - k * snakeHalf ∈ Icc (snakeT n) (snakeT (n + 1)) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have := snakeHeading_add_int_mul (w - k * snakeHalf) k
  rw [sub_add_cancel, snakeHeading_piece hn hw1] at this
  rw [this]
  ring

/-- The junctions of the snake. -/
def snakeJunctions : Set ℝ :=
  ⋃ n ∈ Finset.range 14, range fun k : ℤ => snakeRadius * (snakeT n + k * snakeHalf)

theorem finite_int_affine (c d a b : ℝ) (hd : 0 < d) :
    {k : ℤ | c + k * d ∈ Icc a b}.Finite := by
  refine (Set.finite_Icc ⌊(a - c) / d⌋ ⌈(b - c) / d⌉).subset fun k hk => ?_
  obtain ⟨h1, h2⟩ := hk
  constructor
  · have : (a - c) / d ≤ k := by rw [div_le_iff₀ hd]; linarith
    exact Int.cast_le.1 ((Int.floor_le _).trans this)
  · have : (k : ℝ) ≤ (b - c) / d := by rw [le_div_iff₀ hd]; linarith
    exact Int.cast_le.1 (this.trans (Int.le_ceil _))

theorem snakeJunctions_finite (a b : ℝ) : (snakeJunctions ∩ Icc a b).Finite := by
  have hr := snakeRadius_pos
  have hh := snakeHalf_pos
  refine (Set.Finite.biUnion (Finset.range 14).finite_toSet fun n _ =>
    ((finite_int_affine (snakeT n) snakeHalf (a / snakeRadius) (b / snakeRadius) hh).image
      fun k : ℤ => snakeRadius * (snakeT n + k * snakeHalf))).subset ?_
  rintro t ⟨ht, hab⟩
  simp only [snakeJunctions, mem_iUnion, mem_range] at ht
  obtain ⟨n, hn, k, rfl⟩ := ht
  refine mem_biUnion hn ⟨k, ⟨?_, ?_⟩, rfl⟩
  · rw [div_le_iff₀ hr]; linarith [hab.1]
  · rw [le_div_iff₀ hr]; linarith [hab.2]

/-- Off the junctions, the heading of the snake is affine near each parameter. -/
theorem deriv_snake_locally {s : ℝ} (hs : s ∉ snakeJunctions) :
    ∃ ε > 0, ∃ a κ : ℝ, |κ| ≤ 1 ∧
      ∀ w ∈ Ioo (s - ε) (s + ε), deriv snake w = angleDirection (a + κ * (w / snakeRadius)) := by
  have hr := snakeRadius_pos
  have hu : ∀ n < 14, ∀ k : ℤ, s / snakeRadius ≠ snakeT n + k * snakeHalf := by
    intro n hn k h
    apply hs
    simp only [snakeJunctions, mem_iUnion, mem_range]
    exact ⟨n, Finset.mem_range.2 hn, k, by rw [← h]; field_simp⟩
  obtain ⟨ε, hε, a, κ, hκ, haff⟩ := snakeHeading_locally_affine hu
  refine ⟨snakeRadius * ε, by positivity, a, κ, hκ, fun w hw => ?_⟩
  rw [deriv_snake, haff]
  constructor
  · rw [lt_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']; linarith [hw.1]
  · rw [div_lt_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']; linarith [hw.2]

theorem perp_angleDirection (θ : ℝ) : perp (angleDirection θ) = angleDirection (θ + π / 2) := by
  ext i
  fin_cases i <;> simp [perp, angleDirection, pt, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]

theorem contDiff_angleDirection : ContDiff ℝ ⊤ angleDirection := by
  rw [funext angleDirection_eq_smul]
  fun_prop

/-- Remark 4.3 of arXiv:2004.01049: off its junctions the snake is a line segment or a circular
arc of radius at least `r = 1.001`, so its curvature is locally constant of absolute value at
most `1 / r`. -/
theorem snake_isPiecewiseArcsAndSegments : IsPiecewiseArcsAndSegments snake snakeRadius := by
  have hr := snakeRadius_pos
  refine ⟨snakeJunctions, snakeJunctions_finite, fun s hs => ?_⟩
  obtain ⟨ε, hε, a, κ, hκ, hd⟩ := deriv_snake_locally hs
  have hI : IsOpen (Ioo (s - ε) (s + ε)) := isOpen_Ioo
  have hsI : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  set G : ℝ → P := fun w => angleDirection (a + κ * (w / snakeRadius)) with hGdef
  have hG : ∀ w, HasDerivAt G
      ((κ / snakeRadius) • angleDirection (a + κ * (w / snakeRadius) + π / 2)) w := by
    intro w
    have hlin : HasDerivAt (fun w : ℝ => a + κ * (w / snakeRadius)) (κ / snakeRadius) w := by
      have := ((hasDerivAt_id w).div_const snakeRadius).const_mul κ
      simpa [div_eq_mul_inv] using this.const_add a
    exact (hasDerivAt_angleDirection _).scomp w hlin
  have hGs : ContDiff ℝ ⊤ G := contDiff_angleDirection.comp (by fun_prop)
  have hcurv : ∀ w ∈ Ioo (s - ε) (s + ε), curv snake w = κ / snakeRadius := by
    intro w hw
    have hev : deriv snake =ᶠ[𝓝 w] G := eventuallyEq_of_mem (hI.mem_nhds hw) hd
    rw [curv, nrm, hev.deriv_eq, (hG w).deriv, hd w hw, perp_angleDirection,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_angleDirection]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ContDiffOn ℝ (1 + 1) snake (Ioo (s - ε) (s + ε)) :=
      (contDiffOn_succ_iff_deriv_of_isOpen hI).2
        ⟨fun w _ => (hasDerivAt_snake w).differentiableAt.differentiableWithinAt,
          by simp, (hGs.of_le le_top).contDiffOn.congr hd⟩
    exact h2.contDiffAt (hI.mem_nhds hsI)
  · filter_upwards [hI.mem_nhds hsI] with w hw
    rw [hcurv w hw, hcurv s hsI]
  · rw [hcurv s hsI, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hκ hr.le

/-- The trace of the snake is compact. -/
theorem isCompact_range_snake : IsCompact (range snake) := by
  rw [← snake_periodic.image_Icc snakePeriod_pos 0]
  exact isCompact_Icc.image continuous_snake

/-- The trace of the snake is closed. -/
theorem isClosed_range_snake : IsClosed (range snake) := isCompact_range_snake.isClosed

end Drawable
