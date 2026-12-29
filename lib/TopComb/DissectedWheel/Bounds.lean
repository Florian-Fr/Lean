module

public import TopComb.DissectedWheel.Continuity

/-!
# Control on the faces of the parameter simplex

The base of the triangle is fixed across the two half-planes. A large
height puts the entire support in that half-plane inside the triangle.
At an extreme slope the corresponding outer cell lies, on the support,
in a strip of small measure.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {μ : Measure Plane} [IsFiniteMeasure μ] {d t w s h a B A : ℝ}

/-- Horizontal and vertical bounds in one half-plane. -/
def Bounds (μ : Measure Plane) (t d B : ℝ) :=
  ∀ p ∈ μ.support, |p 0| < B ∧ y t d p < B

/-- Inclination of the third ray, clipped on each of the two outer faces. -/
def slope (A : ℝ) (x : Fin 3 → ℝ) := A * max (-1) (min 1 (2 * (x 2 - x 1)))

theorem slope_bound (hA : 0 < A) (x : Fin 3 → ℝ) : |slope A x| ≤ A := by
  rw [slope, abs_mul, abs_of_pos hA]
  exact mul_le_of_le_one_right hA.le (abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

theorem wide (hb : Bounds μ t d B) (hB : 0 < B) (hA : 0 < A)
    (hw : 10 * (1+A) * B ≤ w) (ha : |a| ≤ A) (hh : 2 * B ≤ h) (hs : |s| = 1) :
    μ.real (outer t d w a h s) = 0 := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hh' : 0 < h := by linarith
  suffices μ.real (outer t d w a h s) ≤ μ.real ∅ by
    simpa using le_antisymm (by simpa using this) (measureReal_nonneg
      (μ := μ) (s := outer t d w a h s))
  apply mass_le_support
  rintro p hp ⟨hy, _, he⟩
  obtain ⟨h₁, h₂⟩ := hb p hp
  have hn : s * q t d a p ≤ B + A * B := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, hs, one_mul, q]
    refine (abs_sub _ _).trans (add_le_add h₁.le ?_)
    rw [abs_mul, abs_of_nonneg hy]
    exact mul_le_mul ha h₂.le hy hA.le
  change 0 ≤ w * (y t d p - h) + h * s * q t d a p at he
  have hx : 2 * (s * q t d a p) ≤ w := by nlinarith [mul_pos hA hB]
  exfalso
  linarith [mul_le_mul_of_nonneg_left hx hh'.le,
    mul_lt_mul_of_pos_left (show 2 * y t d p < h by linarith) hw']

theorem thin (hb : Bounds μ t d B) (hA : 0 < A) {e : ℝ}
    (ha : s * a = A) (hs : |s| = 1) (he : B ≤ A * e) :
    μ.real (outer t d w a h s) ≤ μ.real {p | 0 ≤ y t d p ∧ y t d p ≤ e} := by
  apply mass_le_support
  rintro p hp ⟨hy, hq, _⟩
  have hu : s * p 0 < B := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul, hs, one_mul]
    exact (hb p hp).1
  unfold q at hq
  refine ⟨hy, le_of_mul_le_mul_left ?_ hA⟩
  rw [← ha] at he ⊢
  linarith

omit [IsFiniteMeasure μ] in
theorem flat (hμ : μ ≪ volume) (hd : d ≠ 0) (hw : 0 < w) (t a : ℝ) :
    μ.real (core t d w a 0) = 0 := by
  rw [measureReal_def, measure_mono_null _ (y_null hμ t 0 hd), ENNReal.toReal_zero]
  rintro p ⟨hy, he, _⟩
  change y t d p = 0
  simp only [wall, sub_zero, zero_mul, add_zero] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he hw) hy

/-- A slope large enough to make either exterior mass smaller than b. -/
theorem small_angles (hμ : μ ≪ volume) (hd : d ≠ 0) (hb : Bounds μ t d B)
    (hB : 0 < B) {b : ℝ} (hb' : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ a s : ℝ, s * a = A → |s| = 1 →
      ∀ w h, μ.real (outer t d w a h s) < b := by
  obtain ⟨e, he, hl⟩ := strip hμ hd t hb'
  refine ⟨B / e, div_pos hB he, fun a s ha hs w h => ?_⟩
  exact (thin hb (div_pos hB he) ha hs (le_of_eq (div_mul_cancel₀ B he.ne').symm)).trans_lt hl

end TopComb.DissectedWheel
