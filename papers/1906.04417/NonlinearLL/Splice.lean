module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic

@[expose] public section

/-!
# The moving transition window

The scalar construction in Section 4 of Frick–Superdock, arXiv:1906.04417.
The centre `(1 + w) - t * (1 + 2*w)` puts the entire transition window outside
`[0,1]` at both path endpoints. The unshifted centre `1-t` in the paper does
not have this property.

These formulas define representatives on all of `ℝ`. Their endpoint identities
hold on `[0,1]`; the bundled planner separately returns the given representatives
at times zero and one, so its endpoint identities are literal equalities.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NonlinearLL

/-- A smooth increasing transition from zero on `(-∞,-1]` to one on `[1,∞)`. -/
def transition (x : ℝ) : ℝ := Real.smoothTransition ((x + 1) / 2)

theorem transition_nonneg (x : ℝ) : 0 ≤ transition x :=
  Real.smoothTransition.nonneg _

theorem transition_le_one (x : ℝ) : transition x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem transition_zero {x : ℝ} (hx : x ≤ -1) : transition x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem transition_one {x : ℝ} (hx : 1 ≤ x) : transition x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem transition_monotone : Monotone transition := by
  intro x y hxy
  apply Real.smoothTransition.monotone
  linarith

theorem transition_contDiff : ContDiff ℝ ∞ transition := by
  unfold transition
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

theorem transition_continuous : Continuous transition := transition_contDiff.continuous

/-- The centre of the transition window; at times zero and one it lies outside `[0,1]`. -/
def windowCenter (w t : ℝ) : ℝ := (1 + w) - t * (1 + 2 * w)

/-- The coefficient of the second function in the moving convex combination. -/
def windowWeight (w t x : ℝ) : ℝ := transition ((x - windowCenter w t) / w)

theorem windowWeight_nonneg (w t x : ℝ) : 0 ≤ windowWeight w t x :=
  transition_nonneg _

theorem windowWeight_le_one (w t x : ℝ) : windowWeight w t x ≤ 1 :=
  transition_le_one _

theorem windowWeight_zero {w t x : ℝ} (hw : 0 < w)
    (hx : x ≤ windowCenter w t - w) : windowWeight w t x = 0 := by
  apply transition_zero
  rw [div_le_iff₀ hw]
  linarith

theorem windowWeight_one {w t x : ℝ} (hw : 0 < w)
    (hx : windowCenter w t + w ≤ x) : windowWeight w t x = 1 := by
  apply transition_one
  rw [le_div_iff₀ hw]
  linarith

theorem windowWeight_start {w x : ℝ} (hw : 0 < w) (hx : x ≤ 1) :
    windowWeight w 0 x = 0 := by
  apply windowWeight_zero hw
  simpa [windowCenter] using hx

theorem windowWeight_finish {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    windowWeight w 1 x = 1 := by
  apply windowWeight_one hw
  dsimp [windowCenter]
  linarith

theorem windowWeight_monotone {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Monotone (windowWeight w t) := by
  intro x y hxy
  exact transition_monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hw.le)

theorem windowWeight_contDiff (w t : ℝ) : ContDiff ℝ ∞ (windowWeight w t) := by
  unfold windowWeight
  exact transition_contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)

/-- The smooth convex splice, before choosing representatives at the time endpoints. -/
def splice (w : ℝ) (g₀ g₁ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - windowWeight w t x) * g₀ x + windowWeight w t x * g₁ x

theorem splice_start {w : ℝ} (hw : 0 < w) (g₀ g₁ : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 1) : splice w g₀ g₁ 0 x = g₀ x := by
  simp [splice, windowWeight_start hw hx]

theorem splice_finish {w : ℝ} (hw : 0 < w) (g₀ g₁ : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) : splice w g₀ g₁ 1 x = g₁ x := by
  simp [splice, windowWeight_finish hw hx]

theorem splice_left {w t x : ℝ} (hw : 0 < w) (g₀ g₁ : ℝ → ℝ)
    (hx : x ≤ windowCenter w t - w) : splice w g₀ g₁ t x = g₀ x := by
  simp [splice, windowWeight_zero hw hx]

theorem splice_right {w t x : ℝ} (hw : 0 < w) (g₀ g₁ : ℝ → ℝ)
    (hx : windowCenter w t + w ≤ x) : splice w g₀ g₁ t x = g₁ x := by
  simp [splice, windowWeight_one hw hx]

theorem left_le_splice (w : ℝ) (g₀ g₁ : ℝ → ℝ) (t x : ℝ)
    (h : g₀ x ≤ g₁ x) : g₀ x ≤ splice w g₀ g₁ t x := by
  have := mul_nonneg (windowWeight_nonneg w t x) (sub_nonneg.mpr h)
  dsimp [splice]
  nlinarith

theorem splice_le_right (w : ℝ) (g₀ g₁ : ℝ → ℝ) (t x : ℝ)
    (h : g₀ x ≤ g₁ x) : splice w g₀ g₁ t x ≤ g₁ x := by
  have := mul_nonneg (sub_nonneg.mpr (windowWeight_le_one w t x)) (sub_nonneg.mpr h)
  dsimp [splice]
  nlinarith

/-- Monotonicity uses the order of the endpoints as well as their individual monotonicity. -/
theorem splice_monotoneOn {w : ℝ} (hw : 0 < w) {g₀ g₁ : ℝ → ℝ} {s : Set ℝ}
    (h₀ : MonotoneOn g₀ s) (h₁ : MonotoneOn g₁ s)
    (h : ∀ x ∈ s, g₀ x ≤ g₁ x) (t : ℝ) : MonotoneOn (splice w g₀ g₁ t) s := by
  intro x hx y hy hxy
  have A := mul_nonneg (sub_nonneg.mpr (windowWeight_le_one w t y))
    (sub_nonneg.mpr (h₀ hx hy hxy))
  have B := mul_nonneg (windowWeight_nonneg w t y) (sub_nonneg.mpr (h₁ hx hy hxy))
  have C := mul_nonneg (sub_nonneg.mpr (windowWeight_monotone hw t hxy))
    (sub_nonneg.mpr (h x hx))
  dsimp [splice]
  nlinarith

theorem splice_contDiffOn (w t : ℝ) {g₀ g₁ : ℝ → ℝ} {s : Set ℝ}
    (h₀ : ContDiffOn ℝ ∞ g₀ s) (h₁ : ContDiffOn ℝ ∞ g₁ s) :
    ContDiffOn ℝ ∞ (splice w g₀ g₁ t) s :=
  ((contDiffOn_const.sub (windowWeight_contDiff w t).contDiffOn).mul h₀).add
    ((windowWeight_contDiff w t).contDiffOn.mul h₁)

/-- The transition window has length exactly `2*w`, independently of the time. -/
theorem window_length (w t : ℝ) :
    (windowCenter w t + w) - (windowCenter w t - w) = 2 * w := by ring

end NonlinearLL
