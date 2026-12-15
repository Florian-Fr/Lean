module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

/-!
# Open arcs of the circle

Points of the circle `S¹ = ℝ/2πℤ` are given by real representatives; two reals are the same
point when their images in `Real.Angle` agree. The open counterclockwise arc `(a, b)_{S¹}` of
arXiv:1907.06276 is `openArc a b`: the points `a + s` (mod `2π`) with `0 < s < ℓ`, where
`ℓ = arcLength a b ∈ (0, 2π]` is the counterclockwise length from `a` to `b` (for `a = b` mod `2π`
this is the circle without `a`). Membership does not depend on the representatives of `a`, `b` and
of the point.

## Main results

* `TopComb.CircleThickening.mem_openArc_add_pi_iff`: `t ∈ (a + π, a)_{S¹}` if and only if
  `sin (t − a) < 0`.
* `TopComb.CircleThickening.mem_openArc_iff`: `(a, b)_{S¹}` is the image of the real interval
  `(a, a + arcLength a b)`.
* `TopComb.CircleThickening.mem_openArc_iff_of_lt`: for `a < b ≤ a + 2π` the arc `(a, b)_{S¹}`
  consists of the points with a representative in the real interval `(a, b)`.
-/

noncomputable section

namespace TopComb.CircleThickening

open Real

/-- The counterclockwise length `ℓ ∈ (0, 2π]` of the arc of `S¹` from `a` to `b`. -/
def arcLength (a b : ℝ) : ℝ := toIocMod two_pi_pos 0 (b - a)

/-- The open counterclockwise arc `(a, b)_{S¹}`, as a set of real representatives: the points
`a + s` (mod `2π`) with `0 < s < arcLength a b`. -/
def openArc (a b : ℝ) : Set ℝ :=
  {t | ∃ s : ℝ, 0 < s ∧ s < arcLength a b ∧ (t : Real.Angle) = (a + s : ℝ)}

theorem arcLength_of_lt {a b : ℝ} (hab : a < b) (hb : b ≤ a + 2 * π) :
    arcLength a b = b - a := by
  rw [arcLength, toIocMod_eq_iff]
  exact ⟨⟨by linarith, by linarith⟩, 0, by simp⟩

/-- The counterclockwise length from `a` to a point `b ≤ a` with `a < b + 2π` is `b − a + 2π`. -/
theorem arcLength_of_le {a b : ℝ} (hba : b ≤ a) (hb : a < b + 2 * π) :
    arcLength a b = b - a + 2 * π := by
  rw [arcLength, toIocMod_eq_iff]
  refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
  simp only [neg_smul, one_smul]
  ring

theorem arcLength_add_pi_self (a : ℝ) : arcLength (a + π) a = π := by
  rw [arcLength, toIocMod_eq_iff]
  refine ⟨⟨pi_pos, by linarith [pi_pos]⟩, -1, ?_⟩
  simp only [neg_smul, one_smul]
  ring

/-- `sin` only depends on the point of `S¹`. -/
theorem sin_eq_of_coe_eq {x y : ℝ} (h : (x : Real.Angle) = y) : sin x = sin y := by
  rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]

/-- The open half circle `(a + π, a)_{S¹}` is where `sin (· − a)` is negative. -/
theorem mem_openArc_add_pi_iff {a t : ℝ} : t ∈ openArc (a + π) a ↔ sin (t - a) < 0 := by
  rw [openArc, Set.mem_ofPred_eq, arcLength_add_pi_self]
  constructor
  · rintro ⟨s, hs0, hs, ht⟩
    have h : ((t - a : ℝ) : Real.Angle) = (s + π : ℝ) := by
      rw [Real.Angle.coe_sub, ht, ← Real.Angle.coe_sub]
      congr 1
      ring
    rw [sin_eq_of_coe_eq h, sin_add_pi]
    linarith [sin_pos_of_pos_of_lt_pi hs0 hs]
  · intro h
    set x := toIcoMod two_pi_pos 0 (t - a) with hx
    obtain ⟨hx0, hx1⟩ := toIcoMod_mem_Ico' two_pi_pos (t - a)
    have hsx : sin (t - a) = sin x := by
      have := self_sub_toIcoMod_eq_mul two_pi_pos 0 (t - a)
      rw [← hx] at this
      rw [show t - a = x + (toIcoDiv two_pi_pos 0 (t - a) : ℝ) * (2 * π) by linarith,
        sin_add_int_mul_two_pi]
    have hxπ : π < x := by
      by_contra hle
      push Not at hle
      linarith [sin_nonneg_of_nonneg_of_le_pi hx0 hle]
    refine ⟨x - π, by linarith, by linarith, ?_⟩
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨toIcoDiv two_pi_pos 0 (t - a), ?_⟩
    have := self_sub_toIcoMod_eq_mul two_pi_pos 0 (t - a)
    rw [← hx] at this
    linarith

/-- The arc `(a, b)_{S¹}` is the image of the real interval `(a, a + ℓ)`, `ℓ = arcLength a b`. -/
theorem mem_openArc_iff {a b t : ℝ} :
    t ∈ openArc a b ↔ ∃ t' ∈ Set.Ioo a (a + arcLength a b), (t : Real.Angle) = t' := by
  rw [openArc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs0, hs, ht⟩
    exact ⟨a + s, ⟨by linarith, by linarith⟩, ht⟩
  · rintro ⟨t', ⟨h1, h2⟩, ht⟩
    exact ⟨t' - a, by linarith, by linarith, by rw [ht]; congr 1; ring⟩

/-- For `a < b ≤ a + 2π`, the arc `(a, b)_{S¹}` is the image of the real interval `(a, b)`. -/
theorem mem_openArc_iff_of_lt {a b t : ℝ} (hab : a < b) (hb : b ≤ a + 2 * π) :
    t ∈ openArc a b ↔ ∃ t' ∈ Set.Ioo a b, (t : Real.Angle) = t' := by
  rw [mem_openArc_iff, arcLength_of_lt hab hb, add_sub_cancel]

end TopComb.CircleThickening
