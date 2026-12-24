module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Plane coordinates on the orbit space of a tangent disk bundle

The orbit of a vector `(b, w)` of length `r ≤ 1`, tangent to `Sⁿ` at `(a, x)`, is determined by `a`,
`r` and `b`. For `β = |x|`, so that `a² + β² = 1`, the functions `σ = λ(a) (3/2 + r² - e(β)²)` and
`τ = 2 r e(β)`, with `λ(a)` the value `-(5/4) a` cut off at `±1` and `e(β) = β / max(β, 3/5)`, are
coordinates in the plane: the pairs `(a, r)` correspond to the points with `0 ≤ τ ≤ 2` and
`|σ| ≤ 5/2 - τ²/4`. Near the poles `a = ±1` they are, up to a translation and a sign,
`(|y|² - |x|², 2 |x| |y|)` for a pair of vectors `x`, `y`; this makes them compatible with the
identifications of the plumbing of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), pp. 267–269.
-/

@[expose] public section

noncomputable section

namespace TopComb

namespace PlumbingPlane

/-- The value `-(5/4) a`, cut off at `±1`. -/
def slope (a : ℝ) : ℝ := max (-1) (min 1 (-(5 / 4) * a))

/-- The function `β / max(β, 3/5)`. -/
def fraction (β : ℝ) : ℝ := β / max β (3 / 5)

/-- The coordinate `σ = λ(a) (3/2 + r² - e(β)²)`. -/
def sig (a β r : ℝ) : ℝ := slope a * (3 / 2 + r ^ 2 - fraction β ^ 2)

/-- The coordinate `τ = 2 r e(β)`. -/
def tau (β r : ℝ) : ℝ := 2 * r * fraction β

variable {a β r a' β' r' : ℝ}

theorem max_pos (β : ℝ) : 0 < max β (3 / 5) := lt_max_of_lt_right (by norm_num)

theorem fraction_nonneg (h₀ : 0 ≤ β) : 0 ≤ fraction β := div_nonneg h₀ (max_pos β).le

theorem fraction_mul (β : ℝ) : fraction β * max β (3 / 5) = β :=
  div_mul_cancel₀ _ (max_pos β).ne'

/-- The three parts of the sphere: the middle part `|a| ≤ 4/5` and the two polar caps. -/
theorem cases (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) :
    (-(4 / 5) < a ∧ a < 4 / 5 ∧ slope a = -(5 / 4) * a ∧ fraction β = 1) ∨
      (a ≤ -(4 / 5) ∧ slope a = 1 ∧ fraction β = 5 / 3 * β ∧ β ≤ 3 / 5) ∨
      (4 / 5 ≤ a ∧ slope a = -1 ∧ fraction β = 5 / 3 * β ∧ β ≤ 3 / 5) := by
  have hf (hβ : β ≤ 3 / 5) : fraction β = 5 / 3 * β := by
    rw [fraction, max_eq_right hβ]
    ring
  rcases le_or_gt a (-(4 / 5)) with h₁ | h₁
  · have hβ : β ≤ 3 / 5 := by nlinarith
    refine .inr (.inl ⟨h₁, ?_, hf hβ, hβ⟩)
    rw [slope, min_eq_left (by linarith), max_eq_right (by norm_num)]
  rcases le_or_gt (4 / 5) a with h₂ | h₂
  · have hβ : β ≤ 3 / 5 := by nlinarith
    refine .inr (.inr ⟨h₂, ?_, hf hβ, hβ⟩)
    rw [slope, min_eq_right (by linarith), max_eq_left (by linarith)]
  · have hβ : 3 / 5 ≤ β := by nlinarith
    refine .inl ⟨h₁, h₂, ?_, ?_⟩
    · rw [slope, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [fraction, max_eq_left hβ, div_self (by linarith)]

theorem fraction_le_one (β : ℝ) : fraction β ≤ 1 := (div_le_one (max_pos β)).2 (le_max_left _ _)

theorem tau_sq (β r : ℝ) : tau β r ^ 2 = 4 * (r ^ 2 * fraction β ^ 2) := by
  rw [tau]
  ring

theorem tau_nonneg (h₀ : 0 ≤ β) (hr : 0 ≤ r) : 0 ≤ tau β r :=
  mul_nonneg (by linarith) (fraction_nonneg h₀)

theorem tau_sq_le (h₀ : 0 ≤ β) (hr : 0 ≤ r) (hr₁ : r ≤ 1) : tau β r ^ 2 ≤ 4 := by
  rw [tau_sq]
  have h₁ := pow_le_one₀ hr hr₁ (n := 2)
  have h₂ := pow_le_one₀ (fraction_nonneg h₀) (fraction_le_one β) (n := 2)
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sq_nonneg (fraction β))]

/-- **The value of `τ` is `2` over the unit vectors in the middle part.** -/
theorem tau_sq_eq_iff (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    tau β r ^ 2 = 4 ↔ r = 1 ∧ -(4 / 5) ≤ a ∧ a ≤ 4 / 5 := by
  rw [tau_sq]
  constructor
  · intro h₁
    have h₂ := pow_le_one₀ hr hr₁ (n := 2)
    have h₃ := pow_le_one₀ (fraction_nonneg h₀) (fraction_le_one β) (n := 2)
    have h₄ : r ^ 2 = 1 := by nlinarith [sq_nonneg r, sq_nonneg (fraction β)]
    have h₅ : fraction β ^ 2 = 1 := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    rcases cases h h₀ with ⟨h₆, h₇, -⟩ | ⟨h₆, -, h₇, h₈⟩ | ⟨h₆, -, h₇, h₈⟩
    · exact ⟨h₆.le, h₇.le⟩
    all_goals
      rw [h₇] at h₅
      constructor <;> nlinarith
  · rintro ⟨rfl, h₁, h₂⟩
    have h₃ : 3 / 5 ≤ β := by nlinarith
    rw [fraction, max_eq_left h₃, div_self (by linarith)]
    norm_num

theorem sig_neg (a β r : ℝ) : sig (-a) β r = -sig a β r := by
  have : slope (-a) = -slope a := by
    simp only [slope, max_def, min_def]
    split_ifs <;> linarith
  rw [sig, this, sig, neg_mul]

/-- **The upper polar cap in the coordinates.** -/
theorem half_add_le_sig_iff (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) :
    1 / 2 + tau β r ^ 2 / 4 ≤ sig a β r ↔ a ≤ -(4 / 5) := by
  rw [tau_sq, sig]
  rcases cases h h₀ with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · rw [h₃, h₄]
    refine iff_of_false (fun h₅ => ?_) (by linarith)
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ 1 + 5 / 4 * a)]
  · refine iff_of_true ?_ h₁
    have := fraction_le_one β
    have := fraction_nonneg h₀
    rw [h₂]
    nlinarith [mul_nonneg (sq_nonneg r) (by nlinarith : (0 : ℝ) ≤ 1 - fraction β ^ 2)]
  · refine iff_of_false (fun h₅ => ?_) (by linarith)
    have := fraction_le_one β
    have := fraction_nonneg h₀
    rw [h₂] at h₅
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (fraction β)), sq_nonneg r]

/-- **The bound `σ ≤ 5/2 - τ²/4`**, with equality over the unit vectors in the upper polar cap. -/
theorem sig_le (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    sig a β r ≤ 5 / 2 - tau β r ^ 2 / 4 ∧
      (sig a β r = 5 / 2 - tau β r ^ 2 / 4 ↔ r = 1 ∧ a ≤ -(4 / 5)) := by
  have hr₂ := pow_le_one₀ hr hr₁ (n := 2)
  have h₁ := pow_le_one₀ (fraction_nonneg h₀) (fraction_le_one β) (n := 2)
  by_cases h₂ : a ≤ -(4 / 5)
  · have h₃ : slope a = 1 := by
      rcases cases h h₀ with h₃ | h₃ | h₃
      · linarith
      · exact h₃.2.1
      · linarith
    have h₄ : 5 / 2 - tau β r ^ 2 / 4 - sig a β r = (1 - r ^ 2) * (1 + fraction β ^ 2) := by
      rw [tau_sq, sig, h₃]
      ring
    have h₅ : 0 < 1 + fraction β ^ 2 := by positivity
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hr₂) h₅.le], ?_⟩
    rw [and_iff_left h₂, eq_comm, ← sub_eq_zero, h₄, mul_eq_zero, or_iff_left h₅.ne', sub_eq_zero]
    exact ⟨fun h => by nlinarith, fun h => by rw [h]; norm_num⟩
  · have h₃ := lt_of_not_ge fun h₃ => h₂ ((half_add_le_sig_iff (r := r) h h₀).1 h₃)
    have h₄ := tau_sq_le h₀ hr hr₁
    exact ⟨by linarith, iff_of_false (by linarith) fun h => h₂ h.2⟩

theorem injective_of_le (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) (hr : 0 ≤ r)
    (h' : a' ^ 2 + β' ^ 2 = 1) (h₀' : 0 ≤ β') (hr' : 0 ≤ r')
    (hσ : sig a β r = sig a' β' r') (hτ : tau β r = tau β' r') (ha : a ≤ -(4 / 5)) :
    a = a' ∧ r = r' := by
  have ha' := (half_add_le_sig_iff h' h₀').1 (hσ ▸ hτ ▸ (half_add_le_sig_iff (r := r) h h₀).2 ha)
  have cap {a β : ℝ} (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) (ha : a ≤ -(4 / 5)) :
      slope a = 1 ∧ fraction β = 5 / 3 * β := by
    rcases cases h h₀ with h₁ | ⟨-, h₂, h₃, -⟩ | h₁
    · linarith
    · exact ⟨h₂, h₃⟩
    · linarith
  obtain ⟨h₂, h₃⟩ := cap h h₀ ha
  obtain ⟨h₂', h₃'⟩ := cap h' h₀' ha'
  rw [sig, sig, h₂, h₂'] at hσ
  have hτ' : r ^ 2 * fraction β ^ 2 = r' ^ 2 * fraction β' ^ 2 := by
    have := congrArg (· ^ 2) hτ
    simp only [tau_sq] at this
    linarith
  have h₄ : (r ^ 2 - r' ^ 2) * (r ^ 2 + fraction β' ^ 2) = 0 := by
    linear_combination r ^ 2 * hσ + hτ'
  have h₅ : r ^ 2 = r' ^ 2 := by
    rcases mul_eq_zero.1 h₄ with h₅ | h₅
    · linarith
    · have h₆ := sq_nonneg r
      have h₇ := sq_nonneg (fraction β')
      have h₈ := sq_nonneg r'
      have h₉ := sq_nonneg (fraction β)
      linarith
  have h₆ : β ^ 2 = β' ^ 2 := by
    rw [h₃, h₃'] at hσ
    linarith
  have h₇ : (-a) ^ 2 = (-a') ^ 2 := by
    rw [neg_sq, neg_sq]
    linarith
  exact ⟨neg_injective ((pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h₇),
    (pow_left_inj₀ hr hr' two_ne_zero).1 h₅⟩

/-- **`a` and `r` are determined by `σ` and `τ`.** -/
theorem injective (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β) (hr : 0 ≤ r)
    (h' : a' ^ 2 + β' ^ 2 = 1) (h₀' : 0 ≤ β') (hr' : 0 ≤ r')
    (hσ : sig a β r = sig a' β' r') (hτ : tau β r = tau β' r') : a = a' ∧ r = r' := by
  rcases cases h h₀ with ⟨h₁, h₂, h₃, h₄⟩ | h₁ | h₁
  · rcases cases h' h₀' with ⟨h₁', h₂', h₃', h₄'⟩ | h₁' | h₁'
    · rw [tau, tau, h₄, h₄'] at hτ
      have hrr : r = r' := by linarith
      rw [sig, sig, h₃, h₃', h₄, h₄', hrr] at hσ
      have h₅ : (a - a') * (1 / 2 + r' ^ 2) = 0 := by linear_combination -(4 / 5) * hσ
      rcases mul_eq_zero.1 h₅ with h₅ | h₅
      · exact ⟨by linarith, hrr⟩
      · nlinarith [sq_nonneg r']
    · have := injective_of_le h' h₀' hr' h h₀ hr hσ.symm hτ.symm h₁'.1
      exact ⟨this.1.symm, this.2.symm⟩
    · have := injective_of_le (a := -a') (a' := -a) (by rwa [neg_sq]) h₀' hr'
        (by rwa [neg_sq]) h₀ hr (by rw [sig_neg, sig_neg, hσ]) hτ.symm (by linarith [h₁'.1])
      exact ⟨by linarith [this.1], this.2.symm⟩
  · exact injective_of_le h h₀ hr h' h₀' hr' hσ hτ h₁.1
  · have := injective_of_le (a := -a) (a' := -a') (by rwa [neg_sq]) h₀ hr (by rwa [neg_sq]) h₀' hr'
      (by rw [sig_neg, sig_neg, hσ]) hτ (by linarith [h₁.1])
    exact ⟨by linarith [this.1], this.2⟩

/-- **The points of the middle part.** -/
theorem exists_middle {s t : ℝ} (ht : 0 ≤ t) (ht₂ : t ^ 2 ≤ 4) (hs : |s| ≤ 1 / 2 + t ^ 2 / 4) :
    ∃ a β r : ℝ, a ^ 2 + β ^ 2 = 1 ∧ 0 ≤ β ∧ 0 ≤ r ∧ r ≤ 1 ∧ sig a β r = s ∧ tau β r = t := by
  have h₀ : 0 < 1 / 2 + t ^ 2 / 4 := by positivity
  let l := s / (1 / 2 + t ^ 2 / 4)
  have hl : |l| ≤ 1 := by
    rw [abs_div, abs_of_pos h₀]
    exact (div_le_one h₀).2 hs
  obtain ⟨hl₁, hl₂⟩ := abs_le.1 hl
  have hl₃ : l ^ 2 ≤ 1 := by nlinarith
  have hβ : 3 / 5 ≤ √(1 - (-(4 / 5) * l) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hf : fraction √(1 - (-(4 / 5) * l) ^ 2) = 1 := by
    rw [fraction, max_eq_left hβ, div_self (by linarith)]
  refine ⟨-(4 / 5) * l, √(1 - (-(4 / 5) * l) ^ 2), t / 2, ?_, by linarith, by linarith,
    by nlinarith, ?_, ?_⟩
  · rw [Real.sq_sqrt (by nlinarith)]
    ring
  · rw [sig, hf, slope, show -(5 / 4) * (-(4 / 5) * l) = l by ring, min_eq_right hl₂,
      max_eq_right hl₁]
    calc l * (3 / 2 + (t / 2) ^ 2 - 1 ^ 2) = l * (1 / 2 + t ^ 2 / 4) := by ring
      _ = s := div_mul_cancel₀ _ h₀.ne'
  · rw [tau, hf]
    ring

/-- **The poles in the coordinates.** -/
theorem eq_zero_of_tau_eq_zero (h : a ^ 2 + β ^ 2 = 1) (h₀ : 0 ≤ β)
    (hσ : |sig a β r| = 3 / 2) (hτ : tau β r = 0) : β = 0 ∧ r = 0 := by
  have h₁ : r = 0 ∨ fraction β = 0 := by simpa [tau] using hτ
  have h₂ : fraction β = 0 → β = 0 := fun h₂ => by rw [← fraction_mul β, h₂, zero_mul]
  rcases h₁ with rfl | h₁
  · refine ⟨h₂ ?_, rfl⟩
    rw [sig, abs_mul] at hσ
    have h₃ : |slope a| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h₄ := pow_le_one₀ (fraction_nonneg h₀) (fraction_le_one β) (n := 2)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 + 0 ^ 2 - fraction β ^ 2)] at hσ
    have : fraction β ^ 2 = 0 := by nlinarith [sq_nonneg (fraction β)]
    exact (pow_eq_zero_iff two_ne_zero).1 this
  · have hβ := h₂ h₁
    refine ⟨hβ, ?_⟩
    rw [sig, h₁] at hσ
    have h₃ : |slope a| = 1 := by
      rcases cases h h₀ with ⟨-, -, -, h₃⟩ | ⟨-, h₃, -⟩ | ⟨-, h₃, -⟩
      · rw [h₁] at h₃
        exact absurd h₃ (by norm_num)
      all_goals simp [h₃]
    rw [abs_mul, h₃, one_mul, abs_of_nonneg (by nlinarith [sq_nonneg r])] at hσ
    exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)

end PlumbingPlane

end TopComb
