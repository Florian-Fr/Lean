module

public import TopComb.RipsOperations.Profile

/-!
# Critical radii and the separation estimates of §5

These computations give the inequalities of §§5.1.5–5.1.6 of
arXiv:2503.17130. For the real projective space parameters of §5.2 the
comparison uses the common scale π/2.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Real
open TopComb.OperationStability
open scoped ENNReal

universe v w

namespace TopComb.RipsOperations

/-- The critical parameter for the unit round sphere, §4. -/
def zeta (n : ℕ) := arccos (-(1 / ((n : ℝ) + 1)))

theorem half_lt_zeta (n : ℕ) : π / 2 < zeta n := by
  rw [zeta, pi_div_two_lt_arccos]
  exact neg_lt_zero.mpr (by positivity)

theorem zeta_one : zeta 1 = 2 * π / 3 := by
  have h : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  rw [zeta, arccos_neg]
  norm_num
  linarith

theorem zeta_anti : StrictAnti zeta := by
  intro m n h
  have hmn : (m : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ h
  apply arccos_lt_arccos
  · rw [neg_le_neg_iff]
    exact div_le_one_of_le₀ (by simp) (by positivity)
  · exact neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) hmn)
  · linarith [show 0 < (1 : ℝ) / (n + 1) by positivity]

theorem zeta_le {n : ℕ} (hn : 1 ≤ n) : zeta n ≤ 2 * π / 3 :=
  (zeta_anti.antitone hn).trans_eq zeta_one

/-- §5.1.5(1), comparing the two possible matching costs. -/
theorem difference_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    zeta m - zeta n < (π - zeta n) / 2 ∧ (π - zeta n) / 2 < zeta n / 2 := by
  constructor <;> linarith [zeta_le hm, zeta_le (hm.trans hmn), half_lt_zeta n]

/-- §5.1.5(2). -/
theorem matching_cost_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {r : ℝ} (hr : zeta n ≤ r) (h : r < zeta n / 2 + zeta m) :
    max |zeta m - r| ((π - zeta n) / 2) < zeta n / 2 := by
  obtain ⟨h₁,h₂⟩ := difference_lt hm hmn
  rw [max_lt_iff, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, h₂⟩

/-- The separation of the upper and lower estimates in §5.1.6. -/
theorem matching_cost_lt_min {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {r d : ℝ} (hr : zeta n ≤ r) (h : r < zeta n / 2 + zeta m) (hd : zeta n ≤ d) :
    max |zeta m - r| ((π - zeta n) / 2) < min (d / 2) (zeta n) := by
  apply (matching_cost_lt hm hmn hr h).trans_le
  exact le_min (by linarith) (by linarith [half_lt_zeta n, pi_pos])

/-- §5.2, the cost of matching the early bars never dominates the other costs. -/
theorem max_cost {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    max |zeta m - 2 * π / 3| ((π - zeta n) / 2) = (π - zeta n) / 2 := by
  rw [max_eq_right_iff, abs_le]
  constructor <;> linarith [zeta_le hm, zeta_le hn, half_lt_zeta m, pi_pos]

variable {C : Type v} [Category.{w} C] [HasZeroMorphisms C] {V W : ℝ ⥤ C} {n : ℕ}

/-- The common vanishing and flatness conditions in the homology estimate of §5.2. -/
abbrev RoundProfile (V : ℝ ⥤ C) (n : ℕ) := Profile V (π / 2) (zeta n) (2 * π / 3) π

/-- The upper estimate of §5.2 for all diagrams with the indicated transition
ranges and equal fibers at π/2. -/
theorem round_distance (hn : 1 ≤ n) (D : RoundProfile V n) (E : RoundProfile W n)
    (e : V.obj (π / 2) ≅ W.obj (π / 2)) :
    dI V W ≤ ENNReal.ofReal ((π - zeta n) / 2) ∧
      ENNReal.ofReal ((π - zeta n) / 2) < ENNReal.ofReal (π / 4) := by
  have h := zeta_le hn
  have hp : 0 ≤ (π - zeta n) / 2 := by linarith [pi_pos]
  refine ⟨D.distance E e hp (half_lt_zeta n) (by linarith [pi_pos]) (by linarith)
    (by linarith), ?_⟩
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp]
  linarith [half_lt_zeta n]

/-- The lower estimate of §5.2, in particular for contravariant modules,
using the persistence of a class through the initial interval. -/
theorem round_lower (hz : ∀ t, 0 < t → t < zeta n → IsZero (V.obj t))
    (hl : ∀ ⦃s t⦄, 0 < s → ∀ h : s ≤ t, t < 2 * π / 3 → W.map (homOfLE h) ≠ 0) :
    ENNReal.ofReal (π / 3) ≤ dI V W := by
  have e : min (2 * π / 3 / 2) (zeta n) = π / 3 := by
    rw [min_eq_left (by linarith [half_lt_zeta n, pi_pos])]
    ring
  exact e ▸ distance_lower hz hl

end TopComb.RipsOperations
