module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separating the triangles in an array

The comparison of slopes in Theorem 1.1 of Hexagon 2612.06757v2, in homogeneous
coordinates. The parameter u is the reciprocal of q. Keeping the coefficients of
both triangles in the inequalities allows them to have a common generator.
-/

@[expose] public section

noncomputable section

namespace TopComb.AlmostDisjointTriangles

/-- The absolute horizontal coordinate before normalization. -/
def offset (u : ℝ) (j : ℕ) : ℝ := 1 + 16 * u * j

/-- The first comparison with a common point forces its horizontal coordinate to
be negative. Equality of the row numbers then forces the two column coefficients
to vanish. Interchanging the roles of the rows and columns gives the second comparison. -/
private theorem offset_sign {j j' k k' : ℕ} {u b c b' c' : ℝ}
    (hu : 0 < u) (hu' : 16 * u ≤ 1)
    (hj : offset u j ≤ 2) (hk : offset u k ≤ 2)
    (hc : 0 ≤ c) (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hw : 0 < b + c) (hw' : b + c = b' + c')
    (hs : offset u k * c - offset u j * b = offset u k' * c' - offset u j' * b')
    (h₁ : c ≤ u * (b + c')) (h₂ : j = j' → c + u * b' ≤ u * (b + c')) :
    offset u k * c - offset u j * b < 0 ∧ (j < j' ∨ j = j' ∧ c = 0 ∧ c' = 0) := by
  have ho (i : ℕ) : 1 ≤ offset u i := by
    unfold offset
    simp only [le_add_iff_nonneg_right]
    positivity
  have hl : (offset u j + offset u k) * c < 16 * u * (b + c) := by
    have hh : c ≤ u * (2 * (b + c)) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hu.le)
    linarith only [hh, mul_le_mul_of_nonneg_right (show offset u j + offset u k ≤ 4
      by linarith only [hj, hk]) hc, mul_pos hu hw]
  have hjl : offset u j * (b + c) ≥ 16 * u * (b + c) :=
    mul_le_mul_of_nonneg_right (hu'.trans (ho j)) hw.le
  refine ⟨by linarith only [hl, hjl], ?_⟩
  have hle : j ≤ j' := by
    by_contra! h
    have ha : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hstep : 16 * u + offset u j' ≤ offset u j := by
      unfold offset
      linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 16 * u by positivity)]
    have hm := mul_le_mul_of_nonneg_right hstep hw.le
    have hp := mul_nonneg (show 0 ≤ offset u k' + offset u j' by
      linarith only [ho k', ho j']) hc'
    have hq := congrArg (fun x => offset u j' * x) hw'
    linarith only [hm, hl, hp, hs, hq]
  rcases hle.eq_or_lt with e | h
  · subst j'
    have ht := h₂ rfl
    have he := congrArg (fun x => offset u j * x) hw'
    have ha : c' ≤ 2 * c := by
      linarith only [he, hs, mul_le_mul_of_nonneg_right hj hc,
        mul_le_mul_of_nonneg_right hk hc, mul_le_mul_of_nonneg_right (ho k') hc',
        mul_le_mul_of_nonneg_right (ho j) hc']
    have hh := congrArg (fun x => u * x) hw'
    have hz : c = 0 := by
      linarith only [ht, hh, mul_nonneg hu.le hc, hc,
        mul_le_mul_of_nonneg_left ha hu.le, mul_le_mul_of_nonneg_right hu' hc]
    exact Or.inr ⟨rfl, hz, by linarith only [ha, hz, hc']⟩
  · exact Or.inl h

/-- Comparing heights after eliminating the diagonal coordinate. -/
private theorem column_bound {u a b c a' b' c' x y r x' y' r' : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1)
    (hr : 0 < r) (hy : 0 < y) (hy' : 0 < y')
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hxy : r * x = y) (hx : x' ≤ u ^ 2 * x) (hrr : r ≤ r')
    (hh : a + x * c = a' + x' * c') (hz : r * a + u * y * b = r' * a' + u * y' * b') :
    c ≤ u * (b + c') ∧ (y = y' → c + u * b' ≤ u * (b + c')) := by
  have hh' := congrArg (fun z => r * z) hh
  have hu2 : u ^ 2 ≤ u := by nlinarith only [hu, hu']
  have hx' : r * x' ≤ u * y := by
    apply (mul_le_mul_of_nonneg_left hx hr.le).trans
    rw [← hxy, mul_left_comm r]
    exact mul_le_mul_of_nonneg_right hu2 (hxy.symm ▸ hy.le : 0 ≤ r * x)
  have h : y * c + u * y' * b' ≤ y * (u * (b + c')) := by
    linarith only [hh', hz, mul_le_mul_of_nonneg_right hrr ha',
      mul_le_mul_of_nonneg_right hx' hc', congrArg (· * c) hxy]
  constructor
  · exact le_of_mul_le_mul_left (by linarith only [h, mul_nonneg (mul_pos hu hy').le hb']) hy
  · rintro rfl
    apply le_of_mul_le_mul_left _ hy
    linarith only [h]

/-- Comparing the diagonal coordinates after eliminating the height. -/
private theorem row_bound {u a b c a' b' c' x y r x' y' r' : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1)
    (hr' : 0 < r') (hx : 0 < x) (hy' : 0 < y')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : 0 ≤ a')
    (hxy' : r' * x' = y') (hy : y ≤ u ^ 2 * y') (hrr : r ≤ u ^ 2 * r')
    (hh : a + x * c = a' + x' * c') (hz : r * a + u * y * b = r' * a' + u * y' * b') :
    b' ≤ u * (c' + b) ∧ (x = x' → b' + u * c ≤ u * (c' + b)) := by
  have hh' := congrArg (fun z => u ^ 2 * r' * z) hh
  have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu, hu']
  have h₁ := mul_le_mul_of_nonneg_right hu2 (mul_nonneg hr'.le ha')
  have h₂ : u * y ≤ u ^ 2 * y' := by
    exact (mul_le_mul_of_nonneg_left hy hu.le).trans
      (mul_le_of_le_one_left (by positivity) hu')
  have h₃ := congrArg (fun z => u ^ 2 * z * c') hxy'
  have h : u * y' * b' + u ^ 2 * (r' * x) * c ≤ u * y' * (u * (c' + b)) := by
    linarith only [hh', hz, h₁, mul_le_mul_of_nonneg_right hrr ha,
      mul_le_mul_of_nonneg_right h₂ hb, h₃]
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hu hy')
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  · rintro rfl
    rw [hxy'] at h
    apply le_of_mul_le_mul_left _ (mul_pos hu hy')
    linarith only [h]

/-- In the affine chart b + c > 0 two cells sharing a point must be in the same
row or column. Only the coefficient of their common vertex can be nonzero. -/
theorem separate {j j' k k' : ℕ} {u a b c a' b' c' x y r x' y' r' : ℝ}
    (hu : 0 < u) (hu' : 16 * u ≤ 1)
    (hj : offset u j ≤ 2) (hk : offset u k ≤ 2)
    (hj' : offset u j' ≤ 2) (hk' : offset u k' ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hw : 0 < b + c) (hw' : b + c = b' + c')
    (hs : offset u k * c - offset u j * b = offset u k' * c' - offset u j' * b')
    (hh : a + x * c = a' + x' * c') (hz : r * a + u * y * b = r' * a' + u * y' * b')
    (hr : 0 < r) (hr' : 0 < r') (hx : 0 < x) (hy : 0 < y) (hy' : 0 < y')
    (hxy : r * x = y) (hxy' : r' * x' = y')
    (hord : k' < k ∨ j < j') (hrr : r ≤ r')
    (h₁ : k' < k → x' ≤ u ^ 2 * x)
    (h₂ : j < j' → y ≤ u ^ 2 * y' ∧ r ≤ u ^ 2 * r')
    (h₃ : j = j' → y = y' ∧ r < r') (h₄ : k = k' → x = x' ∧ r < r') :
    (j = j' ∧ a = 0 ∧ c = 0) ∨ (k = k' ∧ a = 0 ∧ b = 0) := by
  have hul : u ≤ 1 := by linarith only [hu']
  have hcol (h : k' < k) :
      offset u k * c - offset u j * b < 0 ∧ (j < j' ∨ j = j' ∧ c = 0 ∧ c' = 0) := by
    obtain ⟨hl, he⟩ := column_bound hu hul hr hy hy' ha' hb' hc' hxy (h₁ h) hrr hh hz
    exact offset_sign hu hu' hj hk hc hb' hc' hw hw' hs hl fun e => he (h₃ e).1
  have hrow (h : j < j') :
      offset u j' * b' - offset u k' * c' < 0 ∧ (k' < k ∨ k' = k ∧ b' = 0 ∧ b = 0) := by
    obtain ⟨hy₂, hr₂⟩ := h₂ h
    obtain ⟨hl, he⟩ := row_bound hu hul hr' hx hy' ha hb hc ha' hxy' hy₂ hr₂ hh hz
    exact offset_sign (k' := j) hu hu' hk' hj' hb' hc hb (by linarith only [hw, hw'])
      (by linarith only [hw']) (by linarith only [hs]) hl fun e => he (h₄ e.symm).1
  have hzero {u v t : ℝ} (e : u ≠ v) (hm : u * t = v * t) : t = 0 := by
    by_contra ht
    exact e (mul_right_cancel₀ ht hm)
  have hfalse (h : k' < k) (h' : j < j') : False := by
    linarith only [(hcol h).1, (hrow h').1, hs]
  rcases hord with h|h
  · rcases (hcol h).2 with h'|⟨e, rfl, rfl⟩
    · exact (hfalse h h').elim
    obtain ⟨ey, hrlt⟩ := h₃ e
    simp only [mul_zero, add_zero] at hh hw'
    rw [hh, hw', ey, add_left_inj] at hz
    exact Or.inl ⟨e, hh.trans (hzero hrlt.ne hz), rfl⟩
  · rcases (hrow h).2 with h'|⟨e, rfl, rfl⟩
    · exact (hfalse h' h).elim
    obtain ⟨ex, hrlt⟩ := h₄ e.symm
    simp only [mul_zero, add_zero, zero_add] at hw' hz
    rw [ex, hw', add_left_inj] at hh
    rw [hh] at hz
    exact Or.inr ⟨e.symm, hh.trans (hzero hrlt.ne hz), rfl⟩

end TopComb.AlmostDisjointTriangles
