module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scalar power estimates for finite-dimensional Jung bounds

With exponent below two use Hölder continuity of the signed power.
Above two the tangent remainder dominates the smaller argument's power.
The extra kernel in the two-variable bound is positive semidefinite.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.DenseRips

variable {p x y q : ℝ}

/-- Signed power, taking the positive sign at zero. -/
def slope (q x : ℝ) : ℝ := if 0 ≤ x then |x| ^ q else -|x| ^ q

theorem slope_mul (hp : 1 ≤ p) (x : ℝ) : slope (p - 1) x * x = |x| ^ p := by
  have h := Real.rpow_add_one' (abs_nonneg x) (show p - 1 + 1 ≠ 0 by linarith)
  rw [sub_add_cancel] at h
  rw [h, slope]
  split
  · rename_i hx; rw [abs_of_nonneg hx]
  · rename_i hx; rw [abs_of_neg (not_le.mp hx)]; ring

theorem pow_sub_estimate (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q - y ^ q ≤ 2 ^ (1 - q) * |x - y| ^ q := by
  have h := Real.rpow_add_le_add_rpow (abs_nonneg (x - y)) hy hq hq'
  have h1 := Real.rpow_le_rpow hx (show x ≤ |x - y| + y by linarith [le_abs_self (x - y)]) hq
  exact (sub_le_iff_le_add.mpr (h1.trans h)).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by linarith)))

theorem pow_add_estimate (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + y ^ q ≤ 2 ^ (1 - q) * (x + y) ^ q := by
  have h := (Real.concaveOn_rpow hq hq').2 (mem_Ici.mpr hx) (mem_Ici.mpr hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← mul_add, ← mul_add, Real.mul_rpow (by norm_num) (by positivity), one_div,
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv]
  linarith

theorem slope_sub (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : ℝ) :
    slope q x - slope q y ≤ 2 ^ (1 - q) * |x - y| ^ q := by
  unfold slope
  split_ifs with hx hy hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact pow_sub_estimate hq hq' hx hy
  · have hn := le_of_not_ge hy
    rw [abs_of_nonneg hx, abs_of_nonpos hn, sub_neg_eq_add, abs_of_nonneg (sub_nonneg.mpr
      (hn.trans hx)), sub_eq_add_neg]
    exact pow_add_estimate hq hq' hx (neg_nonneg.mpr hn)
  · exact le_trans (sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity)))
      (by positivity)
  · rw [abs_of_neg (not_le.mp hx), abs_of_neg (not_le.mp hy), neg_sub_neg]
    have h := pow_sub_estimate hq hq' (neg_nonneg.mpr (le_of_not_ge hy))
      (neg_nonneg.mpr (le_of_not_ge hx))
    rwa [neg_sub_neg] at h

theorem low_bound (h : 1 ≤ p) (h' : p ≤ 2) (x y : ℝ) :
    2 ^ (p - 2) * (|x| ^ p + |y| ^ p - slope (p-1) x * y - x * slope (p-1) y)
      ≤ |x-y| ^ p := by
  have hq : 0 ≤ p - 1 := by linarith
  have hq' : p - 1 ≤ 1 := by linarith
  have hm : |slope (p-1) x - slope (p-1) y| ≤ 2 ^ (1 - (p-1)) * |x-y| ^ (p-1) := by
    apply abs_le.mpr
    refine ⟨?_, slope_sub hq hq' x y⟩
    have hc := slope_sub hq hq' y x
    rw [abs_sub_comm y x] at hc
    linarith
  calc
    _ = 2 ^ (p-2) * ((slope (p-1) x - slope (p-1) y) * (x-y)) := by
      rw [← slope_mul h x, ← slope_mul h y]
      ring
    _ ≤ 2 ^ (p-2) * ((2 ^ (1-(p-1)) * |x-y| ^ (p-1)) * |x-y|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show p-2 + (1-(p-1)) = 0 by ring, Real.rpow_zero, one_mul,
        ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]

theorem high_minus (hp : 2 ≤ p) (hy : 0 ≤ y) (hle : y ≤ x) :
    x ^ p + y ^ p - p * x ^ (p-1) * y ≤ (x-y) ^ p := by
  let f (t : ℝ) := (x-t) ^ p - t ^ p + p * x ^ (p-1) * t
  let f' (t : ℝ) := (-1) * p * (x-t) ^ (p-1) - p * t ^ (p-1) + p * x ^ (p-1)
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have h₁ := ((hasDerivAt_id' t).const_sub x).rpow_const (p := p) (.inr (by linarith))
    have h₂ := Real.hasDerivAt_rpow_const (x := t) (p := p) (.inr (by linarith))
    simpa [f, f'] using! (h₁.sub h₂).add ((hasDerivAt_id' t).const_mul (p * x ^ (p-1)))
  have hm : MonotoneOn f (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht₀, htx⟩ := interior_subset ht
    have hh := Real.add_rpow_le_rpow_add (sub_nonneg.mpr htx) ht₀
      (show 1 ≤ p-1 by linarith)
    rw [sub_add_cancel] at hh
    unfold f'
    linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ p)]
  have hz := hm (left_mem_Icc.mpr (hy.trans hle)) ⟨hy, hle⟩ hy
  simp only [f, sub_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, add_zero] at hz
  linarith

theorem high_plus (hp : 2 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p + y ^ p + p * x ^ (p-1) * y ≤ (x+y) ^ p := by
  let f (t : ℝ) := (x+t) ^ p - t ^ p - p * x ^ (p-1) * t
  let f' (t : ℝ) := p * (x+t) ^ (p-1) - p * t ^ (p-1) - p * x ^ (p-1)
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have h₁ := ((hasDerivAt_id' t).const_add x).rpow_const (p := p) (.inr (by linarith))
    have h₂ := Real.hasDerivAt_rpow_const (x := t) (p := p) (.inr (by linarith))
    simpa [f, f'] using! (h₁.sub h₂).sub ((hasDerivAt_id' t).const_mul (p * x ^ (p-1)))
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have hh := Real.add_rpow_le_rpow_add hx (mem_Ici.mp (interior_subset ht))
      (show 1 ≤ p-1 by linarith)
    unfold f'
    linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ p)]
  have hz := hm (mem_Ici.mpr le_rfl) hy hy
  simp only [f, sub_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, add_zero] at hz
  linarith

end TopComb.DenseRips
