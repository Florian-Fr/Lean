module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Youden

private theorem exp_sub_le {a b : ℝ} (ha : a ≤ 0) (hab : b ≤ a) :
    Real.exp a - Real.exp b ≤ a-b := by
  have h := Real.add_one_le_exp (b-a)
  have hneg : 0 ≤ 1-Real.exp (b-a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he := Real.exp_le_one_iff.mpr ha
  have id : Real.exp a * Real.exp (b-a) = Real.exp b := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hneg]

private theorem abs_exp_sub {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a-b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [exp_sub_le hb h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le ha h

/-- Uniform control of the radial kernel by its first order approximation.
The bound can be integrated using just two moments of the simplex law. -/
theorem david_kernel_bound_general (m : ℕ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    |(1+c*s)^(-(m:ℝ)/2) - Real.exp (-c)| ≤ (c/2)*|(m:ℝ)*s-2| + (m:ℝ)*(c*s)^2/2 := by
  let x := c*s
  have hx : 0 ≤ x := mul_nonneg hc hs
  have hp : 0 < 1+x := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ 1+x by linarith)
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have aux : x-x^2 ≤ 1-(1+x)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg hx (sq_nonneg x)]
  have ht : (1 + x) ^ (-(m:ℝ)/2) = Real.exp (Real.log (1+x) * (-(m:ℝ)/2)) :=
    Real.rpow_def_of_pos hp _
  change |(1+x)^(-(m:ℝ)/2) - Real.exp (-c)| ≤ _
  rw [ht]
  apply (abs_exp_sub (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hlog]) (by linarith)).trans
  have hb : |Real.log (1+x)*(-(m:ℝ)/2) - (-(m:ℝ)*x/2)| ≤ (m:ℝ)*x^2/2 := by
    rw [abs_of_nonneg]
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr (aux.trans hl))]
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (show 0 ≤ x-Real.log (1+x) by linarith)]
  have he : |-(m:ℝ)*x/2 - -c| = (c/2)*|(m:ℝ)*s-2| := by
    have : -(m:ℝ)*x/2 - -c = -(c/2*((m:ℝ)*s-2)) := by dsimp [x]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c/2)]
  linarith [abs_sub_le (Real.log (1+x)*(-(m:ℝ)/2)) (-(m:ℝ)*x/2) (-c)]

theorem david_kernel_bound (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |(1+s)^(-(m:ℝ)/2) - Real.exp (-1)| ≤ (1/2)*|(m:ℝ)*s-2| + (m:ℝ)*s^2/2 := by
  simpa using david_kernel_bound_general m (c:=1) zero_le_one hs

end Youden
