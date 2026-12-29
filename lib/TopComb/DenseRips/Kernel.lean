module

public import TopComb.DenseRips.Scalar
import Mathlib.Tactic.Linarith

/-!
# A positive kernel and a lower bound for pair differences

The kernel min(uᵢ,uⱼ) for nonnegative real numbers is positive semidefinite.
Subtracting the least value from each uᵢ splits its quadratic form into
a smaller instance and a nonnegative multiple of a square.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.DenseRips

theorem min_positive {ι : Type*} (s : Finset ι) (u b : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, b i * b j * min (u i) (u j) := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨k, hk, hm⟩ := s.exists_min_image u hs
    let v := fun i => u i - u k
    have hv (i) (hi : i ∈ s) : 0 ≤ v i := sub_nonneg.mpr (hm i hi)
    have hb := ih (s.erase k) (Finset.erase_ssubset hk) v
      fun i hi => hv i (mem_of_mem_erase hi)
    let Q i j := b i * b j * min (v i) (v j)
    have hk₀ : v k = 0 := sub_self _
    have he : ∑ i ∈ s, ∑ j ∈ s, Q i j = ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, Q i j := by
      rw [← sum_erase_add _ _ hk]
      have h₀ : ∑ j ∈ s, Q k j = 0 := sum_eq_zero fun j hj => by
        simp [Q, hk₀, min_eq_left (hv j hj)]
      rw [h₀, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_erase_add _ _ hk]
      simp [Q, hk₀, min_eq_right (hv i (mem_of_mem_erase hi))]
    have hq : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, Q i j := he.symm ▸ hb
    refine (add_nonneg hq (mul_nonneg (sq_nonneg (∑ i ∈ s, b i)) (hu k hk))).trans_eq ?_
    rw [sq, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold Q v
    rcases le_total (u i) (u j) with h | h
    · rw [min_eq_left h, min_eq_left (sub_le_sub_right h _)]
      ring
    · rw [min_eq_right h, min_eq_right (sub_le_sub_right h _)]
      ring

variable {p x y : ℝ}

theorem high_bound_pos (hp : 2 ≤ p) (hx : 0 ≤ x) (h : |y| ≤ x) :
    |x| ^ p + |y| ^ p - p * x * |x| ^ (p-2) * y ≤ |x-y| ^ p := by
  have he : x ^ (p-2) * x = x ^ (p-1) := by
    rw [← Real.rpow_add_one' hx (by linarith : p-2+1 ≠ 0), show p-2+1 = p-1 by ring]
  rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr ((le_abs_self y).trans h))]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have ht := high_minus hp hy ((le_abs_self y).trans h)
    rw [← he] at ht
    linarith
  · rw [abs_of_nonpos hy]
    have ht := high_plus hp hx (neg_nonneg.mpr hy)
    rw [← he, ← sub_eq_add_neg] at ht
    linarith

theorem high_bound (hp : 2 ≤ p) (h : |y| ≤ |x|) :
    |x| ^ p + |y| ^ p - p * x * |x| ^ (p-2) * y ≤ |x-y| ^ p := by
  rcases le_total 0 x with hx | hx
  · exact high_bound_pos hp hx ((abs_of_nonneg hx) ▸ h)
  · have ht := high_bound_pos (x := -x) (y := -y) hp (neg_nonneg.mpr hx)
      (by rw [abs_neg, ← abs_of_nonpos hx]; exact h)
    rw [abs_neg, abs_neg, neg_sub_neg, abs_sub_comm y x] at ht
    linarith

/-- The coefficient of the single-site moment. -/
def momentFactor (p : ℝ) := (2 : ℝ) ^ min (p - 1) 1

/-- The first-order term vanishes after averaging centered observations. -/
def linearTerm (p x : ℝ) :=
  if p ≤ 2 then 2 ^ (p-2) * slope (p-1) x else p * x * |x| ^ (p-2)

/-- Parameter in the nonnegative remainder term. -/
def kernelScale (p x : ℝ) := if p ≤ 2 then 0 else p * |x| ^ (p-2)

theorem kernelScale_nonneg (hp : 1 ≤ p) (x : ℝ) : 0 ≤ kernelScale p x := by
  unfold kernelScale
  split
  · exact le_rfl
  · have : 0 < p := by linarith
    positivity

/-- Scalar inequality with a first-order term and a positive kernel. -/
theorem scalar_bound (h : 1 ≤ p) (x y : ℝ) :
    momentFactor p / 2 * (|x| ^ p + |y| ^ p) -
        linearTerm p x * y - x * linearTerm p y +
        x * y * min (kernelScale p x) (kernelScale p y) ≤ |x-y| ^ p := by
  unfold momentFactor linearTerm kernelScale
  by_cases hp : p ≤ 2
  · simp only [hp, ite_true, min_self, mul_zero, add_zero, min_eq_left (show p-1 ≤ 1 by linarith)]
    rw [← Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0), show p-1-1 = p-2 by ring]
    linarith [low_bound h hp x y]
  · have h₂ : 2 ≤ p := le_of_not_ge hp
    have hmono (x y : ℝ) (hxy : |x| ≤ |y|) : p * |x| ^ (p-2) ≤ p * |y| ^ (p-2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy (by linarith))
        (by linarith)
    simp only [hp, ite_false, min_eq_right (show 1 ≤ p-1 by linarith), Real.rpow_one]
    rcases le_total |x| |y| with he | he
    · rw [min_eq_left (hmono x y he), abs_sub_comm x y]
      linarith [high_bound h₂ he]
    · rw [min_eq_right (hmono y x he)]
      linarith [high_bound h₂ he]

end TopComb.DenseRips
