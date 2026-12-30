module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A second-order bound from a concave root

Suppose a nonnegative function on the unit interval has concave `n`-th root.
Upper and lower polynomial bounds agreeing to first order determine its tangent
at zero. Comparing the tangent raised to the `n`-th power with the lower bound
then controls the second coefficient. This argument does not assume the
function is itself a polynomial or twice differentiable.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb

private theorem power_expansion (n : ℕ) (x : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      (1 - t * x) ^ n = 1 - n * x * t + n.choose 2 * x ^ 2 * t ^ 2 + t ^ 3 * R t := by
  induction n with
  | zero => exact ⟨fun _ => 0, continuous_const, fun t => by simp⟩
  | succ n ih =>
    obtain ⟨R, hr, he⟩ := ih
    refine ⟨fun t => R t * (1 - t * x) - n.choose 2 * x ^ 3, by fun_prop, fun t => ?_⟩
    rw [pow_succ, he, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    ring

private theorem sum_expansion {ι : Type*} (n : ℕ) (S : Finset ι) (x : ι → ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      (∑ i ∈ S, (1 - t * x i) ^ n) =
        S.card - n * (∑ i ∈ S, x i) * t + n.choose 2 * (∑ i ∈ S, x i ^ 2) * t ^ 2 +
          t ^ 3 * R t := by
  choose R hr he using fun i => power_expansion n (x i)
  refine ⟨fun t => ∑ i ∈ S, R i t, continuous_finsetSum S (fun i _ => hr i), fun t => ?_⟩
  simp_rw [he, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul,
    ← mul_sum]

private theorem root_tangent {n : ℕ} (hn : 2 ≤ n) {A B : ℝ} (ha : 0 < A) {F R : ℝ → ℝ}
    (h₀ : F 0 = A) (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F t)
    (hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun t => F t ^ (n : ℝ)⁻¹)
    (hr : Continuous R)
    (hup : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ A - n * B * t + t ^ 2 * R t)
    {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    F v ≤ A * (1 - v * (B / A)) ^ n := by
  let c := A ^ (n : ℝ)⁻¹
  let Y (t : ℝ) := F t ^ (n : ℝ)⁻¹ / c
  have hc' : 0 < c := Real.rpow_pos_of_pos ha _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ Y t :=
    div_nonneg (Real.rpow_nonneg (hnn t ht) _) hc'.le
  have he (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t = A * Y t ^ n := by
    unfold Y c
    rw [div_pow, Real.rpow_inv_natCast_pow ha.le (by omega),
      Real.rpow_inv_natCast_pow (hnn t ht) (by omega), mul_div_cancel₀ _ ha.ne']
  have hv' : 0 < v := hv.1
  have hv₁ : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv'.le, hv.2⟩
  have hs (u : ℝ) (hu : 0 < u) (huv : u < v) :
      u * (Y v - 1) ≤ v * (Y u - 1) := by
    have hb : u / v ≤ 1 := (div_le_one hv').mpr huv.le
    have h := hc.2 (Set.left_mem_Icc.mpr zero_le_one) hv₁
      (sub_nonneg.mpr hb) (div_nonneg hu.le hv'.le) (sub_add_cancel 1 (u / v))
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hv'.ne', h₀] at h
    change (1 - u / v) * c + u / v * F v ^ (n : ℝ)⁻¹ ≤ _ at h
    unfold Y
    field_simp at h ⊢
    linarith
  let H (t : ℝ) := v * (-(n : ℝ) * B + t * R t)
  have ht : Tendsto H (𝓝[>] 0) (𝓝 (v * (-(n : ℝ) * B))) := by
    have h : Continuous H := by unfold H; fun_prop
    simpa [H] using ((h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hbound : A * n * (Y v - 1) ≤ v * (-(n : ℝ) * B) := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv')]
      with u hu huv
    have hu' : 0 < u := hu
    have hu₁ : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'.le, le_trans (le_of_lt huv) hv.2⟩
    have hpow := one_add_mul_le_pow (show -2 ≤ Y u - 1 by linarith [hy u hu₁]) n
    rw [add_sub_cancel] at hpow
    have hpu := (mul_le_mul_of_nonneg_left hpow ha.le).trans
      ((he u hu₁).symm.le.trans (hup u hu₁))
    apply le_of_mul_le_mul_left _ hu'
    unfold H
    linear_combination A * n * hs u hu' huv + v * hpu
  have hy' : Y v ≤ 1 - v * (B / A) := by
    field_simp
    apply le_of_mul_le_mul_left _ hn'
    linarith
  rw [he v hv₁]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy v hv₁) hy' _) ha.le

private theorem tendsto_linear_remainder (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t => a + t * f t) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous (fun t => a + t * f t) := by fun_prop
  simpa using ((h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto

/-- A lower bound for the second-order correction to a sum of powers.
The cubic error term has no effect on the conclusion. -/
theorem concave_envelope {ι : Type*} {n : ℕ} (hn : 2 ≤ n) (S : Finset ι) (hS : S.Nonempty)
    (x : ι → ℝ) (F : ℝ → ℝ) (D M : ℝ)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F t)
    (hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun t => F t ^ (n : ℝ)⁻¹)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ ∑ i ∈ S, (1 - t * x i) ^ n)
    (hlower : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ S, (1 - t * x i) ^ n) - (n.choose 2 : ℝ) * D * t ^ 2 - M * t ^ 3 ≤ F t) :
    (S.card : ℝ) * ((∑ i ∈ S, x i ^ 2) - D) ≤ (∑ i ∈ S, x i) ^ 2 := by
  let A := (S.card : ℝ)
  let B := ∑ i ∈ S, x i
  let C := ∑ i ∈ S, x i ^ 2
  have ha : 0 < A := Nat.cast_pos.mpr (card_pos.mpr hS)
  have h₀ : F 0 = A := by
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    exact le_antisymm (by simpa [A] using hupper 0 hz) (by simpa [A] using hlower 0 hz)
  obtain ⟨R, hr, he⟩ := sum_expansion n S x
  obtain ⟨Q, hq, hq'⟩ := power_expansion n (B / A)
  have ht : ∀ v ∈ Set.Ioc (0 : ℝ) 1, F v ≤ A * (1 - v * (B / A)) ^ n := by
    intro v hv
    refine root_tangent hn ha h₀ hnn hc
      (R := fun t => n.choose 2 * C + t * R t) (by fun_prop) ?_ hv
    intro t h
    refine (hupper _ h).trans_eq ?_
    rw [he]
    unfold A B C
    ring
  have hcoef : (n.choose 2 : ℝ) * (C - D) ≤ n.choose 2 * (A * (B / A) ^ 2) := by
    apply le_of_tendsto_of_tendsto
      (tendsto_linear_remainder _ (f := fun t => R t - M) (by fun_prop))
      (tendsto_linear_remainder _ (f := fun t => A * Q t) (by fun_prop))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht₀ ht₁
    have hpos : 0 < t := ht₀
    have hle : t ≤ 1 := le_of_lt ht₁
    have h := (hlower t ⟨hpos.le, hle⟩).trans (ht _ ⟨hpos, hle⟩)
    rw [he, hq'] at h
    change A - n * B * t + n.choose 2 * C * t ^ 2 + t ^ 3 * R t -
      n.choose 2 * D * t ^ 2 - M * t ^ 3 ≤ _ at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    have he' := mul_div_cancel₀ B ha.ne'
    linear_combination h - (n : ℝ) * t * he'
  have hchoose : 0 < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have h := le_of_mul_le_mul_left hcoef hchoose
  field_simp at h
  exact (mul_comm _ _).le.trans h

end TopComb
