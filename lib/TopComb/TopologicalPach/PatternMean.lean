module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A logarithmic form of the copying inequality
The estimates in this file are used in Mubayi's large blow-up theorem,
arXiv:2611.33108, Section 3. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

/-- Equal-exponent Hölder's inequality for a finite product, in logarithmic form. -/
theorem log_sum_prod_le {s : ℕ} (hs : 0 < s) {Y : Type*} [Fintype Y]
    (f : Fin s → Y → ℝ) (hf : ∀ u y, 0 ≤ f u y)
    (hp : 0 < ∑ y, ∏ u, f u y)
    (hq : ∀ u, 0 < ∑ y, f u y ^ s) :
    (s : ℝ) * log (∑ y, ∏ u, f u y) ≤ ∑ u, log (∑ y, f u y ^ s) := by
  let Q (u : Fin s) : ℝ := ∑ y, f u y ^ s
  let R := ∏ u, (Q u) ^ (s:ℝ)⁻¹
  have hsr : 0 < (s:ℝ) := by exact_mod_cast hs
  have hQ : ∀ u, 0 < Q u := hq
  have hR : 0 < R := prod_pos fun u _ => rpow_pos_of_pos (hQ u) _
  have hw : ∑ u : Fin s, (s:ℝ)⁻¹ = 1 := by
    simp [hsr.ne']
  have hpoint : ∀ y, (∏ u, f u y) / R ≤
      ∑ u, (s:ℝ)⁻¹ * (f u y ^ s / Q u) := by
    intro y
    have hm := geom_mean_le_arith_mean_weighted (univ : Finset (Fin s))
      (fun _ => (s:ℝ)⁻¹) (fun u => f u y ^ s / Q u)
      (fun _ _ => by positivity) hw (fun u _ => div_nonneg (pow_nonneg (hf u y) _) (hQ u).le)
    refine le_trans (le_of_eq ?_) hm
    unfold R
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro u _
    rw [div_rpow (pow_nonneg (hf u y) _) (hQ u).le,
      ← Real.rpow_natCast, ← rpow_mul (hf u y), mul_inv_cancel₀ hsr.ne', rpow_one]
  have hall : (∑ y, ∏ u, f u y) ≤ R := by
    rw [← div_le_one hR]
    calc
      _ = ∑ y, (∏ u, f u y) / R := sum_div _ _ _
      _ ≤ ∑ y, ∑ u, (s:ℝ)⁻¹ * (f u y ^ s / Q u) := sum_le_sum fun y _ => hpoint y
      _ = 1 := by
        rw [sum_comm]
        simp_rw [← mul_sum, ← sum_div]
        simp [Q, fun u => (hQ u).ne', hsr.ne']
  have hl := log_le_log hp hall
  have hlogR : log R = (s:ℝ)⁻¹ * ∑ u, log (Q u) := by
    unfold R
    rw [log_prod (fun u _ => (rpow_pos_of_pos (hQ u) _).ne')]
    simp_rw [log_rpow (hQ _), mul_sum]
  rw [hlogR] at hl
  calc
    _ ≤ (s:ℝ) * ((s:ℝ)⁻¹ * ∑ u, log (Q u)) :=
      mul_le_mul_of_nonneg_left hl hsr.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hsr.ne', one_mul]

end TopComb.TopologicalPach
