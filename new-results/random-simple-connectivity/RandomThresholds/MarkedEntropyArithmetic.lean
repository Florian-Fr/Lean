import RandomThresholds.HierarchyGlobalCount

/-!
# Exact entropy arithmetic for marked planar maps

The geometric type reconstruction and classical identification of the ordinary
triangulation numbers are separate proof obligations. Here the exact numerical
growth bound at 256/27 and the logarithmic/Young absorption calculations are
proved without additional axioms.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology
open scoped BigOperators
namespace RandomThresholds

/-- Elementary exact growth estimate from a single binomial term with weights
1/4 and 3/4. -/
theorem ordinary_binomial_growth (k : ℕ) :
    ((4*k).choose k : ℝ) ≤ ordinaryBase^k := by
  have hk : k ≤ 4*k := by omega
  have hb : (1/4 : ℝ)^k*(3/4 : ℝ)^(4*k-k)*((4*k).choose k : ℝ) ≤
      (1/4+3/4 : ℝ)^(4*k) := by
    rw [add_pow]
    exact Finset.single_le_sum
      (f := fun j : ℕ => (1/4:ℝ)^j*(3/4:ℝ)^(4*k-j)*((4*k).choose j : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  have he : 4*k-k=3*k := by omega
  rw [he, pow_mul (3/4:ℝ) 3 k, ← mul_pow] at hb
  norm_num at hb
  have hpos : 0 < (27/256 : ℝ)^k := by positivity
  have hmul : ((4*k).choose k : ℝ)*(27/256 : ℝ)^k ≤ 1 := by rw [mul_comm]; exact hb
  have h := (le_div_iff₀ hpos).mpr hmul
  calc
    _ ≤ _ := h
    1/(27/256 : ℝ)^k = ordinaryBase^k := by
      unfold ordinaryBase
      rw [show (1:ℝ) = 1^k by simp, ← div_pow]
      norm_num

/-- The classical rooted simple triangular-disk factorial expression
(identified with triangulation counts by the external enumeration theorem). -/
def ordinaryTriangulationFormula (k : ℕ) : ℝ :=
  2*((4*k+1).factorial : ℝ)/
    (((k+1).factorial : ℝ)*((3*k+2).factorial : ℝ))

/-- Exact factorial manipulation giving the binomial upper bound. -/
theorem ordinaryTriangulationFormula_eq (k : ℕ) :
    ordinaryTriangulationFormula k =
      2*((4*k).choose k : ℝ)*((4*k+1 : ℕ) : ℝ)/
        (((k+1 : ℕ) : ℝ)*((3*k+1 : ℕ) : ℝ)*((3*k+2 : ℕ) : ℝ)) := by
  have hchoose : (4*k).choose k * k.factorial * (3*k).factorial = (4*k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 4*k) (k := k) (by omega)
    simpa only [show 4*k-k=3*k by omega] using h
  have hchoose' : ((4*k).choose k : ℝ)*(k.factorial : ℝ)*((3*k).factorial : ℝ) =
      ((4*k).factorial : ℝ) := by exact_mod_cast hchoose
  unfold ordinaryTriangulationFormula
  rw [show 3*k+2=3*k+1+1 by omega]
  rw [Nat.factorial_succ (4*k), Nat.factorial_succ k, Nat.factorial_succ (3*k+1),
    Nat.factorial_succ (3*k), Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  rw [← hchoose']
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hk3 : ((3*k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (3*k)).ne'
  push_cast
  field_simp [hk,hk3]

/-- The exact ordinary triangulation expression has growth at most
2(256/27)^k; no unspecified exponential factor is lost. -/
theorem ordinaryTriangulationFormula_growth (k : ℕ) :
    ordinaryTriangulationFormula k ≤ 2*ordinaryBase^k := by
  rw [ordinaryTriangulationFormula_eq]
  have hp : 0 < (((k+1 : ℕ) : ℝ)*((3*k+1 : ℕ) : ℝ)*((3*k+2 : ℕ) : ℝ)) := by positivity
  have hden : ((4*k+1 : ℕ) : ℝ) ≤
      (((k+1 : ℕ) : ℝ)*((3*k+1 : ℕ) : ℝ)*((3*k+2 : ℕ) : ℝ)) := by
    push_cast
    nlinarith [sq_nonneg (k:ℝ), mul_nonneg (sq_nonneg (k:ℝ)) (Nat.cast_nonneg (α:=ℝ) k)]
  calc
    _ ≤ 2*((4*k).choose k : ℝ) := by
      apply (div_le_iff₀ hp).mpr
      exact mul_le_mul_of_nonneg_left hden (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (ordinary_binomial_growth k) (by norm_num)

/-- A fixed lower bound for log 2 (from log x≤x−1 at x=1/2). -/
theorem log_two_half_le : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,Real.log_inv] at h
  linarith

/-- A free-edge term d₁≤A q/log²(q+2) can be absorbed into an arbitrarily
small linear-in-q entropy contribution and a defect-dependent logarithmic
factor. Works for all nonnegative q,H. -/
theorem free_edge_log_sq_absorb {q H A d₁ : ℝ}
    (hq : 0 ≤ q) (hH : 0 ≤ H) (hA : 0 ≤ A) (hd : 0 ≤ d₁)
    (hfree : d₁ ≤ A*q/(Real.log (q+2))^2) :
    d₁*(Real.log (q+H+2))^2 ≤ 4*A*q+4*A*H*(Real.log (q+H+2))^2 := by
  have hqlog : (1/2 : ℝ) ≤ Real.log (q+2) := log_two_half_le.trans
    (Real.log_le_log (by norm_num) (by linarith))
  have hL : 0 ≤ Real.log (q+H+2) := Real.log_nonneg (by linarith)
  have hpq : 0 < (Real.log (q+2))^2 := by positivity
  have hfree' := (le_div_iff₀ hpq).mp hfree
  by_cases hh : H ≤ q
  · have hl : Real.log (q+H+2) ≤ 2*Real.log (q+2) := by
      calc
        _ ≤ Real.log (2*(q+2)) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2+Real.log (q+2) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ _ := by
          have hl2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ q+2)
          linarith
    have hs : (Real.log (q+H+2))^2 ≤ 4*(Real.log (q+2))^2 := by
      calc
        _ ≤ (2*Real.log (q+2))^2 := pow_le_pow_left₀ hL hl _
        _ = _ := by ring
    calc
      _ ≤ d₁*(4*(Real.log (q+2))^2) := mul_le_mul_of_nonneg_left hs hd
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 4*A) hH) (sq_nonneg (Real.log (q+H+2)))]
  · have hquarter : (1/4 : ℝ) ≤ (Real.log (q+2))^2 := by nlinarith
    have hd' : d₁ ≤ 4*A*q := by
      nlinarith [mul_le_mul_of_nonneg_left hquarter hd]
    have hd'' : d₁ ≤ 4*A*H := hd'.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hh) (by positivity))
    calc
      _ ≤ 4*A*H*(Real.log (q+H+2))^2 := mul_le_mul_of_nonneg_right hd'' (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Exact entropy slack at either critical coefficient. -/
theorem lm_entropy_slack {c : ℝ} (hc : 0 < c) (hs : c < lmCritical) :
    ∃ ν : ℝ, ordinaryBase < ν ∧ ν*c^2 < 1 := by
  have hr := (lm_subcritical_iff hc.le).mp hs
  obtain ⟨ε,hε,hlt⟩ := exists_entropy_slack (show 0 < ordinaryBase*c^2 by unfold ordinaryBase; positivity) hr
  refine ⟨ordinaryBase*Real.exp ε, ?_, ?_⟩
  · exact (lt_mul_iff_one_lt_right (by norm_num [ordinaryBase])).mpr (Real.one_lt_exp_iff.mpr hε)
  · calc _ = (ordinaryBase*c^2)*Real.exp ε := by ring
         _ < _ := hlt

theorem flag_entropy_slack {c : ℝ} (hc : 0 < c) (hs : c < flagCritical) :
    ∃ ν : ℝ, irreducibleBase < ν ∧ ν*c^3 < 1 := by
  have hr := (flag_subcritical_iff hc.le).mp hs
  obtain ⟨ε,hε,hlt⟩ := exists_entropy_slack (show 0 < irreducibleBase*c^3 by unfold irreducibleBase; positivity) hr
  refine ⟨irreducibleBase*Real.exp ε, ?_, ?_⟩
  · exact (lt_mul_iff_one_lt_right (by norm_num [irreducibleBase])).mpr (Real.one_lt_exp_iff.mpr hε)
  · calc _ = (irreducibleBase*c^3)*Real.exp ε := by ring
         _ < _ := hlt

end RandomThresholds
