import RandomThresholds.LocalGlobalRoleEntropy
import RandomThresholds.MarkedEntropyArithmetic

/-! Uniform reduction of the literal local atlas cardinality bound
to a sharp base and a positional role-cost exponent. These scalar
bounds apply to ordinary or marked local codes. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace RandomThresholds
noncomputable section

theorem atlas_count_scalar_bound {N ν : ℝ} (hν : 1≤ν)
    (q Q W J b D : ℕ) (hQ : Q≤q+D) (hW : Q-W≤D) (hJ : J≤D) (hb : b≤D)
    (hN : N≤((Q:ℝ)^2+1)^(Q-W)*ν^Q*
        (100*((Q:ℝ)+2)^18)^J*((Q:ℝ)+2)^(3*b)) :
    N≤ν^q*Real.exp ((D:ℝ)*(Real.log ν+30*(1+Real.log ((Q:ℝ)+2)))) := by
  let x := (Q:ℝ)+2
  have hx : 2≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) Q]
  have hx1 : 1≤x := by linarith
  have hlogx : 0≤Real.log x := Real.log_nonneg hx1
  have hQbase : (Q:ℝ)^2+1≤x^2 := by dsimp [x]; nlinarith
  have h100 : (100:ℝ)≤x^7 := by
    exact (by norm_num : (100:ℝ)≤2^7).trans (pow_le_pow_left₀ (by norm_num) hx 7)
  have hνQ : ν^Q≤ν^(q+D) := pow_le_pow_right₀ hν hQ
  have hE : ((Q:ℝ)^2+1)^(Q-W)≤x^(2*D) := by
    calc
      _ ≤ (x^2)^(Q-W) := pow_le_pow_left₀ (by positivity) hQbase _
      _ ≤ (x^2)^D := pow_le_pow_right₀ (one_le_pow₀ hx1) hW
      _ = _ := by rw [← pow_mul]
  have hM : (100*x^18)^J≤x^(25*D) := by
    calc
      _ ≤ (x^25)^J := by
        apply pow_le_pow_left₀ (by positivity)
        have h := mul_le_mul_of_nonneg_right h100 (by positivity : 0≤x^18)
        exact h.trans_eq (by rw [← pow_add])
      _ ≤ (x^25)^D := pow_le_pow_right₀ (one_le_pow₀ hx1) hJ
      _ = _ := by rw [← pow_mul]
  have hB : x^(3*b)≤x^(3*D) := pow_le_pow_right₀ hx1 (Nat.mul_le_mul_left _ hb)
  have hExp : ν^D*x^(30*D) ≤ Real.exp ((D:ℝ)*(Real.log ν+30*(1+Real.log x))) := by
    have hν0 : 0<ν := by linarith
    have hx0 : 0<x := by linarith
    rw [← Real.exp_log (show 0<ν^D*x^(30*D) by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow]
    push_cast
    nlinarith
  calc
    _ ≤ x^(2*D)*ν^(q+D)*x^(25*D)*x^(3*D) := by
      apply hN.trans
      exact mul_le_mul (mul_le_mul (mul_le_mul hE hνQ (by positivity) (by positivity)) hM (by positivity) (by positivity)) hB (by positivity) (by positivity)
    _ = ν^q*(ν^D*x^(30*D)) := by
      rw [pow_add]
      calc
        _ = ν^q*(ν^D*(x^(2*D)*x^(25*D)*x^(3*D))) := by ring
        _ = _ := by rw [← pow_add,← pow_add,show 2*D+25*D+3*D=30*D by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)

theorem atlas_role_log_bound {Q cap k : ℕ} {κ : ℝ} (hκ : 0≤κ)
    (hQ : (Q:ℝ)≤κ*((cap:ℝ)+2)^k) :
    (1+Real.log ((Q:ℝ)+2))^2≤
      (2*(1+Real.log (κ+2))+(k:ℝ))^2*(Real.log ((cap:ℝ)+2))^2 := by
  let x := (cap:ℝ)+2
  have hx : 2≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) cap]
  have hx1 : 1≤x := by linarith
  have hx0 : 0<x := by linarith
  have h1 : (1/2:ℝ)≤Real.log x := log_two_half_le.trans (Real.log_le_log (by norm_num) hx)
  have hlogκ : 0≤Real.log (κ+2) := Real.log_nonneg (by linarith)
  have h : (Q:ℝ)+2≤(κ+2)*x^k := by
    have hp : 1≤x^k := one_le_pow₀ hx1
    linarith
  have hl : Real.log ((Q:ℝ)+2)≤Real.log (κ+2)+(k:ℝ)*Real.log x := by
    calc
      _ ≤ Real.log ((κ+2)*x^k) := Real.log_le_log (by positivity) h
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have ht : 0≤1+Real.log ((Q:ℝ)+2) := by
    linarith [Real.log_nonneg (show 1≤(Q:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) Q])]
  have hb : 1+Real.log ((Q:ℝ)+2)≤(2*(1+Real.log (κ+2))+(k:ℝ))*Real.log x := by
    nlinarith [mul_nonneg hlogκ (show 0≤Real.log x-1/2 by linarith)]
  calc
    _ ≤ ((2*(1+Real.log (κ+2))+(k:ℝ))*Real.log x)^2 := pow_le_pow_left₀ ht hb _
    _ = _ := by rw [mul_pow]

/-- The fixed exponential factor from the bounded role slack is
absorbed into the same logarithmic cost. -/
theorem atlas_count_scalar_uniform {N ν : ℝ} (hν : 1≤ν)
    (q Q W J b D : ℕ) (hQ : Q≤q+D) (hW : Q-W≤D) (hJ : J≤D) (hb : b≤D)
    (hN : N≤((Q:ℝ)^2+1)^(Q-W)*ν^Q*
      (100*((Q:ℝ)+2)^18)^J*((Q:ℝ)+2)^(3*b)) :
    N≤ν^q*Real.exp ((30+Real.log ν)*(D:ℝ)*(1+Real.log ((Q:ℝ)+2))) := by
  refine (atlas_count_scalar_bound hν q Q W J b D hQ hW hJ hb hN).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlogν : 0≤Real.log ν := Real.log_nonneg hν
  have hlogQ : 0≤Real.log ((Q:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
  nlinarith [mul_nonneg (show (0:ℝ)≤D by positivity) (mul_nonneg hlogν hlogQ)]

#print axioms atlas_count_scalar_bound
#print axioms atlas_role_log_bound
#print axioms atlas_count_scalar_uniform
end
end RandomThresholds
