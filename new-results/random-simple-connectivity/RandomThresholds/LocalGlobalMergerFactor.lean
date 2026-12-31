import RandomThresholds.LocalGlobalMergerAtlasEntropy
import RandomThresholds.LocalGlobalCrudeSparseSum

/-! The actual uniform positional factor for the finite local merger
atlas is sublogarithmic in the literal original-role cutoff. -/
set_option autoImplicit false
namespace RandomThresholds
open Filter Topology
noncomputable section

theorem mergerPositionalFactor_log_le {ν ε : ℝ} (hν : 1≤ν) (hε : 0<ε)
    {K S cap : ℕ} (hK : 1≤K) (hcap : S≤cap) :
    Real.log (mergerPositionalFactor ν ε K S)≤
      9*mergerEntropyConstant ν ε K*(Real.log ((cap:ℝ)+2))^2 := by
  have h : ((S+S^3:ℕ):ℝ)+2≤((cap:ℝ)+2)^3 := by
    have hS : (S:ℝ)≤cap := by exact_mod_cast hcap
    push_cast
    calc
      _≤(cap:ℝ)+(cap:ℝ)^3+2 := by gcongr
      _≤_ := by nlinarith [Nat.cast_nonneg (α:=ℝ) cap, sq_nonneg (cap:ℝ)]
  have hlog := Real.log_le_log (show 0<((S+S^3:ℕ):ℝ)+2 by positivity) h
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlog0 : 0≤Real.log (((S+S^3:ℕ):ℝ)+2) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α:=ℝ) (S+S^3)])
  have hlog' : Real.log (((S+S^3:ℕ):ℝ)+2)≤3*Real.log ((cap:ℝ)+2) := by simpa only [Nat.cast_add,Nat.cast_pow] using hlog
  have h2 := pow_le_pow_left₀ hlog0 hlog' 2
  have hC := (mergerEntropyConstant_pos hν hε hK).le
  unfold mergerPositionalFactor
  rw [Real.log_exp]
  exact (mul_le_mul_of_nonneg_left h2 hC).trans_eq (by ring)

theorem mergerPositionalFactor_actual_penalty {ν ε C0 : ℝ} (hν : 1≤ν) (hε : 0<ε)
    {K S n : ℕ} (hK : 1≤K) (hcap : S≤crudeRoleCap C0 n) :
    Real.log (mergerPositionalFactor ν ε K S)≤
      9*mergerEntropyConstant ν ε K*smallBoundaryPenalty C0 n := by
  have h := mergerPositionalFactor_log_le hν hε hK hcap
  simpa only [crudeRoleCap,LocalGlobal.localChartCutoff,smallBoundaryPenalty,Nat.cast_mul] using h

theorem mergerPositionalFactor_over_log_tends_zero {ν ε C0 : ℝ}
    (hν : 1≤ν) (hε : 0<ε) (hC0 : 0≤C0) {K : ℕ} (hK : 1≤K)
    (S : ℕ→ℕ) (hcap : ∀ᶠ n in atTop,S n≤crudeRoleCap C0 n) :
    Tendsto (fun n : ℕ => Real.log (mergerPositionalFactor ν ε K (S n))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := (smallBoundaryPenalty_over_log_tends_zero C0 hC0).const_mul
    (9*mergerEntropyConstant ν ε K)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (mergerPositionalFactor_ge_one hν hε hK)) (by linarith)
  · filter_upwards [hcap,hlog.eventually_ge_atTop 1] with n hn hln
    have h := mergerPositionalFactor_actual_penalty hν hε hK hn
    exact (div_le_div_of_nonneg_right h (by linarith : 0≤Real.log (n:ℝ))).trans_eq (by ring)

#print axioms mergerPositionalFactor_actual_penalty
#print axioms mergerPositionalFactor_over_log_tends_zero
end
end RandomThresholds
