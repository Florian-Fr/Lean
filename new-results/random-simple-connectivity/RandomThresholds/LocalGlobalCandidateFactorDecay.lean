import RandomThresholds.CandidateBinProbability
import RandomThresholds.LocalGlobalRootedOverhead

/-! The actual global candidate-bin positional factor, including
collection and allocation multiplicities, is still swallowed by the
sampling probability at either sharp scale. -/
set_option autoImplicit false
namespace RandomThresholds
open Filter Topology
noncomputable section

theorem candidateBinFactor_le_positional {ν A E C0 : ℝ} {C S K u v n : ℕ}
    (hν : 1≤ν) (_hA : 0≤A) (hA' : A≤Real.exp (E*smallBoundaryPenalty C0 n))
    (hS : S≤(crudeRoleCap C0 n)^u) (hK : K≤(crudeRoleCap C0 n)^v) :
    candidateBinFactor ν A C S K≤Real.exp
      ((E+4*Real.log ν+2*((C*(4*u+1)+3*(u+1)+(v+1):ℕ):ℝ))*smallBoundaryPenalty C0 n) := by
  let x := (crudeRoleCap C0 n:ℝ)+2
  let m := C*(4*u+1)+3*(u+1)+(v+1)
  have hx2 : 2≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) (crudeRoleCap C0 n)]
  have hx : 1≤x := by linarith
  have hx0 : 0<x := by linarith
  have hlog : (1/2:ℝ)≤Real.log x := log_two_half_le.trans (Real.log_le_log (by norm_num) hx2)
  have hlogν := Real.log_nonneg hν
  have hν0 : 0<ν := by linarith
  have hU : (Real.log x)^2=smallBoundaryPenalty C0 n := by
    simp only [x,crudeRoleCap,LocalGlobal.localChartCutoff,smallBoundaryPenalty,Nat.cast_mul]
  have hS' : (S:ℝ)≤x^u := by
    have h : (S:ℝ)≤(crudeRoleCap C0 n:ℝ)^u := by exact_mod_cast hS
    exact h.trans (pow_le_pow_left₀ (by positivity) (by dsimp [x]; linarith) _)
  have hK' : (K:ℝ)≤x^v := by
    have h : (K:ℝ)≤(crudeRoleCap C0 n:ℝ)^v := by exact_mod_cast hK
    exact h.trans (pow_le_pow_left₀ (by positivity) (by dsimp [x]; linarith) _)
  have hexp (b : ℕ) : x^b+1≤x^(b+1) := by
    rw [pow_succ]
    have hp : 1≤x^b := one_le_pow₀ hx
    nlinarith [mul_nonneg (show 0≤x-2 by linarith) (show 0≤x^b by positivity)]
  have hS1 : (S:ℝ)+1≤x^(u+1) := (add_le_add_left hS' _).trans (hexp u)
  have hK1 : (K:ℝ)+1≤x^(v+1) := (add_le_add_left hK' _).trans (hexp v)
  have hS4 : (S:ℝ)^4+1≤x^(4*u+1) := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤S by positivity) hS' 4
    rw [← pow_mul,mul_comm u 4] at h
    exact (add_le_add_left h _).trans (hexp (4*u))
  have hprod : ((S:ℝ)^4+1)^C*((S:ℝ)+1)^3*((K:ℝ)+1)≤x^m := by
    calc
      _≤(x^(4*u+1))^C*(x^(u+1))^3*(x^(v+1)) := by gcongr
      _=_ := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        dsimp [m]
        ring
  have hlogU : Real.log x≤2*smallBoundaryPenalty C0 n := by rw [← hU]; nlinarith
  have hU4 : (1/4:ℝ)≤ smallBoundaryPenalty C0 n := by rw [← hU]; nlinarith
  have hpow : x^m=Real.exp ((m:ℝ)*Real.log x) := by
    calc
      _=(Real.exp (Real.log x))^m := by rw [Real.exp_log hx0]
      _=_ := by rw [Real.exp_nat_mul]
  calc
    _≤ν*Real.exp (E*smallBoundaryPenalty C0 n)*x^m := by
      unfold candidateBinFactor
      calc
        _=ν*A*(((S:ℝ)^4+1)^C*((S:ℝ)+1)^3*((K:ℝ)+1)) := by ring
        _≤_ := mul_le_mul (mul_le_mul_of_nonneg_left hA' hν0.le) hprod (by positivity) (by positivity)
    _=Real.exp (Real.log ν+E*smallBoundaryPenalty C0 n+(m:ℝ)*Real.log x) := by
      rw [hpow,Real.exp_add,Real.exp_add,Real.exp_log hν0]
    _≤_ := by
      apply Real.exp_le_exp.mpr
      change _≤(E+4*Real.log ν+2*(m:ℝ))*smallBoundaryPenalty C0 n
      have h1 := mul_le_mul_of_nonneg_left hU4 hlogν
      have h2 := mul_le_mul_of_nonneg_left hlogU (Nat.cast_nonneg (α:=ℝ) m)
      nlinarith

theorem candidateBinFactor_scaledParam_tends_zero {ν E C0 c : ℝ} {d C u v : ℕ}
    (hν : 1≤ν) (hC0 : 0≤C0) (hd : 0<d) (hc : 0≤c) (hc1 : c≤1)
    (A : ℕ→ℝ) (S K : ℕ→ℕ)
    (hA : ∀ᶠ n in atTop, 0≤A n ∧ A n≤Real.exp (E*smallBoundaryPenalty C0 n))
    (hS : ∀ᶠ n in atTop,S n≤(crudeRoleCap C0 n)^u)
    (hK : ∀ᶠ n in atTop,K n≤(crudeRoleCap C0 n)^v) :
    Tendsto (fun n=>candidateBinFactor ν (A n) C (S n) (K n)*(scaledParam d c n:ℝ)) atTop (𝓝 0) := by
  let δ := 1/(2*(d:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hδ' : δ<1/(d:ℝ) := by
    dsimp [δ]
    exact div_lt_div_of_pos_left zero_lt_one hd0 (by linarith)
  have hh := eventually_positional_overhead_le_power
    (E+4*Real.log ν+2*((C*(4*u+1)+3*(u+1)+(v+1):ℕ):ℝ)) C0 δ hC0 hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (real_power_scaledParam_tends_zero hd hc hc1 hδ') ?_ ?_
  · filter_upwards [hA] with n hn
    have hA0 := hn.1
    have hν0 : 0≤ν := by linarith
    unfold candidateBinFactor
    exact mul_nonneg (by positivity) (scaledParam d c n).property.1
  · filter_upwards [hA,hS,hK,hh] with n hAn hSn hKn hhn
    exact mul_le_mul_of_nonneg_right ((candidateBinFactor_le_positional hν hAn.1 hAn.2 hSn hKn).trans hhn)
      (scaledParam d c n).property.1

theorem mergerCandidateBinFactor_scaledParam_tends_zero {ν ε C0 c ν' : ℝ}
    {d C K u v : ℕ} (hν : 1≤ν) (hν' : 1≤ν') (hε : 0<ε) (hC0 : 0≤C0)
    (hK : 1≤K) (hd : 0<d) (hc : 0≤c) (hc1 : c≤1)
    (S R J : ℕ→ℕ) (hS : ∀ᶠ n in atTop,S n≤crudeRoleCap C0 n)
    (hR : ∀ᶠ n in atTop,R n≤(crudeRoleCap C0 n)^u)
    (hJ : ∀ᶠ n in atTop,J n≤(crudeRoleCap C0 n)^v) :
    Tendsto (fun n=>candidateBinFactor ν' (mergerPositionalFactor ν ε K (S n)) C (R n) (J n)*
        (scaledParam d c n:ℝ)) atTop (𝓝 0) := by
  apply candidateBinFactor_scaledParam_tends_zero (E:=9*mergerEntropyConstant ν ε K)
    hν' hC0 hd hc hc1 _ R J _ hR hJ
  filter_upwards [hS] with n hn
  refine ⟨(mergerPositionalFactor_ge_one hν hε hK).trans' zero_le_one,?_⟩
  rw [← Real.exp_log (show 0<mergerPositionalFactor ν ε K (S n) by unfold mergerPositionalFactor; positivity)]
  exact Real.exp_le_exp.mpr (mergerPositionalFactor_actual_penalty hν hε hK hn)

#print axioms candidateBinFactor_scaledParam_tends_zero
#print axioms mergerCandidateBinFactor_scaledParam_tends_zero
end
end RandomThresholds
