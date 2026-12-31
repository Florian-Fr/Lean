import RandomThresholds.LocalGlobalSharpBinConnectors

/-! Global expected number of rooted filling codes, as in the
manuscript: an actual fixed support defect k0=7 (flag) or k0=5 (LM)
costs n^(k0/a), with summable sharp-base and excess-test factors.
No per-root unweighted code count or independent root choice is
needed. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

def rootedWeightedTerm (a ρ c C D k0 L U : ℝ) (q h : ℕ) : ℝ :=
  Real.exp ((q:ℝ)*Real.log ρ+((k0-h)/a)*L+(-k0+h)*Real.log c+
    D*(Real.log ((q:ℝ)+2))^2+C*(h:ℝ)*U)

def rootedWeightedSum (a ρ c C D k0 L U : ℝ) (Q H : ℕ) : ℝ :=
  ∑ q ∈ range Q, ∑ h ∈ range H, rootedWeightedTerm a ρ c C D k0 L U q h

theorem uniform_marked_type_le {ρ D : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (hD : 0≤D) :
    ∃ b : ℝ, 0≤b ∧ ∀ q : ℕ, D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q+b := by
  obtain ⟨q₀,hq₀⟩ := eventually_marked_type_le hρ hρ1 hD
  let b := D*(Real.log ((q₀:ℝ)+2))^2
  have hb : 0≤b := by dsimp [b]; positivity
  refine ⟨b,hb,?_⟩
  intro q
  by_cases hq : q₀≤q
  · exact (hq₀ q hq).trans (by linarith)
  · have hq' : (q:ℝ)≤q₀ := by exact_mod_cast (by omega : q≤q₀)
    have hl := Real.log_le_log (by positivity : 0<(q:ℝ)+2) (by linarith : (q:ℝ)+2≤(q₀:ℝ)+2)
    have hsq := (sq_le_sq₀ (Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) q; linarith : 1≤(q:ℝ)+2))
      (Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) q₀; linarith : 1≤(q₀:ℝ)+2))).mpr hl
    have h := mul_le_mul_of_nonneg_left hsq hD
    dsimp [b]
    have hneg : 0≤ -(Real.log ρ)/4*(q:ℝ) :=
      mul_nonneg (by linarith [Real.log_neg hρ hρ1]) (by positivity)
    linarith

theorem rootedWeightedTerm_le {a ρ c C D k0 L U b : ℝ}
    (ha : 0<a) (_hρ : 0<ρ) (_hρ1 : ρ<1) (hk0 : 0≤k0)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (hmark : ∀ q : ℕ, D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q+b)
    (q h : ℕ) :
    rootedWeightedTerm a ρ c C D k0 L U q h ≤
      Real.exp (3*Real.log ρ/4)^q * Real.exp (-L/(2*a))^h *
      Real.exp (b+k0*|Real.log c|) * Real.exp ((k0/a)*L) := by
  have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c)) hk0
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log c)) (by positivity : 0≤(h:ℝ))
  have h3 := mul_le_mul_of_nonneg_left hOver (by positivity : 0≤(h:ℝ))
  have h4 := hmark q
  have ha' : a≠0 := ha.ne'
  have hD : ((k0-(h:ℝ))/a)*L = (k0/a)*L - (h:ℝ)*L/a := by field_simp
  have hE : (h:ℝ)*(-L/(2*a)) = -(h:ℝ)*L/a/2 := by field_simp
  have hF : (h:ℝ)*(L/(2*a)) = (h:ℝ)*L/a/2 := by field_simp
  rw [hF] at h3
  simp only [rootedWeightedTerm,← Real.exp_nat_mul,← Real.exp_add]
  rw [hD,hE]
  apply Real.exp_le_exp.mpr
  ring_nf at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem rootedWeightedSum_nonneg (a ρ c C D k0 L U : ℝ) (Q H : ℕ) :
    0≤rootedWeightedSum a ρ c C D k0 L U Q H := by
  unfold rootedWeightedSum
  exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun h _ => Real.exp_nonneg _

theorem rootedWeightedSum_le {a ρ c C D k0 L U b : ℝ}
    (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (hk0 : 0≤k0)
    (hL : 2*a*Real.log 2≤L)
    (hOver : C*U+|Real.log c|≤L/(2*a))
    (hmark : ∀ q : ℕ, D*(Real.log ((q:ℝ)+2))^2≤ -(Real.log ρ)/4*q+b)
    (Q H : ℕ) :
    rootedWeightedSum a ρ c C D k0 L U Q H≤
      (2/(1-Real.exp (3*Real.log ρ/4)))*Real.exp (b+k0*|Real.log c|)*Real.exp ((k0/a)*L) := by
  let s := Real.exp (3*Real.log ρ/4)
  let t := Real.exp (-L/(2*a))
  let z := Real.exp (b+k0*|Real.log c|)
  let w := Real.exp ((k0/a)*L)
  have hs : s<1 := Real.exp_lt_one_iff.mpr (by linarith [Real.log_neg hρ hρ1])
  have ht : t≤1/2 := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ (show 0<2*a by positivity)).mpr (by linarith : Real.log 2*(2*a)≤L)
    simpa only [neg_div] using neg_le_neg this
  have hs0 : 0 ≤ s := Real.exp_nonneg _
  have ht0 : 0 ≤ t := Real.exp_nonneg _
  have hS := geom_sum_range_le_inv hs0 hs Q
  have hT : ∑ h∈range H,t^h≤2 := (geom_sum_range_le_inv ht0 (by linarith) H).trans
    ((div_le_iff₀ (by linarith : 0<1-t)).mpr (by linarith))
  unfold rootedWeightedSum
  calc
    _ ≤ ∑ q∈range Q,∑ h∈range H,s^q*t^h*z*w :=
      sum_le_sum fun q _ => sum_le_sum fun h _ => rootedWeightedTerm_le ha hρ hρ1 hk0 hOver hmark q h
    _ = (∑ q∈range Q,s^q)*(∑ h∈range H,t^h)*z*w := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ (1/(1-s))*2*z*w := by gcongr
    _ = _ := by change _ = 2/(1-s)*z*w; ring

/-- The fixed-root-support-defect expectation is o(n^P) for every
P>k0/a, exactly giving the flag 7/3 versus 8/3 and LM 5/2 versus 3
comparisons. -/
theorem rootedWeightedSum_normalized_tends_zero (a ρ c C D k0 P C0 : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (hD : 0≤D) (hk0 : 0≤k0)
    (hP : k0/a<P) (hC0 : 0≤C0) (Q H : ℕ→ℕ) :
    Tendsto (fun n : ℕ => rootedWeightedSum a ρ c C D k0 (Real.log (n:ℝ))
      (smallBoundaryPenalty C0 n) (Q n) (H n)/(n:ℝ)^P) atTop (𝓝 0) := by
  obtain ⟨b,hb,hmark⟩ := uniform_marked_type_le hρ hρ1 hD
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall' := (smallBoundaryPenalty_over_log_tends_zero C0 hC0).const_mul C
  rw [mul_zero] at hsmall'
  have hε : 0<1/(4*a) := by positivity
  have hOver : ∀ᶠ n : ℕ in atTop,
      C*smallBoundaryPenalty C0 n+|Real.log c|≤Real.log (n:ℝ)/(2*a) := by
    filter_upwards [hsmall'.eventually_le_const hε,hlog.eventually_ge_atTop (4*a*|Real.log c|+1),
      hlog.eventually_ge_atTop 1] with n hn hbig hp
    have hp' : 0<Real.log (n:ℝ) := by linarith
    rw [← mul_div_assoc] at hn
    have h1 := (div_le_iff₀ hp').mp hn
    have h2 : |Real.log c|≤Real.log (n:ℝ)/(4*a) :=
      (le_div_iff₀ (by positivity : 0<4*a)).mpr (by linarith)
    rw [show 1/(4*a)*Real.log (n:ℝ)=Real.log (n:ℝ)/(4*a) by ring] at h1
    calc
      _ ≤ Real.log (n:ℝ)/(4*a)+Real.log (n:ℝ)/(4*a) := add_le_add h1 h2
      _ = _ := by field_simp <;> ring
  let K := (2/(1-Real.exp (3*Real.log ρ/4)))*Real.exp (b+k0*|Real.log c|)
  have hbot : Tendsto (fun n : ℕ => (k0/a-P)*Real.log (n:ℝ)) atTop atBot :=
    hlog.const_mul_atTop_of_neg (sub_neg.mpr hP)
  have hlim := (Real.tendsto_exp_atBot.comp hbot).const_mul K
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => div_nonneg (rootedWeightedSum_nonneg a ρ c C D k0 _ _ _ _)
      (Real.rpow_nonneg (by positivity) _)) ?_
  filter_upwards [eventually_ge_atTop 1,hlog.eventually_ge_atTop (2*a*Real.log 2),hOver] with n hn hL hO
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ (K*Real.exp ((k0/a)*Real.log (n:ℝ)))/(n:ℝ)^P :=
      div_le_div_of_nonneg_right (rootedWeightedSum_le ha hρ hρ1 hk0 hL hO hmark _ _)
        (Real.rpow_nonneg hn0.le _)
    _ = _ := by
      rw [Real.rpow_def_of_pos hn0,mul_div_assoc,← Real.exp_sub]
      change _ = K*Real.exp ((k0/a-P)*Real.log (n:ℝ))
      congr 2
      ring

/-- Exact weighted fixed-defect bin from real p and natural test count.
Here m+k0=a q+H, so negative differences never truncate. -/
theorem rootedWeightedTerm_eq_actual {a n q h m k0 : ℕ} {ν c C D U : ℝ}
    (ha : 0<a) (hn : 1≤n) (hν : 0<ν) (hc : 0<c) (hc1 : c≤1)
    (hm : m+k0=a*q+h) :
    (n:ℝ)^q*ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+C*(h:ℝ)*U)*
      (scaledParam a c n:ℝ)^m =
      rootedWeightedTerm a (ν*c^a) c C D k0 (Real.log (n:ℝ)) U q h := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  rw [scaledParam_coe hn hc.le hc1]
  have hp : 0<c*(n:ℝ)^(-(1/(a:ℝ))) := by positivity
  have hprod : 0 < (n:ℝ)^q*ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+C*(h:ℝ)*U)*
      (c*(n:ℝ)^(-(1/(a:ℝ))))^m := by positivity
  rw [← Real.exp_log hprod]
  unfold rootedWeightedTerm
  congr 1
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,
    Real.log_pow,Real.log_mul hc.ne' (by positivity),Real.log_rpow hn0,
    Real.log_mul hν.ne' (by positivity),Real.log_pow]
  have hm' : (m:ℝ)+k0=a*q+h := by exact_mod_cast hm
  have ha' : (a:ℝ)≠0 := ha0.ne'
  have hmEq : (m:ℝ)=(a:ℝ)*q+h-k0 := by linarith
  rw [hmEq]
  field_simp
  ring

#print axioms uniform_marked_type_le
#print axioms rootedWeightedSum_le
#print axioms rootedWeightedSum_normalized_tends_zero
#print axioms rootedWeightedTerm_eq_actual
end RandomThresholds
