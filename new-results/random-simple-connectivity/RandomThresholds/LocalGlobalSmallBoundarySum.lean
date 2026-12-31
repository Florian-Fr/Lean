import RandomThresholds.QuasiPolylog

/-! Sharp-base small-boundary exclusion (Proposition 3(3)).
The finite triple sum is bounded uniformly in all three cutoffs,
once q exceeds a fixed constant times (j+1) log n. The coefficient
of q retains the sharp subcritical base; all positional losses and
surplus-test losses are separately accounted. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

def smallBoundaryWeight (a ρ c C L U : ℝ) (q j h : ℕ) : ℝ :=
  Real.exp ((q:ℝ)*Real.log ρ +
    (((j:ℝ)+a-h)/a)*L + (-(j:ℝ)-a+h)*Real.log c + C*((j:ℝ)+h+1)*U)

def smallBoundaryCut (ρ L : ℝ) (q j : ℕ) : Prop :=
  (7 / (-Real.log ρ))*((j:ℝ)+1)*L ≤ q

open Classical in
def smallBoundaryTerm (a ρ c C L U : ℝ) (q j h : ℕ) : ℝ :=
  if smallBoundaryCut ρ L q j then smallBoundaryWeight a ρ c C L U q j h else 0

def smallBoundarySum (a ρ c C L U : ℝ) (Q J H : ℕ) : ℝ :=
  ∑ q ∈ range Q, ∑ j ∈ range J, ∑ h ∈ range H,
    smallBoundaryTerm a ρ c C L U q j h

theorem smallBoundaryWeight_le {a ρ c C L U : ℝ}
    (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (q j h : ℕ) (hcut : smallBoundaryCut ρ L q j) :
    smallBoundaryWeight a ρ c C L U q j h ≤
      Real.exp (Real.log ρ/2)^q * Real.exp (-2*L)^j *
      Real.exp (-L/(2*a))^h * Real.exp (-2*L) := by
  have ha0 : 0 < a := by linarith
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hh : 0 ≤ (h:ℝ) := by positivity
  have hq : 0 ≤ (q:ℝ) := by positivity
  have hrlog := Real.log_neg hρ hρ1
  have hcut' : 7*((j:ℝ)+1)*L ≤ (-Real.log ρ)*(q:ℝ) := by
    unfold smallBoundaryCut at hcut
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hcut
    exact mul_comm (q:ℝ) (-Real.log ρ) ▸ (div_le_iff₀ (neg_pos.mpr hrlog)).mp hcut
  have hja : (j:ℝ)+1 ≤ (j:ℝ)+a := by linarith
  have hAbs : (-(j:ℝ)-a+h)*Real.log c + C*((j:ℝ)+h+1)*U ≤
      ((j:ℝ)+a+h)*(C*U+|Real.log c|) := by
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c)) (show 0≤(j:ℝ)+a by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (Real.log c)) hh
    have h₃ := mul_le_mul_of_nonneg_right (show (j:ℝ)+h+1 ≤ (j:ℝ)+a+h by linarith)
      (mul_nonneg hC hU)
    nlinarith
  have hOver' := mul_le_mul_of_nonneg_left hOver (show 0≤(j:ℝ)+a+h by positivity)
  have hja' : ((j:ℝ)+a)/a ≤ (j:ℝ)+1 := by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_nonneg hj (sub_nonneg.mpr ha)]
  have h₄ := mul_le_mul_of_nonneg_right hja' hL
  simp only [smallBoundaryWeight,← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha' : a ≠ 0 := ne_of_gt ha0
  have hOver'' : ((j:ℝ)+a+h)*(C*U+|Real.log c|) ≤
      (((j:ℝ)+a)/a)*L/2 + (h:ℝ)*L/a/2 :=
    hOver'.trans_eq (by field_simp)
  have hD : (((j:ℝ)+a-h)/a)*L =
      (((j:ℝ)+a)/a)*L - (h:ℝ)*L/a := by field_simp
  rw [hD]
  have hE : (h:ℝ)*(-L/(2*a)) = -(h:ℝ)*L/a/2 := by field_simp
  rw [hE]
  have hBig := hAbs.trans hOver''
  ring_nf at hBig hcut' h₄ ⊢
  linarith only [hBig,hcut',h₄]

theorem smallBoundaryTerm_le {a ρ c C L U : ℝ}
    (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (q j h : ℕ) :
    smallBoundaryTerm a ρ c C L U q j h ≤
      Real.exp (Real.log ρ/2)^q * Real.exp (-2*L)^j *
      Real.exp (-L/(2*a))^h * Real.exp (-2*L) := by
  classical
  unfold smallBoundaryTerm
  split
  · exact smallBoundaryWeight_le ha hρ hρ1 hC hL hU hOver q j h ‹_›
  · positivity

theorem smallBoundaryTerm_nonneg (a ρ c C L U : ℝ) (q j h : ℕ) :
    0 ≤ smallBoundaryTerm a ρ c C L U q j h := by
  classical
  unfold smallBoundaryTerm
  split <;> simp [smallBoundaryWeight,Real.exp_nonneg]

theorem smallBoundarySum_nonneg (a ρ c C L U : ℝ) (Q J H : ℕ) :
    0 ≤ smallBoundarySum a ρ c C L U Q J H := by
  unfold smallBoundarySum
  exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun h _ => smallBoundaryTerm_nonneg a ρ c C L U q j h

theorem geom_sum_range_le_inv {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ i ∈ range N, t^i ≤ 1/(1-t) := by
  have h : 0 < 1-t := sub_pos.mpr ht1
  have hs : (∑ i ∈ range N, t^i)*(1-t) = 1-t^N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  exact (le_div_iff₀ h).mpr (hs ▸ sub_le_self _ (pow_nonneg ht _))

theorem smallBoundarySum_le {a ρ c C L U : ℝ}
    (ha : 1 ≤ a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hL : 2*a*Real.log 2 ≤ L)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (Q J H : ℕ) :
    smallBoundarySum a ρ c C L U Q J H ≤
      (4/(1-Real.exp (Real.log ρ/2)))*Real.exp (-2*L) := by
  have ha0 : 0 < a := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 2*a*Real.log 2).trans hL
  let s := Real.exp (Real.log ρ/2)
  let t := Real.exp (-2*L)
  let u := Real.exp (-L/(2*a))
  have hs : s < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.log_neg hρ hρ1])
  have ht : t ≤ 1/2 := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hlog2.le]
  have hu : u ≤ 1/2 := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ (show 0<2*a by positivity)).mpr (by linarith : Real.log 2*(2*a) ≤ L)
    simpa only [neg_div] using neg_le_neg this
  have hs0 : 0 ≤ s := Real.exp_nonneg _
  have ht0 : 0 ≤ t := Real.exp_nonneg _
  have hu0 : 0 ≤ u := Real.exp_nonneg _
  have hS := geom_sum_range_le_inv hs0 hs Q
  have hT : ∑ j ∈ range J, t^j ≤ 2 := (geom_sum_range_le_inv ht0 (by linarith) J).trans
    ((div_le_iff₀ (by linarith : 0<1-t)).mpr (by linarith))
  have hU' : ∑ h ∈ range H, u^h ≤ 2 := (geom_sum_range_le_inv hu0 (by linarith) H).trans
    ((div_le_iff₀ (by linarith : 0<1-u)).mpr (by linarith))
  unfold smallBoundarySum
  calc
    _ ≤ ∑ q ∈ range Q, ∑ j ∈ range J, ∑ h ∈ range H, s^q*t^j*u^h*t :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun h _ => smallBoundaryTerm_le ha hρ hρ1 hC hL0 hU hOver q j h
    _ = (∑ q ∈ range Q, s^q)*(∑ j ∈ range J, t^j)*(∑ h ∈ range H, u^h)*t := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      calc
        _ = ∑ q ∈ range Q, ∑ h ∈ range H, ∑ j ∈ range J, s^q*t^j*u^h*t := by
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
        _ = ∑ h ∈ range H, ∑ q ∈ range Q, ∑ j ∈ range J, s^q*t^j*u^h*t := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro h _
          exact Finset.sum_comm
    _ ≤ (1/(1-s))*2*2*t := by gcongr
    _ = _ := by change _ = 4/(1-s)*t; ring

theorem smallBoundarySum_tends_zero (a ρ c C : ℝ) (ha : 1 ≤ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (U : ℕ → ℝ) (hU : ∀ᶠ n in atTop, 0 ≤ U n)
    (hsmall : Tendsto (fun n : ℕ => U n/Real.log (n:ℝ)) atTop (𝓝 0))
    (Q J H : ℕ → ℕ) :
    Tendsto (fun n : ℕ => smallBoundarySum a ρ c C (Real.log (n:ℝ)) (U n) (Q n) (J n) (H n))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog' : Tendsto (fun n : ℕ => Real.exp (-2*Real.log (n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hlog.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have hsmall' := hsmall.const_mul C
  rw [mul_zero] at hsmall'
  have ha0 : 0 < a := by linarith
  have hε : 0 < 1/(4*a) := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop, C*U n+|Real.log c| ≤ Real.log (n:ℝ)/(2*a) := by
    filter_upwards [hsmall'.eventually_le_const hε,hlog.eventually_ge_atTop (4*a*|Real.log c|+1),
      hlog.eventually_ge_atTop 1] with n hn hbig hp
    have hp' : 0 < Real.log (n:ℝ) := by linarith
    rw [← mul_div_assoc] at hn
    have h1 := (div_le_iff₀ hp').mp hn
    have h2 : |Real.log c| ≤ Real.log (n:ℝ)/(4*a) :=
      (le_div_iff₀ (by positivity : 0<4*a)).mpr (by linarith)
    have he : 1/(4*a)*Real.log (n:ℝ) = Real.log (n:ℝ)/(4*a) := by ring
    rw [he] at h1
    calc
      _ ≤ Real.log (n:ℝ)/(4*a) + Real.log (n:ℝ)/(4*a) := add_le_add h1 h2
      _ = _ := by field_simp <;> ring
  have hlim := hlog'.const_mul (4/(1-Real.exp (Real.log ρ/2)))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => smallBoundarySum_nonneg a ρ c C _ _ _ _ _)
    (by
      filter_upwards [hU,hlog.eventually_ge_atTop (2*a*Real.log 2),hbound] with n hn hL hO
      exact smallBoundarySum_le ha hρ hρ1 hC hn hL hO _ _ _)

theorem smallBoundarySum_loglog_tends_zero (a ρ c C : ℝ) (ha : 1≤a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C) (Q J H : ℕ → ℕ) :
    Tendsto (fun n : ℕ => smallBoundarySum a ρ c C (Real.log (n:ℝ))
      ((Real.log (Real.log (n:ℝ)))^2) (Q n) (J n) (H n)) atTop (𝓝 0) :=
  smallBoundarySum_tends_zero a ρ c C ha hρ hρ1 hC _
    (Eventually.of_forall fun _ => sq_nonneg _) loglog_sq_over_log_tends_zero Q J H

/-- The manuscript's literal positional penalty with M=ceil(log n)^30
and v0=ceil(C0 log n) is sublogarithmic, not merely subpolynomial
after exponentiating. -/
def smallBoundaryPenalty (C0 : ℝ) (n : ℕ) : ℝ :=
  (Real.log ((⌈(Real.log (n:ℝ))^30⌉₊:ℝ)*(⌈C0*Real.log (n:ℝ)⌉₊:ℝ)+2))^2

theorem smallBoundaryPenalty_over_log_tends_zero (C0 : ℝ) (hC0 : 0≤C0) :
    Tendsto (fun n : ℕ => smallBoundaryPenalty C0 n/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := loglog_sq_over_log_tends_zero.const_mul ((33:ℝ)^2)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
    exact div_nonneg (sq_nonneg _) (by linarith)
  · filter_upwards [hlog.eventually_ge_atTop (2*(C0+2))] with n hn
    let L := Real.log (n:ℝ)
    have hL : 1 ≤ L := by dsimp [L]; linarith
    have hL0 : 0 < L := by linarith
    have h30 : (1:ℝ) ≤ L^30 := one_le_pow₀ hL
    have h31 : (1:ℝ) ≤ L^31 := one_le_pow₀ hL
    have hM : (⌈L^30⌉₊:ℝ) ≤ 2*L^30 :=
      (Nat.ceil_lt_add_one (pow_nonneg hL0.le _)).le.trans (by linarith)
    have hv : (⌈C0*L⌉₊:ℝ) ≤ (C0+1)*L :=
      (Nat.ceil_lt_add_one (mul_nonneg hC0 hL0.le)).le.trans (by nlinarith)
    have hprod : (⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ) ≤ (2*L^30)*((C0+1)*L) :=
      mul_le_mul hM hv (by positivity) (by positivity)
    have hL2 : 2*(C0+2) ≤ L^2 := by
      have hll : 2*(C0+2) ≤ L := hn
      nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    have hprod' : (⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ)+2 ≤ L^33 := by
      calc
        _ ≤ (2*L^30)*((C0+1)*L)+2 := by linarith
        _ ≤ (2*L^30)*((C0+1)*L)+2*L^31 := by linarith
        _ = (2*(C0+2))*L^31 := by ring
        _ ≤ L^2*L^31 := mul_le_mul_of_nonneg_right hL2 (by positivity)
        _ = L^33 := by ring
    have hg0 : (1:ℝ) ≤ (⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ)+2 := by
      have hnon : 0 ≤ (⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ) := by positivity
      linarith
    have hlogg := Real.log_le_log (by linarith : 0<(⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ)+2) hprod'
    rw [Real.log_pow] at hlogg
    norm_num at hlogg
    have hs := (sq_le_sq₀ (Real.log_nonneg hg0)
      (mul_nonneg (by norm_num : (0:ℝ)≤33) (Real.log_nonneg hL))).mpr hlogg
    change (Real.log ((⌈L^30⌉₊:ℝ)*(⌈C0*L⌉₊:ℝ)+2))^2/L ≤ _
    exact (div_le_div_of_nonneg_right hs hL0.le).trans_eq (by dsimp [L]; ring)

theorem smallBoundarySum_actual_penalty_tends_zero (a ρ c C C0 : ℝ) (ha : 1≤a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C) (hC0 : 0≤C0) (Q J H : ℕ→ℕ) :
    Tendsto (fun n : ℕ => smallBoundarySum a ρ c C (Real.log (n:ℝ))
      (smallBoundaryPenalty C0 n) (Q n) (J n) (H n)) atTop (𝓝 0) :=
  smallBoundarySum_tends_zero a ρ c C ha hρ hρ1 hC _
    (Eventually.of_forall fun _ => sq_nonneg _) (smallBoundaryPenalty_over_log_tends_zero C0 hC0)
    Q J H

#print axioms smallBoundaryPenalty_over_log_tends_zero
#print axioms smallBoundarySum_actual_penalty_tends_zero
#print axioms smallBoundaryWeight_le
#print axioms smallBoundarySum_le
#print axioms smallBoundarySum_loglog_tends_zero
end RandomThresholds
