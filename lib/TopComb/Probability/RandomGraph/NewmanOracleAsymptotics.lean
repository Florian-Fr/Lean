module

public import TopComb.Probability.RandomGraph.NewmanFirstMoment
public import TopComb.Probability.RandomGraph.DeferredOracleGrowth
public import TopComb.Probability.RandomGraph.SubcriticalPeeling
public import TopComb.Probability.RandomGraph.NewmanOracleProbability

/-! # Explicit asymptotic scales for the capped Newman oracle

Choose a logarithmic degree cap, a double-logarithmic witness depth,
and the resulting deterministic oracle-growth bound. These definitions
will instantiate the numerical error budgets of the finite exploration.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory SimpleGraph unitInterval Finset
open scoped NNReal

namespace TopComb.RandomGraph

/-- The coface cap, chosen so that `2^(D+1) ≥ n^(d+2)`. -/
def oracleDegreeCap (d n : ℕ) : ℕ :=
  ⌈((d+2 : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log 2⌉₊

/-- Witness depth after the finite subcritical entry time `N`. -/
def oracleWitnessDepth (d N n : ℕ) : ℕ :=
  N + ⌈2 * Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ)⌉₊

/-- Number of completed exploration rounds. -/
def oracleRoundCap (S d N n : ℕ) : ℕ :=
  (2*S+3)*(oracleWitnessDepth d N n+1)

/-- A logarithmic upper bound (constant factor independent of n). -/
def LogCap (B : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤ C*Real.log (n : ℝ)

/-- A double-logarithmic upper bound. -/
def LoglogCap (B : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (B n : ℝ) ≤ C*Real.log (Real.log (n : ℝ))

theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_loglog_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

theorem logCap_oracleDegreeCap (d : ℕ) : LogCap (oracleDegreeCap d) := by
  let c : ℝ := ((d+2 : ℕ) : ℝ)/Real.log 2
  have hc : 0 < c := div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨c+1,by linarith,?_⟩
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hn
  have h : (oracleDegreeCap d n : ℝ) ≤ c*Real.log (n : ℝ)+1 := by
    unfold oracleDegreeCap
    have hn0 : 0 ≤ ((d+2 : ℕ) : ℝ)*Real.log (n : ℝ)/Real.log 2 := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Real.log_pos (by norm_num)).le
    have hh := (Nat.ceil_lt_add_one hn0).le
    dsimp [c]
    convert hh using 1
    ring
  nlinarith [h]

theorem loglogCap_oracleWitnessDepth {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    LoglogCap (oracleWitnessDepth d N) := by
  let c : ℝ := 2/Real.log (d : ℝ)
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hc : 0 < c := div_pos (by norm_num) (Real.log_pos hd')
  refine ⟨c+(N : ℝ)+1,by positivity,?_⟩
  filter_upwards [tendsto_loglog_nat_atTop.eventually_ge_atTop 1] with n hn
  have hn0 : 0 ≤ 2*Real.log (Real.log (n : ℝ))/Real.log (d : ℝ) :=
    div_nonneg (by linarith) (Real.log_pos hd').le
  have hh := (Nat.ceil_lt_add_one hn0).le
  have h : (oracleWitnessDepth d N n : ℝ) ≤ (N : ℝ)+c*Real.log (Real.log (n : ℝ))+1 := by
    unfold oracleWitnessDepth
    rw [Nat.cast_add]
    dsimp [c]
    linarith [show 2*Real.log (Real.log (n : ℝ))/Real.log (d : ℝ) =
      (2/Real.log (d : ℝ))*Real.log (Real.log (n : ℝ)) by ring]
  nlinarith [mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hn)]

/-- Fixed affine combinations preserve the logarithmic cap. -/
theorem LogCap.affine {B : ℕ → ℕ} (hB : LogCap B) (k b : ℕ) :
    LogCap (fun n => k*B n+b) := by
  obtain ⟨C,hC,h⟩ := hB
  refine ⟨(k : ℝ)*C+(b : ℝ)+1,by positivity,?_⟩
  filter_upwards [h,tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hn hlog
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hlog)]

/-- Fixed affine combinations preserve the double-logarithmic cap. -/
theorem LoglogCap.affine {B : ℕ → ℕ} (hB : LoglogCap B) (k b : ℕ) :
    LoglogCap (fun n => k*B n+b) := by
  obtain ⟨C,hC,h⟩ := hB
  refine ⟨(k : ℝ)*C+(b : ℝ)+1,by positivity,?_⟩
  filter_upwards [h,tendsto_loglog_nat_atTop.eventually_ge_atTop 1] with n hn hlog
  simp only [Nat.cast_add,Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hlog)]

theorem LoglogCap.add {B C : ℕ → ℕ} (hB : LoglogCap B) (hC : LoglogCap C) :
    LoglogCap (fun n => B n+C n) := by
  obtain ⟨CB,hCB,hB⟩ := hB
  obtain ⟨CC,hCC,hC⟩ := hC
  refine ⟨CB+CC,add_pos hCB hCC,?_⟩
  filter_upwards [hB,hC] with n hb hc
  rw [Nat.cast_add,add_mul]
  exact add_le_add hb hc

theorem loglogCap_oracleRoundCap {d : ℕ} (hd : 2 ≤ d) (S N : ℕ) :
    LoglogCap (oracleRoundCap S d N) := by
  have h := (loglogCap_oracleWitnessDepth hd N).affine (2*S+3) (2*S+3)
  convert h using 1
  ext n
  unfold oracleRoundCap
  ring

/-- A logarithmic sequence bounded to a double-logarithmic exponent is
subpower. The proof gives the explicit exp(O(loglog² n)) budget. -/
theorem subpower_pow_of_logCaps {B L : ℕ → ℕ}
    (hB : LogCap B) (hL : LoglogCap L) :
    Subpower (fun n => (B n)^(L n)) := by
  obtain ⟨C,hC,hB⟩ := hB
  obtain ⟨K,hK,hL⟩ := hL
  apply Subpower.of_le_exp_loglog_sq (C := 2*K) (by linarith)
  filter_upwards [hB,hL,tendsto_log_nat_atTop.eventually_ge_atTop 1,
    tendsto_loglog_nat_atTop.eventually_ge_atTop (max 1 (Real.log C))] with n hb hl hlog hll
  have hlog0 : 0 < Real.log (n : ℝ) := by linarith
  have hll0 : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    linarith [le_max_left (1 : ℝ) (Real.log C)]
  have hbexp : (B n : ℝ) ≤ Real.exp (2*Real.log (Real.log (n : ℝ))) := by
    refine hb.trans ?_
    rw [show C*Real.log (n : ℝ) =
      Real.exp (Real.log C + Real.log (Real.log (n : ℝ))) by
        rw [Real.exp_add,Real.exp_log hC,Real.exp_log hlog0]]
    exact Real.exp_le_exp.2 (by linarith [le_max_right 1 (Real.log C)])
  rw [Nat.cast_pow]
  calc (B n : ℝ)^(L n) ≤ (Real.exp (2*Real.log (Real.log (n : ℝ))))^(L n) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbexp _
    _ = Real.exp ((L n : ℝ)*(2*Real.log (Real.log (n : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((2*K)*(Real.log (Real.log (n : ℝ)))^2) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.log (Real.log (n : ℝ)) from hll0)]

/-- Subpower is preserved by an eventual pointwise upper bound. -/
theorem Subpower.mono {B C : ℕ → ℕ} (hC : Subpower C)
    (hBC : ∀ᶠ n : ℕ in atTop, B n ≤ C n) : Subpower B := by
  intro ε hε
  filter_upwards [hC ε hε,hBC] with n hn h
  exact (by exact_mod_cast h : (B n : ℝ) ≤ (C n : ℝ)).trans hn

/-- Subpower sequences are closed under products. -/
theorem Subpower.mul {B C : ℕ → ℕ} (hB : Subpower B) (hC : Subpower C) :
    Subpower (fun n => B n*C n) := by
  intro ε hε
  filter_upwards [hB (ε/2) (half_pos hε),hC (ε/2) (half_pos hε),
    eventually_ge_atTop 1] with n hb hc hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_mul]
  calc (B n : ℝ)*(C n : ℝ) ≤ (n : ℝ)^(ε/2)*(n : ℝ)^(ε/2) :=
    mul_le_mul hb hc (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ)^ε := by rw [← Real.rpow_add hn0]; ring_nf

theorem subpower_const (C : ℕ) : Subpower (fun _ => C) := by
  intro ε hε
  exact ((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (C : ℝ)

theorem LoglogCap.subpower {B : ℕ → ℕ} (hB : LoglogCap B) : Subpower B := by
  obtain ⟨C,hC,hB⟩ := hB
  apply Subpower.of_le_exp_loglog_sq (C := C) hC.le
  filter_upwards [hB,tendsto_loglog_nat_atTop.eventually_ge_atTop 1] with n hb hn
  refine hb.trans ?_
  have hle : C*Real.log (Real.log (n : ℝ)) ≤
      C*(Real.log (Real.log (n : ℝ)))^2 := by nlinarith
  have hh := Real.add_one_le_exp (C*(Real.log (Real.log (n : ℝ)))^2)
  exact hle.trans (by linarith)

/-- The closed-form shifted solution of the deterministic growth recurrence. -/
theorem oracleGrowth_shifted (d D J L : ℕ) :
    oracleGrowth d D J L + (1+J*(d+J).choose d) =
      (d+1+(1+J*(d+J).choose d))*(1+D*(d+1))^L := by
  induction L with
  | zero => simp [oracleGrowth]
  | succ L ih =>
    rw [oracleGrowth,pow_succ]
    calc _ = (oracleGrowth d D J L+(1+J*(d+J).choose d))*(1+D*(d+1)) := by ring
      _ = _ := by rw [ih]; ring

/-- Hence the actual oracle growth cap for logarithmic degree and
double-logarithmic rounds is subpower. -/
theorem subpower_oracleGrowth {d J : ℕ} {D L : ℕ → ℕ}
    (hD : LogCap D) (hL : LoglogCap L) :
    Subpower (fun n => oracleGrowth d (D n) J (L n)) := by
  have hb : LogCap (fun n => 1+D n*(d+1)) := by
    convert hD.affine (d+1) 1 using 1
    ext n
    ring
  have hp := subpower_pow_of_logCaps hb hL
  let C := d+1+(1+J*(d+J).choose d)
  apply (Subpower.mul (subpower_const C) hp).mono
  refine Eventually.of_forall fun n => ?_
  calc oracleGrowth d (D n) J (L n) ≤
      oracleGrowth d (D n) J (L n)+(1+J*(d+J).choose d) := Nat.le_add_right _ _
    _ = C*(1+D n*(d+1))^(L n) := oracleGrowth_shifted d (D n) J (L n)


theorem Subpower.pow {B : ℕ → ℕ} (hB : Subpower B) (r : ℕ) :
    Subpower (fun n => (B n)^r) := by
  induction r with
  | zero => simpa using subpower_const 1
  | succ r ih => simpa only [pow_succ] using ih.mul hB

theorem subpower_roundCap {d : ℕ} (hd : 2 ≤ d) (S N : ℕ) :
    Subpower (oracleRoundCap S d N) := (loglogCap_oracleRoundCap hd S N).subpower

theorem subpower_growthCap {d : ℕ} (hd : 2 ≤ d) (S N J : ℕ) :
    Subpower (fun n => oracleGrowth d (oracleDegreeCap d n) J (oracleRoundCap S d N n)) :=
  subpower_oracleGrowth (logCap_oracleDegreeCap d) (loglogCap_oracleRoundCap hd S N)

/-- The explicit coface cap is large enough to defeat the polynomial
number of root ridges in the Poisson tail estimate. -/
theorem eventually_oracleDegreeCap_pow_ge (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(d+2) ≤ (2:ℝ)^(oracleDegreeCap d n+1) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := Nat.le_ceil (((d+2 : ℕ) : ℝ)*Real.log (n : ℝ)/Real.log 2)
  change ((d+2 : ℕ) : ℝ)*Real.log (n : ℝ)/Real.log 2 ≤ (oracleDegreeCap d n : ℝ) at hc
  have hmul := (div_le_iff₀ hlog2).1 hc
  calc
    (n : ℝ)^(d+2) = Real.exp (((d+2 : ℕ) : ℝ)*Real.log (n : ℝ)) := by
      rw [Real.exp_nat_mul,Real.exp_log hn0]
    _ ≤ Real.exp (((oracleDegreeCap d n+1 : ℕ) : ℝ)*Real.log 2) := by
      apply Real.exp_le_exp.2
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hmul ⊢
      nlinarith
    _ = (2 : ℝ)^(oracleDegreeCap d n+1) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

/-- The coface failure bound tends to zero at the explicit degree cap. -/
theorem tendsto_oracle_coface_budget (d : ℕ) (b : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)^d * Real.exp b /
      (2 : ℝ)^(oracleDegreeCap d n+1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp b * (n : ℝ)^(-(2:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.exp b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_oracleDegreeCap_pow_ge d,eventually_ge_atTop 1] with n hn hn1
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hden : 0 < (n : ℝ)^(d+2) := pow_pos hn0 _
    calc (n : ℝ)^d*Real.exp b/(2 : ℝ)^(oracleDegreeCap d n+1) ≤
        (n : ℝ)^d*Real.exp b/(n : ℝ)^(d+2) :=
          div_le_div_of_nonneg_left (by positivity) hden hn
      _ = Real.exp b*(n : ℝ)^(-(2:ℝ)) := by
        rw [Real.rpow_neg hn0.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
          Real.rpow_natCast,pow_add]
        field_simp

/-- The exceptional-hit budget tends to zero for a fixed sufficient
exception cap. This is the bound used on the first bad completed round. -/
theorem tendsto_oracle_bad_hit_budget {a : ℝ} {d J : ℕ}
    (ha : 0 ≤ a) (hd : 2 ≤ d) (hJ : d*(d+1) < J+1) (S N : ℕ) :
    Tendsto (fun n : ℕ =>
      (n : ℝ)^(d+1) * (oracleRoundCap S d N n+1 : ℕ) *
      ((((oracleGrowth d (oracleDegreeCap d n) J (oracleRoundCap S d N n))^2).choose
        (J+1) : ℕ) : ℝ) * (criticalEdgeProb a d n : ℝ)^(J+1)) atTop (𝓝 0) := by
  let L := oracleRoundCap S d N
  let B := fun n => oracleGrowth d (oracleDegreeCap d n) J (L n)
  let C := fun n => (L n+1)*((B n)^(2*(J+1)))
  have hL : Subpower (fun n => L n+1) := by
    simpa using ((loglogCap_oracleRoundCap hd S N).affine 1 1).subpower
  have hB : Subpower B := subpower_growthCap hd S N J
  have hC : Subpower C := hL.mul (hB.pow _)
  have hlim : Tendsto (fun n : ℕ => (C n : ℝ)*
      ((n : ℝ)^(d+1)*(criticalEdgeProb a d n : ℝ)^(J+1))) atTop (𝓝 0) := by
    simpa using tendsto_subpower_mul_critical_monomial (u := 1) ha (by omega : 0 < d) hC hJ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (pow_nonneg (criticalEdgeProb a d n).2.1 _)
  · refine Eventually.of_forall fun n => ?_
    change (n : ℝ)^(d+1)*((L n+1 : ℕ):ℝ)*(((B n)^2).choose (J+1) : ℝ)*
      (criticalEdgeProb a d n : ℝ)^(J+1) ≤ _
    have hch : (((B n)^2).choose (J+1) : ℝ) ≤ ((B n : ℝ)^2)^(J+1) := by
      exact_mod_cast Nat.choose_le_pow ((B n)^2) (J+1)
    calc _ ≤ (n : ℝ)^(d+1)*((L n+1 : ℕ):ℝ)*(((B n : ℝ)^2)^(J+1))*
        (criticalEdgeProb a d n : ℝ)^(J+1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch
            (by positivity)) (pow_nonneg (criticalEdgeProb a d n).2.1 _)
      _ = _ := by
        dsimp [C]
        rw [Nat.cast_mul,Nat.cast_pow,pow_mul]
        ring

/-- The critical bundle-success probability is the d-th power of p. -/
def criticalBundleProb (a : ℝ) (d n : ℕ) : I :=
  ⟨(criticalEdgeProb a d n : ℝ)^d,
    pow_nonneg (criticalEdgeProb a d n).2.1 _, pow_le_one₀
      (criticalEdgeProb a d n).2.1 (criticalEdgeProb a d n).2.2⟩

/-- Per-trial rate whose n-fold sum is the chosen dominating rate. -/
def oracleTrialRate (b : ℝ≥0) (n : ℕ) : ℝ≥0 := b/n

theorem eventually_critical_rate_domination {a : ℝ} {b : ℝ≥0} {d : ℕ}
    (ha : 0 ≤ a) (hab : a < (b : ℝ)) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      (criticalEdgeProb a d n : ℝ)^d ≤ (criticalBundleProb a d n : ℝ) ∧
      (criticalBundleProb a d n : ℝ) ≤ 1-Real.exp (-(oracleTrialRate b n : ℝ)) ∧
      n • oracleTrialRate b n ≤ b := by
  let c : ℝ := (b : ℝ)
  have hc : 0 < c := lt_of_le_of_lt ha hab
  have hgap : 0 < c-a := sub_pos.mpr hab
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a*c/(c-a))] with n hn han hlarge
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnc : 0 < (n : ℝ)+c := by linarith
  refine ⟨le_rfl,?_,?_⟩
  · have hineq : a*c ≤ (n : ℝ)*(c-a) := (div_le_iff₀ hgap).1 hlarge
    have hfrac : a/(n : ℝ) ≤ c/((n : ℝ)+c) := by
      apply (div_le_div_iff₀ hn0 hnc).2
      nlinarith
    have hexp : Real.exp (-(c/(n : ℝ))) ≤ (1+c/(n : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      apply (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < 1+c/(n : ℝ))).2
      linarith [Real.add_one_le_exp (c/(n : ℝ))]
    have hid : 1-(1+c/(n : ℝ))⁻¹ = c/((n : ℝ)+c) := by
      field_simp
      ring
    change (criticalEdgeProb a d n : ℝ)^d ≤ 1-Real.exp (-(c/(n : ℝ)))
    rw [criticalEdgeProb_pow_dimension ha hd hn han]
    exact hfrac.trans (by rw [← hid]; linarith)
  · unfold oracleTrialRate
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast (by omega : n ≠ 0)


/-- Additional witness depth has enough doubly exponential decay:
its d-th branching scale is at least `(log n)^2`. -/
theorem eventually_oracle_depth_pow_ge {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ))^2 ≤
      (d : ℝ)^(⌈2 * Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ)⌉₊) := by
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd := Real.log_pos hd1
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hn
  have hlog0 : 0 < Real.log (n : ℝ) := by linarith
  let t := ⌈2 * Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ)⌉₊
  have ht : 2 * Real.log (Real.log (n : ℝ)) ≤ (t : ℝ)*Real.log (d : ℝ) :=
    (div_le_iff₀ hlogd).1 (Nat.le_ceil _)
  calc
    (Real.log (n : ℝ))^2 = Real.exp (2*Real.log (Real.log (n : ℝ))) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hlog0]
    _ ≤ Real.exp ((t : ℝ)*Real.log (d : ℝ)) := Real.exp_le_exp.2 ht
    _ = (d : ℝ)^t := by rw [Real.exp_nat_mul,Real.exp_log (by linarith)]

/-- A single finite entry time works for all polynomial error exponents. -/
theorem exists_superPolySmall_oracleWitnessDepth {d : ℕ} {b : ℝ}
    (hd : 2 ≤ d) (hb : 0 ≤ b) (hs : PeelingSubcritical d b) :
    ∃ N : ℕ, SuperPolySmall (fun n => peelingProb d b (oracleWitnessDepth d N n)) := by
  obtain ⟨N,hN⟩ := peelingProb_exp_bound hd hb hs
  refine ⟨N,?_⟩
  intro M
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_oracle_depth_pow_ge hd,
    tendsto_log_nat_atTop.eventually_ge_atTop (max 1 ((M : ℝ)/Real.log 2)),
    eventually_ge_atTop 1] with n hp hlog hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith [le_max_left (1 : ℝ) ((M : ℝ)/Real.log 2)]
  let t := ⌈2 * Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ)⌉₊
  have hM : (M : ℝ) ≤ Real.log (n : ℝ)*Real.log 2 :=
    (div_le_iff₀ hlog2).1 ((le_max_right 1 ((M : ℝ)/Real.log 2)).trans hlog)
  have hu : (M : ℝ)*Real.log (n : ℝ) ≤ ((d^t : ℕ) : ℝ)*Real.log 2 := by
    rw [Nat.cast_pow]
    calc (M : ℝ)*Real.log (n : ℝ) ≤
        (Real.log (n : ℝ)*Real.log 2)*Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hM hlog0
      _ = (Real.log (n : ℝ))^2*Real.log 2 := by ring
      _ ≤ (d : ℝ)^t*Real.log 2 := mul_le_mul_of_nonneg_right hp hlog2.le
  calc peelingProb d b (oracleWitnessDepth d N n) ≤
      Real.exp (-((M : ℝ)*Real.log (n : ℝ))) := hN t _ hu
    _ = ((n : ℝ)⁻¹)^M := by
      rw [show -((M : ℝ)*Real.log (n : ℝ)) = (M : ℝ)*(-Real.log (n : ℝ)) by ring,
        Real.exp_nat_mul,Real.exp_neg,Real.exp_log hn0]

/-- The number of possible child addresses per seed, with any fixed
extra depth constant. -/
def oracleAddressCap (d S N C n : ℕ) : ℕ :=
  (d*oracleDegreeCap d n+1)^(oracleRoundCap S d N n+oracleWitnessDepth d N n+C)

theorem subpower_oracleAddressCap {d : ℕ} (hd : 2 ≤ d) (S N C : ℕ) :
    Subpower (oracleAddressCap d S N C) := by
  apply subpower_pow_of_logCaps
  · exact (logCap_oracleDegreeCap d).affine d 1
  · simpa using ((loglogCap_oracleRoundCap hd S N).add
      (loglogCap_oracleWitnessDepth hd N)).affine 1 C

/-- Multiplication by a subpower cap preserves superpolynomial decay. -/
theorem SuperPolySmall.mul_subpower {f : ℕ → ℝ} {B : ℕ → ℕ}
    (hf : SuperPolySmall f) (hB : Subpower B) (hf0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) :
    SuperPolySmall (fun n => (B n : ℝ)*f n) := by
  apply (hf.pow_mul 1).mono
  filter_upwards [hB 1 zero_lt_one,hf0] with n hn hfnonneg
  rw [Real.rpow_one] at hn
  simpa using mul_le_mul_of_nonneg_right hn hfnonneg

/-- All recorded-address union-bound terms vanish, even with any fixed
extra exponent constant and the polynomial number of root sets. -/
theorem tendsto_oracle_address_budget {d : ℕ} {b : ℝ} (hd : 2 ≤ d) (hb : 0 ≤ b)
    {N : ℕ} (hN : SuperPolySmall (fun n => peelingProb d b (oracleWitnessDepth d N n)))
    (S C : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^(d+1) * ((d+1)*S : ℕ) *
      (oracleAddressCap d S N C n : ℝ) * peelingProb d b (oracleWitnessDepth d N n))
      atTop (𝓝 0) := by
  have hq0 : ∀ᶠ n : ℕ in atTop, 0 ≤ peelingProb d b (oracleWitnessDepth d N n) :=
    Eventually.of_forall fun _ => peelingProb_nonneg hb _
  have hh := hN.mul_subpower (subpower_oracleAddressCap hd S N C) hq0
  have hp := hh.const_mul_pow (C := (((d+1)*S : ℕ) : ℝ)) (Nat.cast_nonneg _) (d+1)
  have ht := hp.tendsto_zero (Eventually.of_forall fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (Nat.cast_nonneg _) (peelingProb_nonneg hb _)))
  convert ht using 1
  ext n
  ring


/-- Uniform coface cap at the explicit logarithmic degree cutoff. -/
theorem whp_oracle_cofaceCap {a : ℝ} {b : ℝ≥0} {d : ℕ}
    (ha : 0 ≤ a) (hab : a < (b : ℝ)) (hd : 0 < d) :
    WHP (criticalEdgeProb a d) (fun n G => CofaceCap G d (oracleDegreeCap d n)) := by
  rw [whp_iff_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_oracle_coface_budget d (b : ℝ)) (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_critical_rate_domination ha hab hd] with n hn
  let D := oracleDegreeCap d n
  obtain ⟨hq,ha',hs⟩ := hn
  have h := real_not_cofaceCap_le (V := Fin n) (criticalEdgeProb a d n)
    (criticalBundleProb a d n) d D (oracleTrialRate b n) b hq ha' (by simpa using hs)
  calc (G(Fin n, criticalEdgeProb a d n)).real {G | ¬ CofaceCap G d D} ≤
      (n.choose d : ℝ)*poissonTail b (D+1) := by simpa using h
    _ ≤ (n.choose d : ℝ)*(Real.exp (b : ℝ)/(2 : ℝ)^(D+1)) :=
      mul_le_mul_of_nonneg_left (poissonTail_le_exp_two b (D+1)) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ)^d*(Real.exp (b : ℝ)/(2 : ℝ)^(D+1)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow n d) (by positivity)
    _ = _ := by ring

/-- On the coface-cap event, the first bad completed round is absent
for every root with high probability. -/
theorem whp_oracle_no_bad_hit_with_cap {a : ℝ} {d J : ℕ}
    (ha : 0 ≤ a) (hd : 2 ≤ d) (hJ : d*(d+1) < J+1) (S N : ℕ) :
    WHP (criticalEdgeProb a d) (fun n G =>
      ¬ (CofaceCap G d (oracleDegreeCap d n) ∧ ∃ root : Finset (Fin n),
        root.card=d+1 ∧ G.IsClique (root : Set (Fin n)) ∧
        J < (runCliqueOracle d root (oracleRoundCap S d N n)).hits G)) := by
  rw [whp_iff_tendsto_zero]
  simp_rw [not_not]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_oracle_bad_hit_budget ha hd hJ S N) (Eventually.of_forall fun _ => measureReal_nonneg)
  refine Eventually.of_forall fun n => ?_
  let D := oracleDegreeCap d n
  let L := oracleRoundCap S d N n
  let B := oracleGrowth d D J L
  have h := real_cofaceCap_bad_hits_le (V := Fin n) (criticalEdgeProb a d n) d D J L
  calc (G(Fin n,criticalEdgeProb a d n)).real {G | CofaceCap G d D ∧
      ∃ root : Finset (Fin n), root.card=d+1 ∧ G.IsClique (root : Set (Fin n)) ∧
        J < (runCliqueOracle d root L).hits G} ≤
      (n.choose (d+1) : ℝ)*(L+1:ℝ)*((B^2).choose (J+1):ℝ)*
        (criticalEdgeProb a d n : ℝ)^(J+1) := by simpa [B] using h
    _ ≤ (n : ℝ)^(d+1)*(L+1:ℝ)*((B^2).choose (J+1):ℝ)*
        (criticalEdgeProb a d n : ℝ)^(J+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (d+1))
          (by positivity)) (by positivity)) (pow_nonneg (criticalEdgeProb a d n).2.1 _)
    _ = _ := by simp [B,D,L,Nat.cast_add]

/-- The joint global coface cutoff and uniform exceptional-hit budget
for every actual root. -/
theorem whp_oracle_caps {a : ℝ} {b : ℝ≥0} {d J : ℕ}
    (ha : 0 ≤ a) (hab : a < (b : ℝ)) (hd : 2 ≤ d) (hJ : d*(d+1) < J+1) (S N : ℕ) :
    WHP (criticalEdgeProb a d) (fun n G =>
      CofaceCap G d (oracleDegreeCap d n) ∧
      ∀ root : Finset (Fin n), root.card=d+1 → G.IsClique (root : Set (Fin n)) →
        (runCliqueOracle d root (oracleRoundCap S d N n)).hits G ≤ J) := by
  apply ((whp_oracle_cofaceCap ha hab (by omega : 0 < d)).and
    (whp_oracle_no_bad_hit_with_cap ha hd hJ S N)).mono
  rintro n G ⟨hcap,hno⟩
  refine ⟨hcap,?_⟩
  intro root hcard hcl
  by_contra h
  exact hno ⟨hcap,root,hcard,hcl,Nat.lt_of_not_ge h⟩

/-- The small-density event at the actual deterministic oracle-growth
cap. -/
theorem whp_oracle_small_density {a : ℝ} {d J l : ℕ}
    (ha : 0 ≤ a) (hd : 2 ≤ d) (hl : 0 < l) (S N : ℕ) :
    WHP (criticalEdgeProb a d) (fun n G =>
      ¬ ∃ v m, 1 ≤ v ∧ v ≤ oracleGrowth d (oracleDegreeCap d n) J
        (oracleRoundCap S d N n) ∧ (l*d+1)*v ≤ l*m ∧ HasDense G v m) :=
  whp_no_dense_support_rational_critical ha (by omega) hl (subpower_growthCap hd S N J)

end TopComb.RandomGraph
