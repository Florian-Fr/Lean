import RandomThresholds.LocalGlobalPolylogBudgets

/-! Explicit growing parameters for both lower-bound metric arguments.
A quadratic margin and a linear disk size still fit the literal
logarithmic chart range, without changing the leading sharp base. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace RandomThresholds.LocalGlobal
open Filter Topology Pruning
noncomputable section

def metricFreeze (A n : ℕ) : ℕ := 3*A*logarithmicLength n
def metricMargin (A n : ℕ) : ℕ := A*(logarithmicLength n)^2
def metricDisk (D n : ℕ) : ℕ := D*logarithmicLength n
def metricSteps (A n : ℕ) : ℕ := (36*A*128+1)*(logarithmicLength n)^3
def metricRadius (A R D n : ℕ) : ℕ :=
  capRadius (2*max 2 (3*metricFreeze A n)+metricDisk D n*metricSteps R n)

theorem eventually_chart_log_le (K : ℕ) (hK : 1≤K) :
    ∀ᶠ n : ℕ in atTop, Real.log ((K:ℝ)*(localChartCutoff n:ℝ)) ≤ (K+32:ℕ)*(logarithmicLength n:ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  let l := (logarithmicLength n:ℝ)
  have hl : 1≤l := hn.trans (Nat.le_ceil _)
  have hl0 : 0<l := by linarith
  have hL : Real.log (n:ℝ)≤l := Nat.le_ceil _
  have hM : (localChartCutoff n:ℝ)≤2*l^30 := by
    calc
      _ ≤ (Real.log (n:ℝ))^30+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ l^30+1 := by gcongr
      _ ≤ _ := by linarith [show 1≤l^30 from one_le_pow₀ hl]
  have hk : (1:ℝ)≤K := by exact_mod_cast hK
  have hM0 : 0<(localChartCutoff n:ℝ) := by
    have h : (Real.log (n:ℝ))^30≤(localChartCutoff n:ℝ) := Nat.le_ceil _
    linarith [show 1≤(Real.log (n:ℝ))^30 from one_le_pow₀ hn]
  have hlogK := Real.log_le_sub_one_of_pos (show (0:ℝ)<K by linarith)
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hlogl := Real.log_le_sub_one_of_pos hl0
  calc
    _ ≤ Real.log ((K:ℝ)*(2*l^30)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = Real.log (K:ℝ)+Real.log 2+30*Real.log l := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      ring
    _ ≤ _ := by
      push_cast
      change _≤((K:ℝ)+32)*l
      nlinarith

theorem eventually_metric_steps (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (36*(metricMargin A n):ℝ)*Real.log (3*(localChartCutoff n:ℝ)) <
      metricSteps A n := by
  filter_upwards [eventually_chart_log_le 3 (by norm_num),eventually_logarithmicLength_pos] with n hlog hl
  have hl' : (1:ℝ)≤logarithmicLength n := by exact_mod_cast hl
  have hlog' : Real.log (3*(localChartCutoff n:ℝ))≤35*(logarithmicLength n:ℝ) := by norm_num at hlog ⊢; exact hlog
  unfold metricSteps metricMargin
  push_cast
  have hle := mul_le_mul_of_nonneg_left hlog' (show 0≤36*((A:ℝ)*(logarithmicLength n:ℝ)^2) by positivity)
  nlinarith [show 1≤(logarithmicLength n:ℝ)^3 from one_le_pow₀ hl']

/-- The flag chart has at most M³ faces; this is sufficient for the
same step count, without any extra sparse-triangle estimate. -/
theorem eventually_metric_steps_cubic (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ, f≤(localChartCutoff n)^3 →
      (36*(metricMargin A n):ℝ)*Real.log (f:ℝ) < (metricSteps A n:ℝ) := by
  filter_upwards [eventually_chart_log_le 1 (by norm_num),eventually_logarithmicLength_pos] with n hlog hl
  intro f hf
  have hl' : (1:ℝ)≤logarithmicLength n := by exact_mod_cast hl
  have hlog' : Real.log (localChartCutoff n:ℝ)≤33*(logarithmicLength n:ℝ) := by norm_num at hlog ⊢; exact hlog
  have hlogf : Real.log (f:ℝ)≤99*(logarithmicLength n:ℝ) := by
    by_cases h : f=0
    · simp [h]
    · have hf0 : (0:ℝ)<f := by exact_mod_cast Nat.pos_of_ne_zero h
      have hfc : (f:ℝ)≤(localChartCutoff n:ℝ)^3 := by exact_mod_cast hf
      calc
        _ ≤ Real.log ((localChartCutoff n:ℝ)^3) := Real.log_le_log hf0 hfc
        _ = 3*Real.log (localChartCutoff n:ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ _ := by linarith
  unfold metricSteps metricMargin
  push_cast
  have hle := mul_le_mul_of_nonneg_left hlogf (show 0≤36*((A:ℝ)*(logarithmicLength n:ℝ)^2) by positivity)
  nlinarith [show 1≤(logarithmicLength n:ℝ)^3 from one_le_pow₀ hl']

theorem metricRadius_quartic_budget (A R D n : ℕ) (hl : 1≤logarithmicLength n) :
    metricRadius A R D n ≤
      (48*(2*(2+9*A)+D*(36*R*128+1))+12)*(logarithmicLength n)^4 := by
  let l := logarithmicLength n
  have hl4 : l≤l^4 := le_self_pow₀ hl (by decide)
  have hl1 : 1≤l^4 := one_le_pow₀ hl
  have h : max 2 (3*metricFreeze A n)≤(2+9*A)*l^4 := by
    rw [max_le_iff]
    constructor
    · nlinarith
    · unfold metricFreeze
      change 3*(3*A*l)≤_
      nlinarith [Nat.mul_le_mul_left (9*A) hl4]
  have hD : metricDisk D n*metricSteps R n=D*(36*R*128+1)*l^4 := by
    unfold metricDisk metricSteps
    change (D*l)*((36*R*128+1)*l^3)=_
    ring
  unfold metricRadius capRadius
  rw [hD]
  nlinarith [Nat.mul_le_mul_left 2 h]

theorem flag_compression_quintic_budget (l K B0 R r B : ℕ) (hl : 1≤l)
    (hr : r≤R*l^4) (hB : B≤B0*l) :
    2*(2*(K*(B*(r+2))))+1 ≤ (4*K*B0*(R+2)+1)*l^5 := by
  have h1 : 1≤l^4 := one_le_pow₀ hl
  have h2 : r+2 ≤ (R+2)*l^4 := by nlinarith
  have h3 : B*(r+2)≤(B0*(R+2))*l^5 :=
    (Nat.mul_le_mul hB h2).trans_eq (by ring)
  have h4 := Nat.mul_le_mul_left (4*K) h3
  nlinarith [show 1≤l^5 from one_le_pow₀ hl]

theorem lm_compression_quintic_budget (l K B0 B : ℕ) (hl : 1≤l)
    (hB : B≤B0*l) : 2*(2*((3*K)*B))+1 ≤ (12*K*B0+1)*l^5 := by
  have h1 : l≤l^5 := le_self_pow₀ hl (by decide)
  have h2 := Nat.mul_le_mul_left (12*K) hB
  have h3 := Nat.mul_le_mul_left (12*K*B0) h1
  nlinarith [show 1≤l^5 from one_le_pow₀ hl]

theorem local_budget_polylog_quartic_radius (l R C0 r C m K : ℕ)
    (hr0 : 1≤r) (hC0 : 1≤C)
    (hr : r≤R*l^4) (hC : C≤C0*l^5) :
    coarseRangeSupport r C≤((3*448000000*202^2*8)*R^5*C0)*l^25 ∧
      3*(K*rootSupportBound r C m)≤(3*K*19392*m*R^3*C0)*l^17 := by
  constructor
  · calc
      _ ≤ (3*448000000*202^2*8)*r^5*C := coarseRangeSupport_poly_bound r C hr0 hC0
      _ ≤ (3*448000000*202^2*8)*(R*l^4)^5*(C0*l^5) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 3*(K*(19392*m*r^3*C)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (rootSupportBound_poly_bound r C m hr0 hC0))
      _ ≤ 3*(K*(19392*m*(R*l^4)^3*(C0*l^5))) := by gcongr
      _ = _ := by ring

theorem eventually_actual_root_and_chart_budget_quartic_radius
    (r C : ℕ→ℕ) (R C0 K m : ℕ)
    (hr0 : ∀ᶠ n in atTop, 1≤r n) (hC0 : ∀ᶠ n in atTop, 1≤C n)
    (hr : ∀ᶠ n in atTop, r n≤R*(logarithmicLength n)^4)
    (hC : ∀ᶠ n in atTop, C n≤C0*(logarithmicLength n)^5) :
    ∀ᶠ n in atTop, coarseRangeSupport (r n) (C n)≤localChartCutoff n ∧
      3*(K*rootSupportBound (r n) (C n) m)≤localChartCutoff n := by
  have h1 := eventually_pow_logarithmicLength_le_cutoff ((3*448000000*202^2*8)*R^5*C0) 25 (by decide)
  have h2 := eventually_pow_logarithmicLength_le_cutoff (3*K*19392*m*R^3*C0) 17 (by decide)
  filter_upwards [hr0,hC0,hr,hC,h1,h2] with n hr0n hC0n hrn hCn h1n h2n
  obtain ⟨hb1,hb2⟩ := local_budget_polylog_quartic_radius _ R C0 _ _ m K hr0n hC0n hrn hCn
  exact ⟨hb1.trans h1n,hb2.trans h2n⟩

/-- q0 is linear in log n and R is quadratic. The exact LM geometric
margin 1/R+3/q0 ≤ β/log n follows by choosing A≥4/β; a near-surface
exclusion starting at B log n applies whenever q>q0. -/
theorem eventually_lm_margin {β B : ℝ} (hβ : 0<β) :
    ∃ A : ℕ, 1≤A ∧ ∀ᶠ n : ℕ in atTop,
      let q0 := A*logarithmicLength n
      0<q0 ∧ q0≤metricMargin A n ∧ 3*q0≤metricFreeze A n ∧
      B*Real.log (n:ℝ)≤(q0:ℝ) ∧
      1/(metricMargin A n:ℝ)+3/(q0:ℝ)≤β/Real.log (n:ℝ) := by
  let A : ℕ := ⌈max B (4/β)⌉₊+1
  have hA : 1≤A := by dsimp [A]; omega
  have hA' : max B (4/β)≤(A:ℝ) := (Nat.le_ceil _).trans (by dsimp [A]; push_cast; linarith)
  have hAB : B≤(A:ℝ) := (le_max_left _ _).trans hA'
  have hAβ : 4/β≤(A:ℝ) := (le_max_right _ _).trans hA'
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨A,hA,?_⟩
  filter_upwards [hlog.eventually_ge_atTop 1,eventually_logarithmicLength_pos] with n hn hl
  dsimp
  have hlR : (1:ℝ)≤logarithmicLength n := by exact_mod_cast hl
  have hA0 : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  have hL0 : 0<Real.log (n:ℝ) := by linarith
  have hq0 : (0:ℝ)<(A:ℝ)*logarithmicLength n := by positivity
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · unfold metricMargin
    exact Nat.mul_le_mul_left _ (le_self_pow₀ hl (by decide))
  · unfold metricFreeze; rw [Nat.mul_assoc]
  · push_cast
    calc
      _≤(A:ℝ)*Real.log (n:ℝ) := mul_le_mul_of_nonneg_right hAB hL0.le
      _≤_ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hA0.le
  · unfold metricMargin
    push_cast
    have hR0 : (0:ℝ)<(A:ℝ)*(logarithmicLength n:ℝ)^2 := by positivity
    have hR : (A:ℝ)*(logarithmicLength n:ℝ)≤(A:ℝ)*(logarithmicLength n:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hlR (by decide)) hA0.le
    have h1 : 1/((A:ℝ)*(logarithmicLength n:ℝ)^2)≤1/((A:ℝ)*(logarithmicLength n:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) hq0 hR
    have h2 : 4≤(A:ℝ)*β := (div_le_iff₀ hβ).mp hAβ
    calc
      _ ≤ 1/((A:ℝ)*(logarithmicLength n:ℝ))+3/((A:ℝ)*(logarithmicLength n:ℝ)) := add_le_add_left h1 _
      _ = 4/((A:ℝ)*(logarithmicLength n:ℝ)) := by ring
      _ ≤ β/Real.log (n:ℝ) := by
        apply (div_le_div_iff₀ hq0 hL0).mpr
        have h3 : 4*Real.log (n:ℝ) ≤ ((A:ℝ)*β)*(logarithmicLength n:ℝ) :=
          (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num : (0:ℝ)≤4)).trans
            (mul_le_mul_of_nonneg_right h2 (by positivity))
        exact h3.trans_eq (by ring)

/-- Both actual sparse-root and finite-range budgets hold for the
canonical metric radius and exact small-boundary compression. -/
theorem eventually_flag_budgets {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (A R D K m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := metricRadius A R D n
      let B := smallBoundaryCoefficient ρ (Real.log (n:ℝ))
      let C := 2*(2*(K*(B*(r+2))))+1
      1≤B ∧ 1≤r ∧ coarseRangeSupport r C≤localChartCutoff n ∧
      3*(K*rootSupportBound r C m)≤localChartCutoff n := by
  let r := metricRadius A R D
  let B := fun n : ℕ => smallBoundaryCoefficient ρ (Real.log (n:ℝ))
  let C := fun n : ℕ => 2*(2*(K*(B n*(r n+2))))+1
  let R0 := 48*(2*(2+9*A)+D*(36*R*128+1))+12
  obtain ⟨B0,_,hB⟩ := smallBoundaryCoefficient_le_logarithmicLength hρ hρ1
  have hr : ∀ᶠ n in atTop, r n≤R0*(logarithmicLength n)^4 :=
    eventually_logarithmicLength_pos.mono fun n hl => metricRadius_quartic_budget A R D n hl
  have hr0 : ∀ᶠ n in atTop, 1≤r n := Eventually.of_forall fun n => by
    dsimp [r,metricRadius,capRadius]; omega
  have hC0 : ∀ᶠ n in atTop, 1≤C n := Eventually.of_forall fun n => by dsimp [C]; omega
  have hC : ∀ᶠ n in atTop, C n≤(4*K*B0*(R0+2)+1)*(logarithmicLength n)^5 := by
    filter_upwards [hr,hB,eventually_logarithmicLength_pos] with n hrn hBn hl
    exact flag_compression_quintic_budget _ K B0 R0 _ _ hl hrn hBn
  have h := eventually_actual_root_and_chart_budget_quartic_radius r C R0 _ K m hr0 hC0 hr hC
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hr0,hlog.eventually_ge_atTop 1] with n hn hrn hln
  exact ⟨smallBoundaryCoefficient_pos hρ hρ1 (by linarith),hrn,hn⟩

theorem eventually_lm_budgets {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (A R D K m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := metricRadius A R D n
      let B := smallBoundaryCoefficient ρ (Real.log (n:ℝ))
      let C := 2*(2*((3*K)*B))+1
      1≤B ∧ 1≤r ∧ coarseRangeSupport r C≤localChartCutoff n ∧
      3*(K*rootSupportBound r C m)≤localChartCutoff n := by
  let r := metricRadius A R D
  let B := fun n : ℕ => smallBoundaryCoefficient ρ (Real.log (n:ℝ))
  let C := fun n : ℕ => 2*(2*((3*K)*B n))+1
  let R0 := 48*(2*(2+9*A)+D*(36*R*128+1))+12
  obtain ⟨B0,_,hB⟩ := smallBoundaryCoefficient_le_logarithmicLength hρ hρ1
  have hr : ∀ᶠ n in atTop, r n≤R0*(logarithmicLength n)^4 :=
    eventually_logarithmicLength_pos.mono fun n hl => metricRadius_quartic_budget A R D n hl
  have hr0 : ∀ᶠ n in atTop, 1≤r n := Eventually.of_forall fun n => by
    dsimp [r,metricRadius,capRadius]; omega
  have hC0 : ∀ᶠ n in atTop, 1≤C n := Eventually.of_forall fun n => by dsimp [C]; omega
  have hC : ∀ᶠ n in atTop, C n≤(12*K*B0+1)*(logarithmicLength n)^5 := by
    filter_upwards [hB,eventually_logarithmicLength_pos] with n hBn hl
    exact lm_compression_quintic_budget _ K B0 _ hl hBn
  have h := eventually_actual_root_and_chart_budget_quartic_radius r C R0 _ K m hr0 hC0 hr hC
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hr0,hlog.eventually_ge_atTop 1] with n hn hrn hln
  exact ⟨smallBoundaryCoefficient_pos hρ hρ1 (by linarith),hrn,hn⟩

#print axioms eventually_metric_steps_cubic
#print axioms eventually_flag_budgets
#print axioms eventually_lm_budgets
#print axioms eventually_metric_steps
#print axioms metricRadius_quartic_budget
#print axioms flag_compression_quintic_budget
#print axioms eventually_actual_root_and_chart_budget_quartic_radius
#print axioms eventually_lm_margin
end
end RandomThresholds.LocalGlobal
