import RandomThresholds.LocalGlobalSmallBoundarySum

/-! Actual sharp scalar tail for Proposition 3(2). The density margin
η=β/log n costs a small exponential factor, while a marked type cost
exp(D log²(q+2)) and a sublogarithmic cost per excess test cause no
additional exponential-base loss. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

def nearSurfaceWeight (a ρ c C D β L U : ℝ) (q h : ℕ) : ℝ :=
  Real.exp ((q:ℝ)*(Real.log ρ+β/a-(β/L)*Real.log c) +
    D*(Real.log ((q:ℝ)+2))^2 +
    (h:ℝ)*(Real.log c-L/a+C*U))

open Classical in
def nearSurfaceTerm (a ρ c C D β B L U : ℝ) (q h : ℕ) : ℝ :=
  if B*L ≤ (q:ℝ) then nearSurfaceWeight a ρ c C D β L U q h else 0

def nearSurfaceSum (a ρ c C D β B L U : ℝ) (Q H : ℕ) : ℝ :=
  ∑ q ∈ range Q, ∑ h ∈ range H, nearSurfaceTerm a ρ c C D β B L U q h

theorem log_sq_add_two_div_add_two_tends_zero :
    Tendsto (fun q : ℕ => (Real.log ((q:ℝ)+2))^2/((q:ℝ)+2)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => (Real.log x)^2/x) atTop (𝓝 0) := by
    refine h.congr ?_
    intro x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one]
  refine h'.comp ?_
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with q hq
  linarith

/-- Absorb the auxiliary marked type cost without weakening the fixed
base. The threshold q₀ depends only on the chosen constants. -/
theorem eventually_marked_type_le {ρ D : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (_hD : 0≤D) :
    ∃ q₀ : ℕ, ∀ q≥q₀, D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q := by
  have hlim := log_sq_add_two_div_add_two_tends_zero.const_mul D
  rw [mul_zero] at hlim
  have hε : 0 < -(Real.log ρ)/8 := by linarith [Real.log_neg hρ hρ1]
  have hh := hlim.eventually_le_const hε
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp hh
  refine ⟨max q₀ 2,fun q hq => ?_⟩
  have h1 := hq₀ q (le_trans (le_max_left _ _) hq)
  rw [← mul_div_assoc] at h1
  have h2 := (div_le_iff₀ (by positivity : (0:ℝ)<(q:ℝ)+2)).mp h1
  have h3 : (2:ℝ) ≤ q := by exact_mod_cast (le_trans (le_max_right _ _) hq)
  have h4 := mul_le_mul_of_nonneg_left (show (q:ℝ)+2 ≤ 2*q by linarith) hε.le
  exact h2.trans (h4.trans_eq (by ring))

theorem nearSurfaceTerm_le {a ρ c C D β B L U : ℝ} (ha : 0<a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hβ : 0≤β) (_hB : 0≤B) (hL : 0<L)
    (hβsmall : β/a ≤ -(Real.log ρ)/4)
    (hmargin : (β/L)*|Real.log c| ≤ -(Real.log ρ)/4)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (q h : ℕ)
    (hmark : B*L≤(q:ℝ) → D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q) :
    nearSurfaceTerm a ρ c C D β B L U q h ≤
      Real.exp (Real.log ρ/8)^q * Real.exp (-L/(2*a))^h *
        Real.exp ((Real.log ρ/8)*(B*L)) := by
  classical
  unfold nearSurfaceTerm
  split
  · rename_i hcut
    have hlog := Real.log_neg hρ hρ1
    have hcoef : Real.log ρ+β/a-(β/L)*Real.log c ≤ Real.log ρ/2 := by
      have hm := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log c)) (div_nonneg hβ hL.le)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hcoef (by positivity : (0:ℝ)≤q)
    have hcoef' : Real.log c-L/a+C*U ≤ -L/(2*a) := by
      have hc := le_abs_self (Real.log c)
      have he : L/(2*a) = L/a/2 := by field_simp
      rw [he] at hOver
      rw [neg_div,he]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hcoef' (by positivity : (0:ℝ)≤h)
    have h3 := hmark hcut
    have h4 := mul_le_mul_of_nonpos_left hcut (show Real.log ρ/8≤0 by linarith)
    simp only [nearSurfaceWeight,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    ring_nf at h1 h2 h3 h4 ⊢
    linarith only [h1,h2,h3,h4]
  · positivity

theorem nearSurfaceSum_nonneg (a ρ c C D β B L U : ℝ) (Q H : ℕ) :
    0 ≤ nearSurfaceSum a ρ c C D β B L U Q H := by
  classical
  unfold nearSurfaceSum
  refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun h _ => ?_
  unfold nearSurfaceTerm
  split <;> simp [nearSurfaceWeight,Real.exp_nonneg]

theorem nearSurfaceSum_le {a ρ c C D β B L U : ℝ} (ha : 0<a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hβ : 0≤β) (hB : 0≤B)
    (hL : 2*a*Real.log 2 ≤ L)
    (hβsmall : β/a ≤ -(Real.log ρ)/4)
    (hmargin : (β/L)*|Real.log c| ≤ -(Real.log ρ)/4)
    (hOver : C*U+|Real.log c| ≤ L/(2*a))
    (hmark : ∀ q : ℕ, B*L≤(q:ℝ) → D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q)
    (Q H : ℕ) :
    nearSurfaceSum a ρ c C D β B L U Q H ≤
      (2/(1-Real.exp (Real.log ρ/8)))*Real.exp ((Real.log ρ/8)*(B*L)) := by
  have hL0 : 0<L := lt_of_lt_of_le (by positivity) hL
  let s := Real.exp (Real.log ρ/8)
  let t := Real.exp (-L/(2*a))
  let z := Real.exp ((Real.log ρ/8)*(B*L))
  have hs : s < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.log_neg hρ hρ1])
  have ht : t ≤ 1/2 := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ (show 0<2*a by positivity)).mpr (by linarith : Real.log 2*(2*a) ≤ L)
    simpa only [neg_div] using neg_le_neg this
  have hs0 : 0≤s := Real.exp_nonneg _
  have ht0 : 0≤t := Real.exp_nonneg _
  have hS := geom_sum_range_le_inv hs0 hs Q
  have hT : ∑ h ∈ range H, t^h ≤ 2 := (geom_sum_range_le_inv ht0 (by linarith) H).trans
    ((div_le_iff₀ (by linarith : 0<1-t)).mpr (by linarith))
  unfold nearSurfaceSum
  calc
    _ ≤ ∑ q ∈ range Q, ∑ h ∈ range H, s^q*t^h*z :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun h _ =>
        nearSurfaceTerm_le ha hρ hρ1 hβ hB hL0 hβsmall hmargin hOver q h (hmark q)
    _ = (∑ q ∈ range Q, s^q)*(∑ h ∈ range H, t^h)*z := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ (1/(1-s))*2*z := by gcongr
    _ = _ := by change _ = 2/(1-s)*z; ring

theorem nearSurfaceSum_tends_zero (a ρ c C D β B : ℝ) (ha : 0<a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (_hC : 0≤C) (hD : 0≤D)
    (hβ : 0≤β) (hB : 0<B)
    (hβsmall : β/a ≤ -(Real.log ρ)/4)
    (U : ℕ→ℝ) (hU : ∀ᶠ n in atTop, 0≤U n)
    (hsmall : Tendsto (fun n : ℕ => U n/Real.log (n:ℝ)) atTop (𝓝 0))
    (Q H : ℕ→ℕ) :
    Tendsto (fun n : ℕ => nearSurfaceSum a ρ c C D β B (Real.log (n:ℝ))
      (U n) (Q n) (H n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlogneg := Real.log_neg hρ hρ1
  have hsmall' := hsmall.const_mul C
  rw [mul_zero] at hsmall'
  have hε : 0 < 1/(4*a) := by positivity
  have hOver : ∀ᶠ n : ℕ in atTop, C*U n+|Real.log c| ≤ Real.log (n:ℝ)/(2*a) := by
    filter_upwards [hsmall'.eventually_le_const hε,hlog.eventually_ge_atTop (4*a*|Real.log c|+1),
      hlog.eventually_ge_atTop 1] with n hn hbig hp
    have hp' : 0 < Real.log (n:ℝ) := by linarith
    rw [← mul_div_assoc] at hn
    have h1 := (div_le_iff₀ hp').mp hn
    have h2 : |Real.log c| ≤ Real.log (n:ℝ)/(4*a) :=
      (le_div_iff₀ (by positivity : 0<4*a)).mpr (by linarith)
    rw [show 1/(4*a)*Real.log (n:ℝ) = Real.log (n:ℝ)/(4*a) by ring] at h1
    calc
      _ ≤ Real.log (n:ℝ)/(4*a) + Real.log (n:ℝ)/(4*a) := add_le_add h1 h2
      _ = _ := by field_simp <;> ring
  have hmar : ∀ᶠ n : ℕ in atTop, (β/Real.log (n:ℝ))*|Real.log c| ≤ -(Real.log ρ)/4 := by
    have hε' : 0< -(Real.log ρ)/4 := by linarith
    filter_upwards [hlog.eventually_ge_atTop (β*|Real.log c|/(-(Real.log ρ)/4)+1),
      hlog.eventually_ge_atTop 1] with n hn hp
    have hp' : 0<Real.log (n:ℝ) := by linarith
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp').mpr
    have hs : β*|Real.log c|/(-(Real.log ρ)/4) ≤ Real.log (n:ℝ) := by linarith
    calc
      _ ≤ Real.log (n:ℝ)*(-(Real.log ρ)/4) := (div_le_iff₀ hε').mp hs
      _ = _ := mul_comm _ _
  obtain ⟨q₀,hq₀⟩ := eventually_marked_type_le hρ hρ1 hD
  have hBL := hlog.const_mul_atTop hB
  have hmarks : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, B*Real.log (n:ℝ)≤q →
      D*(Real.log ((q:ℝ)+2))^2 ≤ -(Real.log ρ)/4*q := by
    filter_upwards [hBL.eventually_ge_atTop (q₀:ℝ)] with n hn q hq
    exact hq₀ q (by exact_mod_cast hn.trans hq)
  have hlogbot : Tendsto (fun n : ℕ => (Real.log ρ/8)*(B*Real.log (n:ℝ))) atTop atBot := by
    exact hBL.const_mul_atTop_of_neg (by linarith)
  have hlim := (Real.tendsto_exp_atBot.comp hlogbot).const_mul (2/(1-Real.exp (Real.log ρ/8)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => nearSurfaceSum_nonneg a ρ c C D β B _ _ _ _) ?_
  filter_upwards [hU,hlog.eventually_ge_atTop (2*a*Real.log 2),hOver,hmar,hmarks] with n hn hL hO hm hmark
  exact nearSurfaceSum_le ha hρ hρ1 hβ hB.le hL hβsmall hm hO hmark _ _

theorem nearSurfaceSum_actual_penalty_tends_zero (a ρ c C D β B C0 : ℝ) (ha : 0<a)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C) (hD : 0≤D) (hβ : 0≤β) (hB : 0<B)
    (hβsmall : β/a≤ -(Real.log ρ)/4) (hC0 : 0≤C0) (Q H : ℕ→ℕ) :
    Tendsto (fun n : ℕ => nearSurfaceSum a ρ c C D β B (Real.log (n:ℝ))
      (smallBoundaryPenalty C0 n) (Q n) (H n)) atTop (𝓝 0) :=
  nearSurfaceSum_tends_zero a ρ c C D β B ha hρ hρ1 hC hD hβ hB hβsmall _
    (Eventually.of_forall fun _ => sq_nonneg _) (smallBoundaryPenalty_over_log_tends_zero C0 hC0) Q H

#print axioms eventually_marked_type_le
#print axioms nearSurfaceSum_le
#print axioms nearSurfaceSum_actual_penalty_tends_zero
end RandomThresholds
