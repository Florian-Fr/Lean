import RandomThresholds.LMClosureQuantitative
import RandomThresholds.QuotientAsymptotics
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RandomThresholds.LMClosureLimit
open LMClosureQuantitative LMClosureCoupling
def bN := floorPower (99/100)
def mN := floorPower (9/10)
def BN := ceilPower (11/20)
def dN := floorPower (39/100)
def aN := floorPower (3/4)

theorem powExact_natPow {f : ℕ → ℝ} {a : ℝ} (h : PowExact f a) (k : ℕ) :
    PowExact (fun n => (f n)^k) (a*k) := by
  induction k with
  | zero => simpa using powExact_const (c := 1) (by norm_num)
  | succ k ih =>
    have H := powExact_mul ih h
    convert H using 1
    · funext n; rw [pow_succ]
    · push_cast; ring

theorem powExact_nat : PowExact (fun n : ℕ => (n:ℝ)) 1 := by
  simpa using powExact_rpow 1

theorem pow_b : PowExact (fun n => (bN n:ℝ)) (99/100) := floorPower_growth (by norm_num)
theorem pow_m : PowExact (fun n => (mN n:ℝ)) (9/10) := floorPower_growth (by norm_num)
theorem pow_B : PowExact (fun n => (BN n:ℝ)) (11/20) := ceilPower_growth (by norm_num)
theorem pow_d : PowExact (fun n => (dN n:ℝ)) (39/100) := floorPower_growth (by norm_num)
theorem pow_a : PowExact (fun n => (aN n:ℝ)) (3/4) := floorPower_growth (by norm_num)

theorem drc_numeric : ∀ᶠ n : ℕ in atTop,2≤mN n ∧ 0<BN n ∧
    mN n*n^5+n^3*(BN n)^5<(bN n)^6 := by
  have h1 := powUpper_eventually_le (powExact_const (c := 2) (by norm_num)).1 pow_m.2 (by norm_num)
  have h2 := powUpper_eventually_le (powExact_const (c := 1) (by norm_num)).1 pow_B.2 (by norm_num)
  have h3 := powUpper_mul pow_m.1 (powExact_natPow powExact_nat 5).1
  have h4 := powUpper_mul (powExact_natPow powExact_nat 3).1 (powExact_natPow pow_B 5).1
  have h5 := powUpper_constMul (powUpper_add h3 h4) (c := 2) (by norm_num)
  have h6 := powUpper_eventually_le h5 (powExact_natPow pow_b 6).2 (by norm_num)
  filter_upwards [h1,h2,h6,eventually_ge_atTop 1] with n hm hB h hn
  have hm' : 2≤mN n := by exact_mod_cast hm
  have hB' : 0<BN n := by exact_mod_cast hB
  refine ⟨hm',hB',?_⟩
  have he : 0<(mN n:ℝ)*(n:ℝ)^5+(n:ℝ)^3*(BN n:ℝ)^5 := by
    have hm0 : (0:ℝ)<mN n := by exact_mod_cast (show 0<mN n by omega)
    have hn0 : (0:ℝ)<n := by positivity
    positivity
  have ht : (mN n:ℝ)*(n:ℝ)^5+(n:ℝ)^3*(BN n:ℝ)^5<(bN n:ℝ)^6 := by linarith
  exact_mod_cast ht

theorem one_sub_pow_lower (p : unitInterval) (d : ℕ) (h : (p:ℝ)*d≤1) :
    (p:ℝ)*d/2≤1-(1-(p:ℝ))^d := by
  have hA := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
    (by linarith [Real.add_one_le_exp (-(p:ℝ))] : 1-(p:ℝ)≤Real.exp (-(p:ℝ))) d
  rw [←Real.exp_nat_mul] at hA
  have hx : 0≤(p:ℝ)*d := mul_nonneg p.2.1 (Nat.cast_nonneg _)
  have he := Real.add_one_le_exp ((p:ℝ)*d)
  have hpos : 0<1+(p:ℝ)*d := by linarith
  have hinv : Real.exp (-(p:ℝ)*d)≤(1+(p:ℝ)*d)⁻¹ := by
    rw [show -(p:ℝ)*d = -((p:ℝ)*d) by ring,Real.exp_neg]
    exact inv_anti₀ hpos (by linarith)
  have hh : (1+(p:ℝ)*d)⁻¹ ≤ 1-(p:ℝ)*d/2 := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rw [mul_comm] at hA
  have H := hA.trans (hinv.trans hh)
  linarith

def expandScale (q : unitInterval) (n : ℕ) : ℝ :=
  (1-(1-(q:ℝ))^dN n)*((mN n:ℝ)-dN n)/4

theorem expandScale_lower {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    PowLower (fun n => expandScale (scaledParam 2 c n) n) ((-1/2+39/100)+9/10) := by
  have hp : PowExact (fun n => (scaledParam 2 c n:ℝ)) (-1/2) := by
    convert powExact_scaledParam (by norm_num : 0<2) hc hc1 using 1; norm_num
  have h2 := powUpper_eventually_le (powUpper_mul hp.1 pow_d.1)
    (powExact_const (c := 1) (by norm_num)).2 (by norm_num)
  have h3 := powUpper_eventually_le (powUpper_constMul pow_d.1 (c := 2) (by norm_num))
    pow_m.2 (by norm_num)
  have h4 := powLower_constMul (powLower_mul (powLower_mul hp.2 pow_d.2) pow_m.2)
    (c := 1/16) (by norm_num)
  apply powLower_of_le h4
  filter_upwards [h2,h3] with n hsmall hD
  have hq := one_sub_pow_lower (scaledParam 2 c n) (dN n) hsmall
  have hm : (mN n:ℝ)/2≤(mN n:ℝ)-dN n := by linarith
  have hmul := mul_le_mul hq hm (by positivity : 0≤(mN n:ℝ)/2)
    ((div_nonneg (mul_nonneg (scaledParam 2 c n).2.1 (Nat.cast_nonneg _)) (by norm_num)).trans hq)
  unfold expandScale
  nlinarith

theorem lm_seed_and_expand_numeric {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∀ᶠ n : ℕ in atTop,
      (dN n:ℝ)≤(scaledParam 2 c n:ℝ)*mN n/4 ∧
      (aN n:ℝ)≤expandScale (scaledParam 2 c n) n := by
  have hp : PowExact (fun n => (scaledParam 2 c n:ℝ)) (-1/2) := by
    convert powExact_scaledParam (by norm_num : 0<2) hc hc1 using 1; norm_num
  have h1 := powUpper_eventually_le (powUpper_constMul pow_d.1 (c := 4) (by norm_num))
    (powLower_mul hp.2 pow_m.2) (by norm_num)
  have hscale := expandScale_lower hc hc1
  have h5 := powUpper_eventually_le pow_a.1 hscale (by norm_num)
  filter_upwards [h1,h5] with n hn ha
  exact ⟨by linarith,ha⟩

def closureParam (p q : unitInterval) : unitInterval :=
  unionParam (unionParam (unionParam (unionParam (unionParam p q) q) q) q) q

def closureError (q : unitInterval) (n : ℕ) : ℝ :=
  (n:ℝ)^2*Real.exp (-(q:ℝ)*BN n) +
  (n:ℝ)*Real.exp (-(q:ℝ)*mN n/4) +
  (n:ℝ)*Real.exp (-expandScale q n) +
  (n:ℝ)^2*Real.exp (-(q:ℝ)*aN n) +
  (n:ℝ)^2*Real.exp (-(q:ℝ)*mN n)

theorem closure_failure_finite {n : ℕ} (p q : unitInterval) (r : Fin n)
    (h1 : 2≤mN n) (h2 : 0<BN n)
    (h3 : mN n*n^5+n^3*(BN n)^5<(bN n)^6)
    (h4 : (dN n:ℝ)≤(q:ℝ)*mN n/4)
    (h5 : (aN n:ℝ)≤expandScale q n) :
    (lmLaw n (closureParam p q)).real {Y | ¬SimplyConnectedSpace (LMRootNull.K Y).Realization}
      ≤ (lmLaw n p).real {Y | ¬denseGood Y r (bN n)}+closureError q n := by
  have H1 := initial_clique_layer p q r (bN n) (BN n) (mN n) h1 h2 h3
  have H2 := seed_layer (unionParam p q) q r (mN n) (dN n) h4
  have H3 := expand_layer (unionParam (unionParam p q) q) q r (mN n) (dN n) (aN n) h5
  have H4 := cross_layer (unionParam (unionParam (unionParam p q) q) q) q r (mN n) (aN n)
  have H5 := final_layer (unionParam (unionParam (unionParam (unionParam p q) q) q) q) q r (mN n)
  unfold closureParam closureError expandScale at *
  simp only [neg_div,neg_mul] at *
  linarith

set_option maxHeartbeats 400000 in
theorem closureError_tendsto {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n => closureError (scaledParam 2 c n) n) atTop (𝓝 0) := by
  have hp : PowExact (fun n => (scaledParam 2 c n:ℝ)) (-1/2) := by
    convert powExact_scaledParam (by norm_num : 0<2) hc hc1 using 1; norm_num
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (-(scaledParam 2 c n:ℝ)*BN n)) atTop (𝓝 0) := by
    simpa only [neg_mul] using powUpper_exp_neg_tends_zero (powExact_natPow powExact_nat 2).1
      (powLower_mul hp.2 pow_B.2) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)*Real.exp (-(scaledParam 2 c n:ℝ)*mN n/4)) atTop (𝓝 0) := by
    have H := powUpper_exp_neg_tends_zero powExact_nat.1
      (powLower_constMul (powLower_mul hp.2 pow_m.2) (c := 1/4) (by norm_num)) (by norm_num)
    apply H.congr
    intro n
    congr 1
    congr 1
    ring
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)*Real.exp (-expandScale (scaledParam 2 c n) n)) atTop (𝓝 0) :=
    powUpper_exp_neg_tends_zero powExact_nat.1 (expandScale_lower hc hc1) (by norm_num)
  have h4 : Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (-(scaledParam 2 c n:ℝ)*aN n)) atTop (𝓝 0) := by
    simpa only [neg_mul] using powUpper_exp_neg_tends_zero (powExact_natPow powExact_nat 2).1
      (powLower_mul hp.2 pow_a.2) (by norm_num)
  have h5 : Tendsto (fun n : ℕ => (n:ℝ)^2*Real.exp (-(scaledParam 2 c n:ℝ)*mN n)) atTop (𝓝 0) := by
    simpa only [neg_mul] using powUpper_exp_neg_tends_zero (powExact_natPow powExact_nat 2).1
      (powLower_mul hp.2 pow_m.2) (by norm_num)
  have hh := (((h1.add h2).add h3).add h4).add h5
  simpa only [add_zero,closureError,expandScale] using hh

def denseBad (n : ℕ) : Set (Set (Finset (Fin n))) :=
  if hn : 0<n then {Y | ¬denseGood Y ⟨0,hn⟩ (bN n)} else Set.univ

def lmSCFailure (n : ℕ) : Set (Set (Finset (Fin n))) :=
  {Y | ¬SimplyConnectedSpace (LMRootNull.K Y).Realization}

theorem closure_failure_denseBad {n : ℕ} (hn : 0<n) (p q : unitInterval)
    (h1 : 2≤mN n) (h2 : 0<BN n)
    (h3 : mN n*n^5+n^3*(BN n)^5<(bN n)^6)
    (h4 : (dN n:ℝ)≤(q:ℝ)*mN n/4)
    (h5 : (aN n:ℝ)≤expandScale q n) :
    (lmLaw n (closureParam p q)).real (lmSCFailure n) ≤
      (lmLaw n p).real (denseBad n)+closureError q n := by
  rw [denseBad,dite_eq_left hn]
  exact closure_failure_finite p q ⟨0,hn⟩ h1 h2 h3 h4 h5

set_option maxHeartbeats 400000 in
theorem closure_failure_eventually {c : ℝ} (hc : 0<c) (hc1 : c≤1) (p : ℕ → unitInterval) :
    ∀ᶠ n : ℕ in atTop, (lmLaw n (closureParam (p n) (scaledParam 2 c n))).real
      (lmSCFailure n) ≤ (lmLaw n (p n)).real (denseBad n)+closureError (scaledParam 2 c n) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp drc_numeric
  obtain ⟨M,hM⟩ := eventually_atTop.mp (lm_seed_and_expand_numeric hc hc1)
  refine eventually_atTop.mpr ⟨max 1 (max N M),?_⟩
  intro n hn
  have hD := hN n ((le_max_left N M).trans ((le_max_right 1 (max N M)).trans hn))
  have hS := hM n ((le_max_right N M).trans ((le_max_right 1 (max N M)).trans hn))
  have hn1 : 0<n := Nat.lt_of_lt_of_le (by decide : 0<1) ((le_max_left 1 (max N M)).trans hn)
  exact closure_failure_denseBad hn1 (p n) (scaledParam 2 c n) hD.1 hD.2.1 hD.2.2 hS.1 hS.2

theorem closure_of_dense {c : ℝ} (hc : 0<c) (hc1 : c≤1) (p : ℕ → unitInterval)
    (h : Tendsto (fun n => (lmLaw n (p n)).real (denseBad n)) atTop (𝓝 0)) :
    Tendsto (fun n => (lmLaw n (closureParam (p n) (scaledParam 2 c n))).real
      (lmSCFailure n)) atTop (𝓝 0) := by
  have hz := h.add (closureError_tendsto hc hc1)
  simp only [add_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => measureReal_nonneg) (closure_failure_eventually hc hc1 p)

end RandomThresholds.LMClosureLimit
