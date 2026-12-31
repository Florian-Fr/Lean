import RandomThresholds.LinkRayleigh

open Finset Filter Topology MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.LinkSpectralLimit
open TopComb.Spectral LinkRayleigh

def linkLambda (n : ℕ) : ℝ := (n:ℝ)^(-(1/30:ℝ))
def linkLower (c : ℝ) (n : ℕ) : ℝ := (graphMinDegree n:ℝ)*(scaledParam 3 c n:ℝ)

theorem linkLower_growth {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    PowExact (linkLower c) (1/3-slack) := by
  have h := powExact_mul (floorPower_growth (by norm_num [slack] : 0<2/3-slack))
    (powExact_scaledParam (by decide : 0<3) hc hc1)
  change PowExact (linkLower c) (2/3-slack + -(1/((3:ℕ):ℝ))) at h
  convert h using 1
  norm_num [slack]

theorem linkLambda_growth : PowExact linkLambda (-(1/30:ℝ)) := powExact_rpow _

theorem uniform_link_budget {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∀ᶠ n in atTop, ∀ m : ℕ, graphMinDegree n ≤ m → m ≤ n →
      (SimpleGraph.binomialRandom (Fin m) (scaledParam 3 c n)).real
        {G | ¬ HasGap G (1-linkLambda n)} ≤
      (n+2:ℝ)*Real.exp (-(linkLower c n)/16) := by
  have hg := linkLower_growth hc hc1
  have hLam := linkLambda_growth
  have hLam2 := powExact_mul hLam hLam
  have hg2 := powExact_mul hLam2 hg
  have hA := powUpper_eventually_le (powExact_const (by norm_num : (0:ℝ)<152^2)).1
    hg2.2 (by norm_num [slack])
  have hg1 := powExact_mul hLam hg
  have hB := powUpper_eventually_le (powExact_constMul (powExact_rpow (1/30:ℝ))
    (by norm_num : (0:ℝ)<768*121^2)).1 hg1.2 (by norm_num [slack])
  have hd := powUpper_eventually_le (powExact_const (by norm_num : (0:ℝ)<2)).1
    (floorPower_growth (by norm_num [slack] : 0<2/3-slack)).2 (by norm_num [slack])
  filter_upwards [hA,hB,hd,eventually_ge_atTop 2] with n hA hB hd hn m hm hmn
  let p := scaledParam 3 c n
  let X := (m:ℝ)*(p:ℝ)
  let lam := linkLambda n
  have hn0 : (0:ℝ)<n := by positivity
  have hn1 : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have hp0 : 0≤(p:ℝ) := p.property.1
  have hX : linkLower c n ≤ X := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hp0
  have hlam : 0<lam := Real.rpow_pos_of_pos hn0 _
  have hlam1 : lam<1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)
  have hX0 : 0<X := by
    have hh : 152^2 ≤ lam*lam*X := hA.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    by_contra hn
    have hz : lam*lam*X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hn)
    linarith
  have h152 : 152 ≤ lam*Real.sqrt X := by
    have hsq : (152:ℝ)^2 ≤ (lam*Real.sqrt X)^2 := by
      rw [mul_pow,Real.sq_sqrt hX0.le]
      simp only [pow_two]
      simpa only [pow_two] using hA.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact le_of_sq_le_sq hsq (by positivity)
  have hA' : 19*Real.sqrt X ≤ lam*X/8 := by
    have h := mul_le_mul_of_nonneg_right h152 (Real.sqrt_nonneg X)
    rw [mul_assoc,Real.mul_self_sqrt hX0.le] at h
    linarith
  have hm2 : (2:ℝ)≤m := hd.trans (by exact_mod_cast hm)
  have hm1 : 1≤m := by exact_mod_cast (show (1:ℝ)≤m by linarith)
  have hlog := TopComb.RandomGraph.natLog_add_one_le (c:=1/15) (by norm_num) hm1
  norm_num at hlog
  have hpow : (m:ℝ)^(1/60:ℝ) ≤ (n:ℝ)^(1/60:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn) (by norm_num)
  have hlog0 : (0:ℝ)≤((Nat.log 2 m+1:ℕ):ℝ) := by positivity
  have hlog' : ((Nat.log 2 m+1:ℕ):ℝ) ≤ 121*(n:ℝ)^(1/60:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hlog.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hlog2 : ((Nat.log 2 m+1:ℕ):ℝ)^2 ≤ 121^2*(n:ℝ)^(1/30:ℝ) := by
    calc
      _ ≤ (121*(n:ℝ)^(1/60:ℝ))^2 := pow_le_pow_left₀ hlog0 hlog' _
      _ = _ := by rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^(1/60:ℝ)) 2,← Real.rpow_mul hn0.le]; norm_num
  have hB' : 96*((Nat.log 2 m+1:ℕ):ℝ)^2 ≤ lam*X/8 := by
    have hh := hB.trans (mul_le_mul_of_nonneg_left hX hlam.le)
    have hh' := mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0:ℝ)≤768)
    nlinarith
  have hsq : Real.sqrt p * Real.sqrt m = Real.sqrt X := by
    rw [show X = (p:ℝ)*(m:ℝ) from mul_comm _ _,Real.sqrt_mul hp0]
  have ht : Real.sqrt (8*X) ≤ 3*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hbudget : 16*Real.sqrt p*Real.sqrt m + 96*((Nat.log 2 m+1:ℕ):ℝ)^2 +
      Real.sqrt (8*X) ≤ lam*(X/4) := by
    rw [mul_assoc 16,hsq]
    linarith
  have hdeg : 2*(X/4) ≤ ((m:ℝ)-1)*p := by
    dsimp [X]
    nlinarith [mul_nonneg (show (0:ℝ)≤m-2 by linarith) hp0]
  have hh := TopComb.RandomGraph.binomialRandom_real_not_hasGap_le p (δ:=X/4)
    (t:=Real.sqrt (8*X)) (ε:=lam) (by positivity) hdeg (Real.sqrt_nonneg _) hlam1 hbudget
  rw [Real.sq_sqrt (by positivity : 0≤8*X)] at hh
  have he1 : -(X/4)/4 = -X/16 := by ring
  have he2 : -(8*X)/128 = -X/16 := by ring
  rw [he1,he2,← add_mul] at hh
  refine hh.trans ?_
  exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hmn 2) (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_nonneg _) (by positivity)

/-- Actual simultaneous link Rayleigh event at flag density c n^{-1/3}.
    This uses the existing kernel-checked random graph gap theorem
    and the exact conditional law of every actual link, with a uniform
    numerical spectral budget. -/
theorem graphLinkRayleigh_whp {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ GraphLinkRayleigh G ((n:ℝ)^(-(1/30:ℝ)))}) atTop (𝓝 0) := by
  let good := fun n m : ℕ => graphMinDegree n≤m ∧ m≤n
  let E := fun n => {G : SimpleGraph (Fin n) | (∀ r, good n (neighborLabels G r).card) ∧
    ¬ GraphLinkRayleigh G (linkLambda n)}
  have hp : PowUpper (fun n : ℕ => (n:ℝ)*(n+2)) 2 := by
    have hn := (powExact_rpow (1:ℝ)).1
    have hq := powUpper_add hn (powUpper_weaken (powExact_const (by norm_num : (0:ℝ)<2)).1
      (by norm_num : (0:ℝ)≤1))
    have hh := powUpper_mul hn hq
    norm_num [Real.rpow_one] at hh
    exact hh
  have hg := powLower_constMul (linkLower_growth hc hc1).2 (c:=1/16) (by norm_num)
  have htail := powUpper_exp_neg_tends_zero hp hg (by norm_num [slack] : 0<1/3-slack)
  have htail' : Tendsto (fun n : ℕ => (n:ℝ)*((n+2)*Real.exp (-(linkLower c n)/16))) atTop (𝓝 0) := by
    convert htail using 1
    funext n
    have he : -(linkLower c n)/16 = -(1/16*linkLower c n) := by ring
    rw [he]
    ring
  have hsmall : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real (E n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail'
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [uniform_link_budget hc hc1] with n hn
    exact all_link_gap_failure_good (scaledParam 3 c n) (linkLambda n) _ (good n)
      (by positivity) (fun m h => hn m h.1 h.2)
  have hlarge := graphLowerGood_whp hc hc1
  have hsum := hlarge.add hsmall
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => measureReal_nonneg) ?_
  intro n
  let F := {G : SimpleGraph (Fin n) | ¬ graphLowerGood G (graphMinDegree n) (graphMinCodegree n)}
  have hsub : {G : SimpleGraph (Fin n) | ¬ GraphLinkRayleigh G ((n:ℝ)^(-(1/30:ℝ)))} ⊆
      F ∪ E n := by
    intro G hG
    by_cases hg : graphLowerGood G (graphMinDegree n) (graphMinCodegree n)
    · apply Set.mem_union_right
      exact ⟨fun r => ⟨hg.1 r,(neighborLabels G r).card_le_univ.trans_eq (Fintype.card_fin n)⟩,hG⟩
    · exact Set.mem_union_left _ hg
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

end RandomThresholds.LinkSpectralLimit
