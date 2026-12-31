import RandomThresholds.LMUpperReduction
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RandomThresholds.LMWeakSupply
open LMColumnSupply LMClosureLimit LMClosureQuantitative LMUpperReduction LMClosureCoupling

/-- The density fraction may depend on the requested error tolerance, but not
    on the minimum component size. This is exactly what the two-path
    second-moment argument supplies. -/
def WeakSupply (p : ℕ → unitInterval) : Prop :=
  ∀ ε : ℝ,0<ε→∃ ρ : ℝ,0<ρ∧∀ k : ℕ,0<k→
    ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (p n)).real {Y | ¬blockSupply Y r x (linearTarget ρ n) k}≤ε

theorem two_reserve_columns {c ε : ℝ} (hc : 0<c) (hc1 : c≤1) (hε : 0<ε)
    (p : ℕ → unitInterval) (h : WeakSupply p) :
    ∀ᶠ n : ℕ in atTop,∀ (r x : Fin n),x≠r→
      (lmLaw n (unionParam (unionParam (p n) (scaledParam 2 c n)) (scaledParam 2 c n))).real
        {Y | (neighbors Y r x).card<columnN n}≤3*ε := by
  obtain ⟨ρ,hρ,hSupply⟩ := h ε hε
  let β : ℝ := c^2*ρ^2/128
  have hβ : 0<β := by dsimp [β]; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.log 2/β+1)
  have hkpos : 0<k := by
    have hlo : 0≤Real.log 2/β := div_nonneg (Real.log_nonneg (by norm_num)) hβ.le
    exact_mod_cast (show (0:ℝ)<k by linarith)
  have hK : Real.log 2/(k:ℝ)≤β := by
    apply (div_le_iff₀ (by exact_mod_cast hkpos)).mpr
    have hh : Real.log 2≤(k:ℝ)*β := by
      apply (div_le_iff₀ hβ).mp
      linarith
    simpa [mul_comm] using hh
  have hExp : Tendsto (fun n : ℕ => Real.exp (-β*(n:ℝ))) atTop (𝓝 0) := by
    have H := powUpper_exp_neg_tends_zero (powExact_const (c := 1) (by norm_num)).1
      (powLower_constMul powExact_nat.2 hβ) (by norm_num)
    simpa only [one_mul,neg_mul] using H
  have hp : PowExact (fun n => (scaledParam 2 c n:ℝ)) (-1/2) := by
    convert powExact_scaledParam (by norm_num : 0<2) hc hc1 using 1; norm_num
  have hKill : Tendsto (fun n => Real.exp (-(scaledParam 2 c n:ℝ)*columnN n)) atTop (𝓝 0) := by
    simpa only [neg_mul,one_mul] using powUpper_exp_neg_tends_zero
      (powExact_const (c := 1) (by norm_num)).1 (powLower_mul hp.2 pow_column.2) (by norm_num)
  filter_upwards [hSupply k hkpos,linearTarget_compare hρ,sprinkle_linear_damping hc hc1 hρ k hkpos hK,
    hExp.eventually (gt_mem_nhds hε),hKill.eventually (gt_mem_nhds hε)] with n hBad hT hD hE hK r x hx
  let q := scaledParam 2 c n
  have hsub : {Y : Set (Finset (Fin n)) | ¬largeClass Y r x (columnN n)} ⊆
      {Y | ¬largeClass Y r x (linearTarget (ρ/4) n)} :=
    fun Y hY hL => hY (largeClass_weaken hT.1 hL)
  have hclass : (lmLaw n (unionParam (p n) q)).real {Y | ¬largeClass Y r x (columnN n)} ≤ 2*ε := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (supply_to_class_layer (p n) q r x hx.symm (linearTarget ρ n) k
      (linearTarget (ρ/4) n) hkpos hT.2.1 hT.2.2).trans ?_
    have hA := hBad r x hx
    have hB := (Real.exp_le_exp.mpr hD).trans hE.le
    linarith
  have hkill := root_killing_layer (unionParam (p n) q) q r x hx.symm (columnN n)
  change (lmLaw n (unionParam (unionParam (p n) q) q)).real _≤_
  exact hkill.trans (by linarith [hclass,show Real.exp (-(q:ℝ)*columnN n)≤ε from hK.le])

theorem closure_failure_of_weakSupply {c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (p : ℕ → unitInterval) (h : WeakSupply p) :
    Tendsto (fun n => (lmLaw n (closureParam
      (unionParam (unionParam (p n) (scaledParam 2 c n)) (scaledParam 2 c n))
      (scaledParam 2 c n))).real (lmSCFailure n)) atTop (𝓝 0) := by
  let P := fun n => unionParam (unionParam (p n) (scaledParam 2 c n)) (scaledParam 2 c n)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (measureReal_nonneg)
  · intro a ha
    let ε := a/16
    have hε : 0<ε := by dsimp [ε]; positivity
    have hcol := two_reserve_columns hc hc1 hε p h
    have hm := powUpper_eventually_le (powUpper_constMul pow_b.1 (c := 8) (by norm_num))
      pow_column.2 (by norm_num)
    have hclose := closure_failure_eventually hc hc1 P
    have herror := (closureError_tendsto hc hc1).eventually (gt_mem_nhds hε)
    filter_upwards [hcol,hm,hclose,herror,eventually_ge_atTop (4:ℕ)] with n hcol hm hclose herror hn
    have hn0 : 0<n := Nat.lt_of_lt_of_le (by decide : 0<4) hn
    have hm' : 8*bN n≤columnN n := by exact_mod_cast hm
    have hD : (lmLaw n (P n)).real (denseBad n)≤4*(3*ε) := by
      rw [denseBad,dite_eq_left hn0]
      exact density_bad_bound (P n) ⟨0,hn0⟩ (columnN n) (bN n) hn hm'
        (by positivity) (fun x hx => hcol _ _ hx)
    change (lmLaw n (closureParam (P n) (scaledParam 2 c n))).real (lmSCFailure n)<a
    dsimp [ε] at *
    linarith [hclose,hD,herror.le]

theorem lm_upper_of_weakSupply
    (h : ∀ c : ℝ,lmCritical<c→c≤1→WeakSupply (scaledParam 2 c)) : LMUpperThreshold := by
  intro c hc
  have hcrit : 0<lmCritical := by unfold lmCritical; positivity
  have hcrit1 : lmCritical<1 := by
    unfold lmCritical
    have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
    have h0 := Real.sqrt_nonneg (27:ℝ)
    nlinarith
  let C := min c 1
  have hC : lmCritical<C := lt_min hc hcrit1
  have hC1 : C≤1 := min_le_right _ _
  let c0 := (lmCritical+C)/2
  have hc0 : lmCritical<c0 := by dsimp [c0]; linarith
  have hc01 : c0≤1 := by dsimp [c0]; linarith
  have hc00 : 0<c0 := hcrit.trans hc0
  let δ := (C-c0)/8
  have hδ : 0<δ := by dsimp [δ,c0]; linarith
  have hδ1 : δ≤1 := by dsimp [δ]; linarith
  have hlim := closure_failure_of_weakSupply hδ hδ1 _ (h c0 hc0 hc01)
  have hz : Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real (lmSCFailure n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let p := scaledParam 2 c0 n
    let q := scaledParam 2 δ n
    have hp : (closureParam (unionParam (unionParam p q) q) q:ℝ) ≤ (scaledParam 2 C n:ℝ) := by
      have H := closureParam_le (unionParam (unionParam p q) q) q
      have H1 := unionParam_le p q
      have H2 := unionParam_le (unionParam p q) q
      have H3 : (closureParam (unionParam (unionParam p q) q) q:ℝ)≤(p:ℝ)+7*(q:ℝ) := by linarith
      refine H3.trans ?_
      dsimp [p,q]
      rw [scaledParam_coe hn hc00.le hc01,scaledParam_coe hn hδ.le hδ1,
        scaledParam_coe hn (hcrit.trans hC).le hC1]
      have hh : c0+7*δ≤C := by dsimp [δ] at hδ ⊢; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/(2:ℝ))))]
    have hpp : (scaledParam 2 C n:ℝ)≤(scaledParam 2 c n:ℝ) := by
      unfold scaledParam
      rw [Set.coe_projIcc,Set.coe_projIcc]
      exact max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_right
        (show C≤c from min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    exact lm_failure_decreasing (by omega) _ _ (hp.trans hpp)
  have hone := tendsto_const_nhds (x := (1:ℝ)).sub hz
  simp only [sub_zero] at hone
  refine hone.congr ?_
  intro n
  have hE : {Y : Set (Finset (Fin n)) | SimplyConnectedSpace (LMRootNull.K Y).Realization}
      = (lmSCFailure n)ᶜ := by ext Y; simp [lmSCFailure]
  rw [hE,probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]

end RandomThresholds.LMWeakSupply
