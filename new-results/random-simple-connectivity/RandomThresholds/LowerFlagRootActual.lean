import RandomThresholds.LowerFinalAssembly
import RandomThresholds.LocalGlobalFlagRootProbability
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal Pruning PlanarEnumeration

theorem strictCutoff_le_crude {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n in atTop,strictClassCutoff β n≤crudeRoleCap (β+1) n :=
  (strictRoleCap_eventually_le_crude hβ).mono fun n hn => (strictRoleCap_bounds β n).1.trans hn

theorem chartCutoff_le_crude {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n in atTop,localChartCutoff n≤crudeRoleCap (β+1) n := by
  filter_upwards [strictRoleCap_eventually_le_crude hβ,strictClassCutoff_eventually_gt_one hβ] with n hn hL
  exact (Nat.le_mul_of_pos_right _ (by omega : 0<strictClassCutoff β n)).trans
    ((strictRoleCap_bounds β n).2.trans hn)

theorem flag_root_population_strict {c β t ν0 ε ν' : ℝ}
    (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (ht : 0<t) (ht' : t<1/2) (hν0 : ν0=(fuseZ t)⁻¹) (hν01 : 1≤ν0)
    (hε : 0<ε) (hν' : ν0*Real.exp ε<ν') (hρ : ν'*c^3<1)
    (N : ℕ→ℕ) (hN : ∀ᶠ n in atTop,N n≤localChartCutoff n)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
        (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagActualRootEvent (fun n G=>flagMergerObstruction G (localChartCutoff n))
            (strictClassCutoff β) N n) G).card}) atTop (𝓝 0) := by
  have hν : 0<ν0*Real.exp ε := by positivity
  have hmass' := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hmass'
  have hchild := augmented_firstRole_weight_eventually_le (scaledParam 3 c) (flagStrictCodeSmall β)
    (fun _ w=>w.2.2) hν hν' hmass'
  let κ (n : ℕ) := {w // w∈flagStrictAugmentedFamily β n}
  let F (n : ℕ) : Finset (κ n) := univ
  let C (n : ℕ) (w : κ n) := flagStrictAugmentedCandidate n w.val
  have hchild' : ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 3 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card) ≤ 
        (ν'/(ν0*Real.exp ε))*n := by
    filter_upwards [hchild] with n hn
    rw [firstRoleCandidates_weight] at hn ⊢
    change (∑ y : κ n,((flagStrictAugmentedCandidate n y.val).labels.card:ℝ)*
      (scaledParam 3 c n:ℝ)^(flagStrictAugmentedCandidate n y.val).tests.card) ≤ _
    rw [←Finset.sum_attach] at hn
    exact hn
  apply flag_actual_root_population_relative ht ht' hν0 hν01 hε hν'.le hc hc1 hρ
    (show 0≤β+1 by linarith) (fun n G=>flagMergerObstruction G (localChartCutoff n))
    (strictClassCutoff β) N F C
    (strictCutoff_le_crude hβ)
    (by filter_upwards [hN,chartCutoff_le_crude hβ] with n hn hcap; exact hn.trans hcap)
    (Eventually.of_forall fun n w _=>flag_strict_augmented_internal β n w.val w.property) _ hchild'
  filter_upwards with n
  intro G P hcert hsmall V hV
  obtain ⟨w,hw,hl,_,_,ht⟩ := (flag_certified_small_covered β G P hcert hsmall).2 V hV
  exact ⟨⟨w,hw⟩,mem_univ _,hl,ht⟩


theorem lower_entropy_slack {c ν0 : ℝ} {d : ℕ}
    (hc : 0<c) (hν0 : 0<ν0) (hr : ν0*c^d<1) :
    ∃ ε ν' : ℝ,0<ε ∧ ν0*Real.exp ε<ν' ∧ 0<ν'*c^d ∧ ν'*c^d<1 := by
  let ρ := ν0*c^d
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hlog : Real.log ρ<0 := Real.log_neg hρ hr
  let ε := -(Real.log ρ)/3
  have hε : 0<ε := by dsimp [ε]; linarith
  let ν' := ν0*Real.exp (2*ε)
  refine ⟨ε,ν',hε,?_,by dsimp [ν']; positivity,?_⟩
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hν0
  · have he : ν'*c^d=Real.exp (Real.log ρ/3) := by
      calc
        _=ρ*Real.exp (2*ε) := by dsimp [ν',ρ]; ring
        _=Real.exp (Real.log ρ)*Real.exp (2*ε) := by rw [Real.exp_log hρ]
        _=Real.exp (Real.log ρ+2*ε) := (Real.exp_add _ _).symm
        _=_ := by congr 1; dsimp [ε]; ring
    rw [he]
    exact Real.exp_lt_one_iff.mpr (by linarith)

theorem flag_relative_entropy_parameters {c : ℝ} (hc : 0<c) (hcrit : c<flagCritical) :
    ∃ t ν0 ε ν' : ℝ,0<t ∧ t<1/2 ∧ ν0=(fuseZ t)⁻¹ ∧ 1≤ν0 ∧
      0<ε ∧ ν0*Real.exp ε<ν' ∧ 0<ν'*c^3 ∧ ν'*c^3<1 := by
  have h := (flag_subcritical_iff hc.le).mp hcrit
  change (27/4:ℝ)*c^3<1 at h
  have hx : c^3<4/27 := by linarith
  obtain ⟨t,ht,ht',hactivity,_⟩ := exists_subcritical_parameter hx
  let ν0 := (fuseZ t)⁻¹
  have hz : 0<fuseZ t := by unfold fuseZ; positivity
  have hz1 := ActualMarkedEntropy.fuseZ_lt_critical ht ht'
  have hν0 : 1≤ν0 := by
    dsimp [ν0]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hz).mpr (by linarith)
  have hν0c : ν0*c^3<1 := by
    dsimp [ν0]
    rw [inv_mul_eq_div]
    exact (div_lt_one hz).mpr hactivity
  obtain ⟨ε,ν',hε,hν',hρ,hρ1⟩:=lower_entropy_slack hc (show 0<ν0 by linarith) hν0c
  exact ⟨t,ν0,ε,ν',ht,ht',rfl,hν0,hε,hν',hρ,hρ1⟩

theorem lm_relative_entropy_parameters {c : ℝ} (hc : 0<c) (hcrit : c<lmCritical) :
    ∃ ε ν' : ℝ,0<ε ∧ (256/27:ℝ)*Real.exp ε<ν' ∧ 0<ν'*c^2 ∧ ν'*c^2<1 :=
  lower_entropy_slack hc (by norm_num) ((lm_subcritical_iff hc.le).mp hcrit)

end RandomThresholds
