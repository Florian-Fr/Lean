import RandomThresholds.LowerFlagRootActual
import RandomThresholds.LocalGlobalLMRootProbability
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal Pruning

theorem lm_root_population_strict {c β ε ν' : ℝ}
    (hc : 0<c) (hc1 : c≤1) (hβ : 0<β)
    (hε : 0<ε) (hν' : (256/27:ℝ)*Real.exp ε<ν') (hρ : ν'*c^2<1)
    (N : ℕ→ℕ) (hN : ∀ᶠ n in atTop,N n≤localChartCutoff n)
    (hmass : Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
        (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n:ℝ)^3/192 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
            (strictClassCutoff β) N n) Y).card}) atTop (𝓝 0) := by
  have hν : 0<(256/27:ℝ)*Real.exp ε := by positivity
  have hmass' := hmass
  simp_rw [rootCandidateWeight_sum_variable] at hmass'
  have hchild := augmented_firstRole_weight_eventually_le (scaledParam 2 c) (lmStrictCodeSmall β)
    (fun _ w=>lmDecodedCandidate w.2.2) hν hν' hmass'
  apply lm_actual_root_population_relative hε hν'.le hc hc1 hρ
    (show 0≤β+1 by linarith) (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
    (strictClassCutoff β) N (lmStrictAugmentedFamily β) lmStrictAugmentedCandidate
    (strictCutoff_le_crude hβ)
    (by filter_upwards [hN,chartCutoff_le_crude hβ] with n hn hcap; exact hn.trans hcap)
    _ hchild
  filter_upwards with n
  intro Y P hcert hsmall
  have h := lm_certified_small_covered β Y P hcert hsmall
  refine ⟨?_,h.2⟩
  intro V hV
  exact (h.1 V hV).trans (by unfold strictClassCutoff; omega)

end RandomThresholds
