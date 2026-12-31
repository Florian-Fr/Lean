import RandomThresholds.GraphTransport
import RandomThresholds.TopologyMonodromy

/-! # Actual small quotient exclusion given the graph link Rayleigh bound -/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open scoped Classical
namespace RandomThresholds

/-- The actual topological fundamental group cannot surject onto a group
of size between two and q_n, at any graph vertex basepoint, on the
common high-probability graph event under the link Rayleigh hypothesis. -/
theorem no_small_actual_fundamental_quotient_eventually {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), smallQuotientGraphGood c n G →
      GraphLinkRayleigh G (1/10) →
      ∀ (Q : ℕ), 2 ≤ Q → Q ≤ quotientAlphabet n →
      ∀ {Γ : Type*} [Group Γ], (Γ ≃ Fin Q) →
        ∀ a : Fin n, ∀ q : FundamentalGroup
          (AbstractSimplicialComplex.Realization G.cliqueComplex)
          (AbstractSimplicialComplex.vertex G.cliqueComplex a) →* Γ,
          ¬ Function.Surjective q := by
  filter_upwards [no_small_flat_group_eventually hc hc1,spectral_repair_conditions_eventually,
    eventually_ge_atTop (1:ℕ)] with n h hspec hn G hG hRay Q hQ hq Γ _ e a q hsurj
  have hk : 0 < graphMinCodegree n := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    have hp := hspec.1
    rw [hz,Nat.mul_zero] at hp
    exact Nat.lt_irrefl _ hp
  have hcon := graphLowerGood_connected (by omega : 0<n) hk G hG.2.1
  obtain ⟨label,hinv,hflat,hconn⟩ := actual_clique_fundamental_quotient_labels G hcon a q hsurj
  exact h G hG hRay Q hQ hq e label ⟨hinv,hflat⟩ hconn

/-- The purely actual combinatorial graph event is already high probability.
This transfer adds only the independently formulated actual link
Rayleigh probability, rather than any abstract monodromy assumption. -/
theorem actual_small_quotient_failure_probability {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hRay : Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ GraphLinkRayleigh G (1/10)}) atTop (𝓝 0)) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | ¬ smallQuotientGraphGood c n G ∨ ¬ GraphLinkRayleigh G (1/10)}) atTop (𝓝 0) := by
  have h := negligible_union (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => {G | ¬ smallQuotientGraphGood c n G})
    (fun _n => {G | ¬ GraphLinkRayleigh G (1/10)})
    (smallQuotientGraphGood_whp hc hc1) hRay
  simpa only [Set.ofPred_or] using h

end RandomThresholds
