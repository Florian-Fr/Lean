module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Real.Sqrt

/-!
# Chapter 5, Section 1: comparison of a Riemannian metric with a Euclidean metric

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1, p. 147: near a point
`p` the lengths of vectors for a continuous Riemannian metric are close to their lengths for the
scalar product at `p`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MetricGeometry

/-- **Exercise 5.1.17, 1** (p. 147), Lemma 5.1.16: let `g` associate with every point `q` of a space
of coordinates a scalar product `g q` on `V`, continuously in `q`. Then the ratio of the lengths of
a vector for `g q` and for `g p` tends to one for `q → p`, uniformly in the vector. -/
theorem exercise_5_1_17_1 {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {g : X → V →L[ℝ] V →L[ℝ] ℝ} {p : X}
    (hg : ContinuousAt g p) (hpos : ∀ q, ∀ v ≠ 0, 0 < g q v v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ v ≠ 0, |√(g q v v) / √(g p v v) - 1| < ε := by
  obtain ⟨m, hm, hmv⟩ : ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ g p v v := by
    rcases subsingleton_or_nontrivial V with h | h
    · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
    · have hc : ContinuousOn (fun v ↦ g p v v) (Metric.sphere (0 : V) 1) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.comp
          ((g p).continuous.prodMk continuous_id)).continuousOn
      obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.2 zero_le_one) hc
      refine ⟨g p v₀ v₀, hpos p v₀ (ne_zero_of_mem_unit_sphere ⟨v₀, hv₀⟩), fun v ↦ ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have h1 : g p v₀ v₀ ≤ g p (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hv])
        have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
        simp only [map_smul, smul_apply, smul_eq_mul] at h1
        calc g p v₀ v₀ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * g p v v) * ‖v‖ ^ 2 := by gcongr
          _ = g p v v := by field_simp
  have hmε : 0 < m * ε := by positivity
  filter_upwards [hg.eventually (Metric.ball_mem_nhds (g p) hmε)] with q hq v hv
  have hp := hpos p v hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : |g q v v - g p v v| < ε * g p v v := by
    calc |g q v v - g p v v| = ‖(g q - g p) v v‖ := by simp
      _ ≤ ‖g q - g p‖ * ‖v‖ * ‖v‖ := (g q - g p).le_opNorm₂ v v
      _ < m * ε * ‖v‖ * ‖v‖ := by
          rw [← dist_eq_norm (g q) (g p)]
          gcongr
      _ = ε * (m * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact hmv v
  have h2 : |g q v v / g p v v - 1| < ε := by
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    exact h1
  rw [← Real.sqrt_div (hpos q v hv).le]
  set r := g q v v / g p v v
  have hr : 0 ≤ r := (div_pos (hpos q v hv) hp).le
  refine lt_of_le_of_lt ?_ h2
  have h3 : r - 1 = (√r - 1) * (√r + 1) := by
    nth_rewrite 1 [← Real.sq_sqrt hr]
    ring
  rw [h3, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _)
    ((le_add_of_nonneg_left (Real.sqrt_nonneg r)).trans (le_abs_self _))

end MetricGeometry
