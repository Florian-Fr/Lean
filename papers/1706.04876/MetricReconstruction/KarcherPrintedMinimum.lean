module

public import MetricReconstruction.KarcherRadialProjection

@[expose] public section

/-!
# The Karcher mean of Section 4 in the printed form

Section 4 of the paper fixes `ρ > 0` with (i) every ball of radius `ρ` convex and (ii)
`2ρ < (π/2) Δ^{-1/2}` for an upper sectional-curvature bound `Δ > 0`. For a probability measure
`μ` supported in an open ball `B` of radius at most `ρ`, the function
`P_μ(x) = ½ ∫ d(x, y)² dμ(y)` on the closed ball `B̄` has a unique minimum, and it lies in `B`.

`karcherMinimum_closedBall_printed` states this for finite laws, with the convexity radius `ρ(M)`
in place of (i). `karcherFun μ` is `2 P_μ`, which has the same minimizers. The minimizer is also
the unique global minimizer of `karcherFun μ`.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Section 4, the Karcher mean as printed.** Let `κ > 0` bound the sectional curvature from
above, `ρ ≤ ρ(M)` and `2ρ < (π/2) κ^{-1/2}`. If a finite law `μ` is supported in the open ball
`B(c, r)` with `r ≤ ρ`, then `karcherFun μ` restricted to the closed ball `B̄(c, r)` has exactly
one minimizer, this minimizer lies in `B(c, r)`, and it is the unique global minimizer. -/
theorem karcherMinimum_closedBall_printed {κ ρ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal ρ ≤ convexityRadius M)
    (hii : 2 * ρ < π / 2 * (√κ)⁻¹) (hrρ : r ≤ ρ) {μ : FiniteProbability M} {c : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    ∃ y ∈ ball c r, IsMinOn (karcherFun μ) (closedBall c r) y ∧
      (∀ z ∈ closedBall c r, IsMinOn (karcherFun μ) (closedBall c r) z → z = y) ∧
      ∀ z, karcherFun μ y ≤ karcherFun μ z := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  have hr : 0 < r := pos_of_mem_ball (hs x₀ hx₀)
  have hsk : 0 < √κ := sqrt_pos.mpr hκ
  have hρκ : √κ * ρ < π / 4 := by
    have h := mul_lt_mul_of_pos_left hii hsk
    rw [show √κ * (π / 2 * (√κ)⁻¹) = π / 2 by field_simp] at h
    linarith
  have hrκ : √κ * r ≤ π / 3 :=
    ((mul_le_mul_of_nonneg_left hrρ hsk.le).trans hρκ.le).trans (by linarith [pi_pos])
  have hrM : ENNReal.ofReal r ≤ convexityRadius M := (ENNReal.ofReal_le_ofReal hrρ).trans hρ
  obtain ⟨⟨y, hy, hyu⟩, hball⟩ :=
    unique_karcherMean_mem_openBall_of_le_convexityRadius hκ hK hrM hrκ hs
  have hymin : ∀ z, karcherFun μ y ≤ karcherFun μ z := (isFrechetBarycenter_two_iff μ y).mp hy
  have hyB : y ∈ ball c r := hball y hy
  refine ⟨y, hyB, fun z _ => hymin z, fun z _ hz => hyu z ?_, hymin⟩
  refine (isFrechetBarycenter_two_iff μ z).mpr fun w => ?_
  exact (hz (ball_subset_closedBall hyB)).trans (hymin w)

end MetricReconstruction
