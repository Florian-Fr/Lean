module

public import MetricGeometry.Chapter5.Section5RiemannianVolume

/-!
# Chapter 5, Section 1: Riemannian area

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1, p. 147: the
formula for the Riemannian area in coordinates, and its generalization to all dimensions.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Module TauCeti
open scoped ENNReal Manifold ContDiff

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Exercise 5.1.17, 3** (p. 147): in coordinates `φ : U → M`, `U ⊆ ℝⁿ`, with metric coefficients
`gᵢⱼ`, the integral of `√det (gᵢⱼ)` over `Ω` is the `n`-dimensional Hausdorff measure of `φ(Ω)` for
the Riemannian distance. -/
theorem exercise_5_1_17_3 {n : ℕ} (hn : finrank ℝ E = n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContMDiffOn (𝓡 n) I 1 φ U)
    (hinj : InjOn φ U) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hΩU : Ω ⊆ U) :
    ∫⁻ x in Ω, ENNReal.ofReal √(Matrix.of fun i j ↦
      inner ℝ (mfderiv (𝓡 n) I φ x (EuclideanSpace.single i (1 : ℝ)))
        (mfderiv (𝓡 n) I φ x (EuclideanSpace.single j (1 : ℝ)))).det = μHE[n] (φ '' Ω) := by
  rw [← theorem_5_5_5 hn hU hφ hinj hΩ hΩU, definition_5_5_1, hn]

/-- **Exercise 5.1.17, 2** (p. 147): let `φ : U → M`, `U ⊆ ℝ²`, be a coordinate system of a surface
with a Riemannian metric, with the coefficients `E = ⟨X, X⟩`, `F = ⟨X, Y⟩`, `G = ⟨Y, Y⟩` for the
coordinate vectors `X`, `Y`. Then the integral of `√(E G - F²)` over `Ω` is the two-dimensional
Hausdorff measure of `φ(Ω)`. -/
theorem exercise_5_1_17_2 (hn : finrank ℝ E = 2) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {φ : EuclideanSpace ℝ (Fin 2) → M} (hφ : ContMDiffOn (𝓡 2) I 1 φ U)
    (hinj : InjOn φ U) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω) (hΩU : Ω ⊆ U) :
    letI X := fun x ↦ mfderiv (𝓡 2) I φ x (EuclideanSpace.single 0 (1 : ℝ))
    letI Y := fun x ↦ mfderiv (𝓡 2) I φ x (EuclideanSpace.single 1 (1 : ℝ))
    ∫⁻ x in Ω, ENNReal.ofReal
      √(inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) - inner ℝ (X x) (Y x) ^ 2) = μHE[2] (φ '' Ω) := by
  rw [← exercise_5_1_17_3 hn hU hφ hinj hΩ hΩU]
  refine lintegral_congr fun x ↦ ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [sq]
  nth_rewrite 4 [real_inner_comm]
  rfl

end MetricGeometry
