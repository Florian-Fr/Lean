module

public import TopComb.MetricEmbeddings.DistanceSums
public import TopComb.MetricEmbeddings.HammingCube

/-!
# Chapter 15: The Hamming cube

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.4, p. 370.
-/

public section

open TopComb.MetricEmbeddings

namespace LecturesOnDiscreteGeometry

/-- **The ratio of sums of squared distances** (p. 370). For a finite metric space `(V, ρ)` and sets
`E, F` of pairs of points let `ρ²(E)` be the sum of `ρ(u, v)²` over the pairs of `E`, and
`R(ρ) = √(ρ²(F) / ρ²(E))`. If `f` is a `D`-embedding of `V` into a metric space and `σ` are the
distances of the images, then `R(σ) ≥ R(ρ) / D`. For maps to Euclidean spaces an inequality
`σ²(F) ≤ c σ²(E)` holds in general if it holds for all maps to the real line. -/
theorem page_370_ratio {V : Type*} [Fintype V] [MetricSpace V] (E F : Finset (V × V)) :
    (∀ {Y : Type*} [MetricSpace Y] (f : V → Y) (D : ℝ), IsDEmbedding D f →
      √((∑ e ∈ F, dist e.1 e.2 ^ 2) / ∑ e ∈ E, dist e.1 e.2 ^ 2) / D ≤
        √((∑ e ∈ F, dist (f e.1) (f e.2) ^ 2) / ∑ e ∈ E, dist (f e.1) (f e.2) ^ 2)) ∧
    ∀ c : ℝ,
      (∀ g : V → ℝ, ∑ e ∈ F, (g e.1 - g e.2) ^ 2 ≤ c * ∑ e ∈ E, (g e.1 - g e.2) ^ 2) →
        ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : V → H),
          ∑ e ∈ F, ‖f e.1 - f e.2‖ ^ 2 ≤ c * ∑ e ∈ E, ‖f e.1 - f e.2‖ ^ 2 := by
  classical
  constructor
  · intro Y _ f D hf
    have h := IsDEmbeddingOf.distanceRatio_le hf (fun u v => dist_nonneg) (pairWeight_nonneg E)
      (pairWeight_nonneg F)
    rw [distanceRatio, distanceRatio] at h
    simp only [sqSum_pairWeight] at h
    rw [div_le_iff₀ (IsDEmbeddingOf.pos hf), mul_comm]
    exact h
  · intro c hg H _ _ f
    have hc : ∀ σ : V → V → ℝ, sqSum (fun u v => c * pairWeight E u v) σ =
        c * ∑ e ∈ E, σ e.1 e.2 ^ 2 := fun σ => by
      rw [← sqSum_pairWeight]
      simp only [sqSum, Finset.mul_sum, mul_assoc]
    have h := sqSum_le_of_real (φ := pairWeight F) (η := fun u v => c * pairWeight E u v)
      (fun g => by
        rw [hc, sqSum_pairWeight]
        simpa only [Real.dist_eq, sq_abs] using hg g) f
    rw [hc, sqSum_pairWeight] at h
    simpa only [dist_eq_norm] using h

/-- **Theorem 15.4.1** (p. 370). Let `f` be a map from the vertices of the Hamming cube of dimension
`m` to a Euclidean space of any dimension. If `f` is a `D`-embedding for the Hamming distance, then
`D ≥ √m`. -/
theorem theorem_15_4_1 {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : (Fin m → Bool) → E) {D : ℝ}
    (hf : IsDEmbeddingOf D (fun u v => (hammingDist u v : ℝ)) f) : √m ≤ D :=
  sqrt_le_of_isDEmbeddingOf_hammingDist hf

/-- **The bound of 15.4.1 is the best possible** (p. 370). The inclusion of `{0, 1}^m`, `m ≥ 1`, in
`ℓ_2^m` is a `√m`-embedding of the Hamming cube, and its distortion is `√m`. -/
theorem page_370_inclusion {m : ℕ} (hm : 1 ≤ m) :
    IsDEmbeddingOf √m (fun u v : Fin m → Bool => (hammingDist u v : ℝ))
      (fun u => (WithLp.toLp 2 fun i => if u i then 1 else 0 : EuclideanSpace ℝ (Fin m))) ∧
    distortion (fun u : Hamming fun _ : Fin m => Bool =>
      (WithLp.toLp 2 fun i => if Hamming.ofHamming u i then 1 else 0 :
        EuclideanSpace ℝ (Fin m))) = ENNReal.ofReal √m :=
  ⟨isDEmbeddingOf_cubeInclusion hm, distortion_cubeInclusion hm⟩

end LecturesOnDiscreteGeometry
