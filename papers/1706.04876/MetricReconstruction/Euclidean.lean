module

public import TopComb.MetricThickening.Complex
public import TopComb.MetricThickening.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Maps from metric thickenings to Euclidean space: Lemma 5.2 of arXiv:1706.04876

A function `f : X → ℝⁿ` induces the map `K^m → ℝⁿ`, `Σ λᵢ xᵢ ↦ Σ λᵢ f(xᵢ)`
(`linearExtEuclidean`). If `f` is continuous and bounded, so is the induced map (`lemma_5_2`); if
`f` is `c`-Lipschitz, so is the induced map (`lemma_5_2_lipschitzWith`, the sentence after the
proof of Lemma 5.2).
-/

noncomputable section

open TopComb Set

namespace MetricReconstruction

variable {X S : Type*} [SetLike S (Finset X)] {K : S} {n : ℕ}

/-- The map `K^m → ℝⁿ`, `Σ λᵢ xᵢ ↦ Σ λᵢ f(xᵢ)`, induced by a function `f : X → ℝⁿ`. -/
def linearExtEuclidean (f : X → EuclideanSpace ℝ (Fin n)) (μ : ComplexThickening K) :
    EuclideanSpace ℝ (Fin n) :=
  μ.1.weights.sum fun x t => t • f x

/-- The coordinates of the induced map are the integrals of the coordinates of `f`. -/
theorem linearExtEuclidean_apply (f : X → EuclideanSpace ℝ (Fin n)) (μ : ComplexThickening K)
    (i : Fin n) :
    linearExtEuclidean f μ i = FiniteProbability.linearExt (fun x => f x i) μ.1 := by
  simp [linearExtEuclidean, FiniteProbability.linearExt, Finsupp.sum]

/-- The induced map takes values in the convex hull of the range of `f`. -/
theorem linearExtEuclidean_mem_convexHull (f : X → EuclideanSpace ℝ (Fin n))
    (μ : ComplexThickening K) : linearExtEuclidean f μ ∈ convexHull ℝ (range f) :=
  (convex_convexHull ℝ _).sum_mem (fun x _ => μ.1.nonneg x) μ.1.total
    fun x _ => subset_convexHull ℝ _ (mem_range_self x)

variable [MetricSpace X]

/-- **Lemma 5.2** of arXiv:1706.04876: if `f : X → ℝⁿ` is continuous and bounded, then so is the
induced map `K^m → ℝⁿ`. -/
theorem lemma_5_2 (f : X → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
    (hb : Bornology.IsBounded (range f)) :
    Continuous (linearExtEuclidean f : ComplexThickening K → _) ∧
      Bornology.IsBounded (range (linearExtEuclidean f : ComplexThickening K → _)) := by
  refine ⟨?_, (isBounded_convexHull.mpr hb).subset
    (range_subset_iff.mpr (linearExtEuclidean_mem_convexHull f))⟩
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have heq : (linearExtEuclidean f : ComplexThickening K → _) = fun μ =>
      WithLp.toLp 2 fun i => FiniteProbability.linearExt (fun x => f x i) μ.1 := by
    funext μ
    ext i
    simp [linearExtEuclidean_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine (FiniteProbability.continuous_linearExt ((PiLp.continuous_apply 2 _ i).comp hf)
    ⟨C, fun x => ?_⟩).comp continuous_subtype_val
  calc |f x i| = ‖f x i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f x‖ := PiLp.norm_apply_le (f x) i
    _ ≤ C := hC _ (mem_range_self x)

/-- The sentence after the proof of Lemma 5.2 of arXiv:1706.04876: if `f : X → ℝⁿ` is
`c`-Lipschitz, then so is the induced map `K^m → ℝⁿ`. -/
theorem lemma_5_2_lipschitzWith {c : NNReal} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith c f) :
    LipschitzWith c (linearExtEuclidean f : ComplexThickening K → _) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν => ?_
  refine FiniteProbability.le_mul_dist_of_forall_coupling c.2 fun π => ?_
  have hfst : linearExtEuclidean f μ = π.weights.sum fun p t => t • f p.1 := by
    rw [linearExtEuclidean, ← π.fst_eq]
    simp [Finsupp.sum_mapDomain_index, add_smul]
  have hsnd : linearExtEuclidean f ν = π.weights.sum fun p t => t • f p.2 := by
    rw [linearExtEuclidean, ← π.snd_eq]
    simp [Finsupp.sum_mapDomain_index, add_smul]
  rw [dist_eq_norm, hfst, hsnd, ← Finsupp.sum_sub]
  calc ‖π.weights.sum fun p t => t • f p.1 - t • f p.2‖
      ≤ ∑ p ∈ π.weights.support, ‖π.weights p • f p.1 - π.weights p • f p.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ π.weights.support, c * (π.weights p * dist p.1 p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (π.nonneg p), ← dist_eq_norm]
        calc π.weights p * dist (f p.1) (f p.2) ≤ π.weights p * (c * dist p.1 p.2) :=
              mul_le_mul_of_nonneg_left (hf.dist_le_mul _ _) (π.nonneg p)
          _ = c * (π.weights p * dist p.1 p.2) := by ring
    _ = c * π.cost := by rw [← Finset.mul_sum]; rfl

end MetricReconstruction
