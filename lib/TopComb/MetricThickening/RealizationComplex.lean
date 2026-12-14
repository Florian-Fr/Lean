module

public import TopComb.MetricThickening.Complex
public import TopComb.MetricThickening.CommonSupport
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# Weak realizations and metric thickenings of simplicial complexes

For an abstract simplicial complex `K` on the points of a metric space `X`, a point of the weak
realization `|K|` (TauCeti's `AbstractSimplicialComplex.Realization`) is a finitely supported
probability law on `X` whose support is a face, so it is a point of the metric thickening `K^m`
(`TopComb.ComplexThickening.ofRealization`). This barycentric map is a bijection
(`ofRealization_bijective`) and continuous for every `K` (`continuous_ofRealization`,
Proposition 6.1 of arXiv:1706.04876): on each closed simplex the Wasserstein distance is at most
the diameter of the simplex times the `ℓ¹` distance of the barycentric coordinates. For a finite
vertex set the realization is compact, so the map is a homeomorphism (`realizationHomeomorph`,
Proposition 6.2 of arXiv:1706.04876).
-/

noncomputable section

open Topology Filter AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.ComplexThickening

variable {X : Type*} (K : AbstractSimplicialComplex X)

/-- The law `Σ λᵢ δ_{xᵢ}` of a point `Σ λᵢ xᵢ` of the weak realization `|K|`. -/
def ofRealization (p : Realization K) : ComplexThickening K :=
  ⟨⟨⟨p.1, Realization.nonneg K p, Realization.sum_eq_one K p⟩⟩, support_mem K p⟩

@[simp] theorem weights_ofRealization (p : Realization K) :
    (ofRealization K p).1.weights = p.1 := rfl

/-- The barycentric map `|K| → K^m` is a bijection. -/
theorem ofRealization_bijective : Function.Bijective (ofRealization K) := by
  refine ⟨fun p q h => Subtype.ext (congrArg (fun μ : ComplexThickening K => μ.1.weights) h),
    fun μ => ?_⟩
  have hμ : μ.1.weights ∈ (standardGeometricComplex K).space :=
    mem_realization_iff.mpr ⟨μ.1.weights.support, μ.2, by
      simpa only [Finset.coe_image] using
        mem_standardSimplex_iff.mpr ⟨μ.1.nonneg, μ.1.total, subset_rfl⟩⟩
  exact ⟨⟨μ.1.weights, hμ⟩, Subtype.ext (FiniteProbability.ext rfl)⟩

variable [MetricSpace X]

/-- On a closed simplex `σ` of `|K|`, the barycentric map moves by at most the diameter of `σ`
times the `ℓ¹` distance of the barycentric coordinates. -/
theorem dist_ofRealization_faceInclusion_le (σ : Face K) (p q : StandardSimplex σ.1) :
    dist (ofRealization K (faceInclusion K σ p)) (ofRealization K (faceInclusion K σ q)) ≤
      Metric.diam (σ.1 : Set X) * ∑ x ∈ σ.1, |(p.1 : X →₀ ℝ) x - (q.1 : X →₀ ℝ) x| := by
  have hsub (r : StandardSimplex σ.1) :
      (ofRealization K (faceInclusion K σ r)).1.weights.support ⊆ σ.1 := by
    rw [weights_ofRealization, faceInclusion_val]
    exact StandardSimplex.support_subset r
  have hD : ∀ x ∈ σ.1, ∀ y ∈ σ.1, dist x y ≤ Metric.diam (σ.1 : Set X) :=
    fun x hx y hy => Metric.dist_le_diam_of_mem σ.1.finite_toSet.isBounded hx hy
  have h := FiniteProbability.wasserstein1_le_mul_sum_abs _ _ hD (hsub p) (hsub q)
  rw [dist_eq]
  simpa only [weights_ofRealization, faceInclusion_val] using h

/-- The barycentric map `|K| → K^m` is continuous for the weak topology on `|K|` (Proposition 6.1
of arXiv:1706.04876). -/
theorem continuous_ofRealization : Continuous (ofRealization K) := by
  refine continuous_iff_faceInclusion.mpr fun σ => ?_
  have hcoord (x : X) : Continuous fun r : StandardSimplex σ.1 => (r.1 : X →₀ ℝ) x :=
    (continuous_apply x).comp continuous_induced_dom
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hbound : Tendsto (fun q : StandardSimplex σ.1 => Metric.diam (σ.1 : Set X) *
      ∑ x ∈ σ.1, |(q.1 : X →₀ ℝ) x - (p.1 : X →₀ ℝ) x|) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : StandardSimplex σ.1 => Metric.diam (σ.1 : Set X) *
        ∑ x ∈ σ.1, |(q.1 : X →₀ ℝ) x - (p.1 : X →₀ ℝ) x| :=
      continuous_const.mul (continuous_finsetSum _ fun x _ =>
        ((hcoord x).sub continuous_const).abs)
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun q => dist_ofRealization_faceInclusion_le K σ q p) hbound

/-- The barycentric map as a continuous map `|K| → K^m`. -/
def toThickening : C(Realization K, ComplexThickening K) :=
  ⟨ofRealization K, continuous_ofRealization K⟩

/-- For a finite vertex set, the barycentric map `|K| → K^m` is a homeomorphism (Proposition 6.2
of arXiv:1706.04876). -/
def realizationHomeomorph [Finite X] : Realization K ≃ₜ ComplexThickening K :=
  (continuous_ofRealization K).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (ofRealization_bijective K))

@[simp] theorem realizationHomeomorph_apply [Finite X] (p : Realization K) :
    realizationHomeomorph K p = ofRealization K p := rfl

/-- For a finite vertex set, the barycentric map `|K| → K^m` is a homeomorphism (Proposition 6.2
of arXiv:1706.04876). -/
theorem isHomeomorph_ofRealization [Finite X] : IsHomeomorph (ofRealization K) :=
  (realizationHomeomorph K).isHomeomorph

end TopComb.ComplexThickening
