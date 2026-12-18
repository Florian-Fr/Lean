module

public import CoupledEmbeddability.GenericConfigurations
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Sard.Basic

@[expose] public section

/-!
# Small smooth perturbations of the rectangular difference

For one smooth scalar perturbation, the parameters producing a zero rectangular difference
are the image of a map from the rectangle configuration space. Where the scalar rectangular
difference is nonzero, that map is differentiable. In the strict dimension range of Theorem
1.7(a), its image is null by Sard's theorem, so avoiding parameters are dense.
-/

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {p q d : ℕ} [ChartedSpace (E p) M] [ChartedSpace (E q) N]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [IsManifold 𝓘(ℝ, E q) ∞ N]
  [LindelofSpace ((M × M) × (N × N))]

/-- Parameters for which the perturbed map has no zero rectangular differences on `K` are dense
if the scalar perturbation has nonvanishing rectangular difference there. -/
theorem dense_rectanglePerturbations {f : M × N → E d} {ψ : M × N → ℝ}
    {K : Set ((M × M) × (N × N))} (hd : 2 * (p + q) < d)
    (hf : ContMDiff ((𝓘(ℝ, E p)).prod (𝓘(ℝ, E q))) 𝓘(ℝ, E d) ∞ f)
    (hψ : ContMDiff ((𝓘(ℝ, E p)).prod (𝓘(ℝ, E q))) 𝓘(ℝ) ∞ ψ)
    (hK : ∀ z ∈ K, rectangleDifference ψ z ≠ 0) :
    Dense {v : E d | ∀ z ∈ K, rectangleDifference (fun x => f x + ψ x • v) z ≠ 0} := by
  let a : ((M × M) × (N × N)) → E d := rectangleDifference f
  let b : ((M × M) × (N × N)) → ℝ := rectangleDifference ψ
  let bad : ((M × M) × (N × N)) → E d := fun z => (b z)⁻¹ • (-a z)
  let I := ((𝓘(ℝ, E p)).prod (𝓘(ℝ, E p))).prod ((𝓘(ℝ, E q)).prod (𝓘(ℝ, E q)))
  have ha : ContMDiff I 𝓘(ℝ, E d) ∞ a := contMDiff_rectangleDifference hf
  have hb : ContMDiff I 𝓘(ℝ) ∞ b := contMDiff_rectangleDifference hψ
  have hdim : finrank ℝ ((E p × E p) × (E q × E q)) < finrank ℝ (E d) := by
    simp only [finrank_prod, finrank_euclideanSpace_fin]
    omega
  borelize (E d)
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, E d) (bad '' K) :=
    TauCeti.isNullSet_image_of_finrank_lt_finrank (I := I) hdim fun z hz =>
      ((hb.contMDiffAt.inv₀ (hK z hz)).smul ha.contMDiffAt.neg).mdifferentiableAt (by simp)
  have hdense : Dense (bad '' K)ᶜ := hnull.dense_compl
  refine hdense.mono ?_
  intro v hv z hz hzero
  refine hv ⟨z, hz, ?_⟩
  have hsum : a z + b z • v = 0 := by
    convert hzero using 1
    simp only [a, b, rectangleDifference, TopComb.Coupled.rectangularDifference, add_smul, sub_smul]
    abel
  have hsmul : b z • v = -(a z) := eq_neg_of_add_eq_zero_right hsum
  change (b z)⁻¹ • (-a z) = v
  rw [← hsmul, smul_smul, inv_mul_cancel₀ (hK z hz), one_smul]

end CoupledEmbeddability
