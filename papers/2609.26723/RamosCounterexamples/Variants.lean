module

public import RamosCounterexamples.Results
public import TopComb.MassPartition.Ellipsoid

/-!
# Smooth densities and compactly supported counterexamples

Two remarks of arXiv:2609.26723 on the measures of Theorem 1.1: they have smooth, everywhere
positive densities (after Theorem 1.1), and the Gaussians may be replaced by the uniform measures
on the ellipsoids `E_i = c_i + Σ_i^{1/2} B^d` (end of Section 4). The latter rests on the
equipartition criterion for ellipsoids,
`TopComb.MassPartition.isEquipartition_uniformEllipsoid_iff`: two hyperplanes equipartition the
uniform measure on `E_i` exactly when they equipartition `N(c_i, Σ_i)`. The uniform measure on
`E_i` has center `c_i` and covariance matrix `Σ_i/(d+2)` (`ellipsoid_center_covariance`).
-/

@[expose] public section

noncomputable section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval ProbabilityTheory MeasureTheory
open scoped ContDiff

/-- Theorem 1.1 of arXiv:2609.26723 with the remark after it: the `4n−2` nondegenerate Gaussian
measures on `ℝ^{6n−3}` without a common equipartition have smooth, everywhere positive densities. -/
theorem theorem_1_1_smooth_densities {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c : Fin (4 * n - 2) → E (6 * n - 3))
      (S : Fin (4 * n - 2) → Matrix (Fin (6 * n - 3)) (Fin (6 * n - 3)) ℝ),
      (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => multivariateGaussian (c i) (S i)) ∧
        ∀ i, ∃ f : E (6 * n - 3) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
          multivariateGaussian (c i) (S i) = volume.withDensity fun x => ENNReal.ofReal (f x) := by
  obtain ⟨c, S, hS, h⟩ := theorem_1_1 hn
  exact ⟨c, S, hS, h, fun i => multivariateGaussian_has_smooth_positive_density (hS i) (c i)⟩

/-- Lemma 3.2 of arXiv:2609.26723 with uniform measures on ellipsoids (end of Section 4): phase
retrieval by `m` positive semidefinite forms on `ℝ^r` gives `m` ellipsoids
`c_i + Σ_i^{1/2} B^{m+r-1}` whose uniform measures have no common equipartition. -/
theorem lemma_3_2_ellipsoids {m r : ℕ} (h : PRPSD m r) (hm : 1 ≤ m) :
    ∃ (c : Fin m → E (m + r - 1))
      (S : Fin m → Matrix (Fin (m + r - 1)) (Fin (m + r - 1)) ℝ),
      (∀ i, (S i).PosDef) ∧
        ¬ CommonEquipartition (fun i => uniformEllipsoid (c i) (S i)) := by
  obtain ⟨c, S, hS, hc⟩ := lemma_3_2 h hm
  exact ⟨c, S, hS, by rwa [commonEquipartition_uniformEllipsoid_iff hS]⟩

/-- Theorem 1.1 of arXiv:2609.26723 with compact support (end of Section 4): there are `4n−2`
ellipsoids in `ℝ^{6n−3}` whose uniform probability measures have no common equipartition by two
affine hyperplanes. -/
theorem theorem_1_1_ellipsoids {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c : Fin (4 * n - 2) → E (6 * n - 3))
      (S : Fin (4 * n - 2) → Matrix (Fin (6 * n - 3)) (Fin (6 * n - 3)) ℝ),
      (∀ i, (S i).PosDef) ∧ (∀ i, IsCompact (ellipsoid (c i) (S i))) ∧
        ¬ CommonEquipartition (fun i => uniformEllipsoid (c i) (S i)) := by
  obtain ⟨c, S, hS, h⟩ := theorem_1_1 hn
  exact ⟨c, S, hS, fun i => isCompact_ellipsoid _ _,
    by rwa [commonEquipartition_uniformEllipsoid_iff hS]⟩

open Matrix in
/-- End of Section 4 of arXiv:2609.26723: for positive definite `Σ`, the uniform probability
measure on the ellipsoid `c + Σ^{1/2} B^d` has center `c` and covariance matrix `Σ/(d+2)`. The
center is the mean, and the covariance is Mathlib's covariance form `covarianceBilin`, whose value
at `(x, y)` is the covariance of `⟪x, ·⟫` and `⟪y, ·⟫`. -/
theorem ellipsoid_center_covariance {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (c : E d) :
    IsProbabilityMeasure (uniformEllipsoid c S) ∧ ∫ x, x ∂uniformEllipsoid c S = c ∧
      ∀ x y : E d, covarianceBilin (uniformEllipsoid c S) x y = x.ofLp ⬝ᵥ S *ᵥ y.ofLp / (d + 2) :=
  ⟨isProbabilityMeasure_uniformEllipsoid hS c, integral_id_uniformEllipsoid hS c,
    covarianceBilin_uniformEllipsoid hS c⟩

end RamosCounterexamples
