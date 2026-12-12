module

public import RamosCounterexamples.CommonNormals
public import TopComb.PhaseRetrieval.Numbers

/-!
# The upper Gaussian threshold

The common normal space loses at most `m - 1` dimensions.  At dimensions
`d ≥ m + rho m`, its compressed covariance family would have to retrieve phase
above the maximal possible dimension if a common equipartition did not exist. This is the
upper bound in Theorem 3.3 of arXiv:2609.26723.
-/

@[expose] public section

namespace RamosCounterexamples

open TopComb.MassPartition TopComb.PhaseRetrieval

open Module

variable {m d : ℕ}

/-- At and above `m + rho m`, every family of `m` nondegenerate Gaussian
measures admits a common equipartition by two affine hyperplanes. -/
theorem gaussEquipartProp_of_threshold_le (hm : 1 ≤ m) (hd : m + rho m ≤ d) :
    GaussEquipartProp m d := by
  intro c S hS
  let i₀ : Fin m := ⟨0, by omega⟩
  apply (commonEquipartition_iff_not_doesPR_compressed c S hS i₀).mpr
  intro hPR
  have hcompressed : PRPSD m (finrank ℝ (normalSpace c i₀)) :=
    ⟨fun i => compressedMatrix (normalSpace c i₀) (S i),
      fun i => (compressedMatrix_posDef (normalSpace c i₀) (hS i)).posSemidef, hPR⟩
  have hdim := normalSpace_finrank_lower c i₀
  have hr : rho m < finrank ℝ (normalSpace c i₀) := by omega
  exact not_prpsd_of_rho_lt hr hcompressed

end RamosCounterexamples
