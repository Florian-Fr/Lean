module

public import MetricReconstruction.RotationQuotientCodimensionThreeCyclic
public import MetricReconstruction.RotationQuotientIntegralRank
import MetricReconstruction.RotationQuotientRationalDuality

public section

/-! # Rank in codimension three of rotation quotients -/

noncomputable section

open CategoryTheory TauCeti

namespace MetricReconstruction

open RegularFrame

/-- Codimension-three integral homology has rank one in sphere dimensions at least four. -/
theorem finrank_rotationQuotientCodimensionThreeIntegralHomology_of_ge_four
    (n : ℕ) (hn : 4 ≤ n) :
    Module.finrank ℤ (rotationQuotientCodimensionThreeHomology n) = 1 := by
  let X := TopCat.of (SimplexRotationQuotient n)
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  exact (finrank_singularHomology_int_eq_rat X (d - 3)).trans
    ((finrank_rotationQuotientRationalHomology_eq_compl n (by omega) 3 (d - 3) (by omega)).symm.trans
      (finrank_rotationQuotientRationalHomology_three n hn))

end MetricReconstruction
