module

public import MetricReconstruction.RotationQuotientTopHomology
public import TopComb.Cohomology.PoincareDuality

public section

/-! # Ordinary Poincaré duality for simplex rotation quotients -/

noncomputable section

open CategoryTheory Module TopComb

namespace MetricReconstruction

open RegularFrame

local instance (n : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin ((n + 1).choose 2)))
    (SimplexRotationQuotient n) := rotationQuotientChartedSpace n

local instance (n : ℕ) : T2Space (SimplexRotationQuotient n) :=
  (simplexModuliHomeomorph n).symm.t2Space

local instance (n : ℕ) : CompactSpace (SimplexRotationQuotient n) := by
  let := compactSpace_rotation n
  exact inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- For `n ≥ 3`, capping with the integral orientation of the compact simplex
rotation quotient identifies its ordinary cohomology and singular homology
in complementary degrees. -/
def rotationQuotientPoincareDualityIso (n : ℕ) (hn : 3 ≤ n)
    (F : ModuleCat.{0} ℤ) (p q : ℕ) (h : p + q = (n + 1).choose 2) :
    (TopCat.of (SimplexRotationQuotient n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ F p ≅
      (TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology F q :=
  poincareDualityIso (rotationQuotientOrientation n hn) (by simp) F p q h

end MetricReconstruction
