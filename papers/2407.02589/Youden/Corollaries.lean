module

public import Youden.Main
public import Youden.ConvexPosition
public import Youden.FiniteValues

@[expose] public section
noncomputable section
namespace Youden
open MeasureTheory Set

/-- Corollary 5. The probability that five independent standard Gaussian
points in three dimensions are in convex position. -/
theorem cor5 : gaussPts 5 3 {x | ConvexPosition x} =
    ENNReal.ofReal (1/2 + 5/Real.pi * Real.arcsin (1/4)) := by
  have : IsProbabilityMeasure (gaussPts 5 3) := by unfold gaussPts; infer_instance
  have eq : {x : Fin 5 → Pt 3 | ConvexPosition x} =ᵐ[gaussPts 5 3] smallSideEq 3 2 := by
    filter_upwards [ae_radon_unique 3] with x hx
    exact convex_five_iff (radon_exists x) hx
  rw [measure_congr eq]
  have h := congrArg ENNReal.toReal (thm4 (d:=3) (k:=2) (by decide))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, david_five] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  rw [h]
  ring

end Youden
