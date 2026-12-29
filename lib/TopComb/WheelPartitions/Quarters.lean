module

public import TopComb.WheelPartitions.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Oriented quartering pairs

The two lines are described by signed linear coordinates, with
opposite signs two indices apart.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

/-- The cyclic indices of the sectors. -/
abbrev Idx := Fin 4

/-- The signed coordinate defining one half-plane. -/
def side (u : Idx → Plane) (b : Idx → ℝ) (i : Idx) (p : Plane) := ⟪u i, p⟫ - b i

/-- A sector is the intersection of consecutive half-planes. -/
def sector (u : Idx → Plane) (b : Idx → ℝ) (i : Idx) :=
  {p | 0 ≤ side u b i p ∧ 0 ≤ side u b (i+1) p}

/-- Each sector has a quarter of the total mass. -/
def Quarters (μ : Measure Plane) (u : Idx → Plane) (b : Idx → ℝ) : Prop :=
  (∀ i, u (i+2) = -u i) ∧ (∀ i, b (i+2) = -b i) ∧
  (∀ i, u i ≠ 0) ∧ (∀ i, μ.real (sector u b i) = 1/4)

end TopComb.WheelPartitions.Cobweb
