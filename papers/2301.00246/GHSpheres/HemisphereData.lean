module

public import TopComb.Rips.Angular

@[expose] public section

/-! # Geometric data for the correspondence between adjacent spheres -/

namespace GHSpheres

open TopComb.Rips

open TopComb Real

/-- The equatorial belt is within π/6 of its projection. Each point of the
polar cap is within π/2 of an equatorial landmark, and the landmarks have
angular diameter at most 2π/3. -/
structure HemisphereGeometry (n : ℕ) where
  pole : Rips.S (n+1)
  equator : Rips.S n → Rips.S (n+1)
  equator_dist : ∀ y y', Rips.θ (equator y) (equator y') = Rips.θ y y'
  equator_pole : ∀ y, Rips.θ (equator y) pole = π/2
  belt : ∀ x, π/3 < Rips.θ x pole → Rips.θ x pole ≤ π/2 → ∃ y, Rips.θ x (equator y) ≤ π/6
  landmarks : Set (Rips.S n)
  landmark_dist : ∀ y ∈ landmarks, ∀ y' ∈ landmarks, Rips.θ y y' ≤ 2*π/3
  cap : ∀ x, Rips.θ x pole ≤ π/3 → ∃ y ∈ landmarks, Rips.θ x (equator y) ≤ π/2

end GHSpheres
