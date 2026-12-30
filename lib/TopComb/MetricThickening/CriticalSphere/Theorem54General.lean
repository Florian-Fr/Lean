module

public import TopComb.MetricThickening.CriticalSphere.SimplexModuli

@[expose] public section

/-!
# Theorem 5.4 of arXiv:1706.04876

The critical thickening is the join of the sphere with the space of regular
simplices. The latter is the homogeneous space of rotations modulo the
alternating group on the vertices of the reference simplex.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real
open scoped ContinuousMap

namespace TopComb.CriticalSphere

open RegularFrame

/-- Theorem 5.4 for the geodesic metric. The join with `Sⁿ` represents the
`(n + 1)`-fold suspension. -/
def theorem_5_4_geodesic (n : ℕ) :
    ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (arccos (-1 / ((n : ℝ) + 1)))) ≃ₕ
      QuotientJoin (Examples.Sphere n) (SimplexRotationQuotient n) := by
  have h := (theorem_5_4_geodesic_moduli n).trans
    (QuotientJoin.congr AngSphere.homeomorph (simplexModuliHomeomorph n).symm).toHomotopyEquiv
  have hr : regularSimplexAngle (SphereAmbient n) = arccos (-1 / ((n : ℝ) + 1)) := by
    simp [regularSimplexAngle, SphereAmbient]
  rw [← hr]
  exact h

/-- Theorem 5.4 for the chordal metric, with critical diameter
`sqrt (2 + 2 / (n + 1))`. -/
def theorem_5_4_chordal (n : ℕ) :
    ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (√(2 + 2 / ((n : ℝ) + 1)))) ≃ₕ
      QuotientJoin (Examples.Sphere n) (SimplexRotationQuotient n) := by
  have h := (theorem_5_4_chordal_moduli n).trans
    (QuotientJoin.congr AngSphere.homeomorph (simplexModuliHomeomorph n).symm).toHomotopyEquiv
  have hr : regularSimplexChord (SphereAmbient n) = √(2 + 2 / ((n : ℝ) + 1)) := by
    simp [regularSimplexChord, SphereAmbient]
  rw [← hr]
  exact h

end TopComb.CriticalSphere
