module

public import TopComb.SystolicGeometry.Overview

/-!
# Chapter 5, Section 6: areas of spheres, projective planes and tori

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.6.2, p. 206:
Exercises 5.6.11, 5.6.12 and 5.6.14.

A Riemannian manifold `M` of dimension two is a manifold with a continuous Riemannian metric whose
extended distance is the Riemannian one, `IsRiemannianManifold I M`, and with a model space `E` of
dimension two. Its area is `TauCeti.riemannianVolume`. The assumption `CompactSpace M` follows from
the homeomorphism.

A loop is a continuous path `γ : Path x x`. It is noncontractible if it is not homotopic to the
constant loop, and its length is the variation `eVariationOn γ univ`, which can be infinite. The
sphere is the unit sphere in `EuclideanSpace ℝ (Fin 3)`, the projective plane is its quotient by the
antipodal map, and the torus is `Circle × Circle`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module Metric TauCeti TopComb.SystolicGeometry
open scoped ENNReal Manifold

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Exercise 5.6.11** (p. 206): if a Riemannian manifold homeomorphic to the sphere `S²` contains
four points `a, b, c, d` with `|ab| = |bc| = |cd| = |da| = 1` and `|ac| = |bd| = 3/2`, then its area
is at least `1/2`. -/
theorem exercise_5_6_11 (hE : finrank ℝ E = 2)
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {a b c d : M} (hab : edist a b = 1)
    (hbc : edist b c = 1) (hcd : edist c d = 1) (hda : edist d a = 1) (hac : edist a c = 3 / 2)
    (hbd : edist b d = 3 / 2) : 1 / 2 ≤ riemannianVolume I M univ := by
  have h32 : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by simp
  have h := ofReal_mul_le_riemannianVolume_of_homeomorph_sphere I hE e a b c d (by
    rw [hab, hcd, hac, hbd, h32, ENNReal.toReal_one]
    norm_num)
  rw [hab, hbc, hcd, hda, hac, hbd, h32, ENNReal.toReal_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [show ((3 / 2 + 3 / 2 - 1 - 1) * (3 / 2 + 3 / 2 - 1 - 1) / 2 : ℝ) = 1 / 2 by norm_num,
    ENNReal.ofReal_div_of_pos two_pos]
  simp

private theorem quarter_le {A s : ℝ≥0∞} (hs : 1 ≤ s) (h : s ^ 2 ≤ 4 * A) : 1 / 4 ≤ A := by
  rw [ENNReal.div_le_iff_le_mul (by simp) (by simp), mul_comm]
  exact (one_le_pow₀ hs).trans h

/-- **Exercise 5.6.12** (p. 206) with a better constant: if every noncontractible loop in a
Riemannian manifold homeomorphic to the projective plane has length at least `1`, then the area of
the manifold is at least `1/4`. -/
theorem exercise_5_6_12_quarter (hE : finrank ℝ E = 2) (e : M ≃ₜ RealProjectiveSpace 2)
    (h : ∀ (x : M) (γ : Path x x), ¬ γ.Homotopic (Path.refl x) → 1 ≤ eVariationOn γ univ) :
    1 / 4 ≤ riemannianVolume I M univ :=
  quarter_le (le_systole_iff.2 h)
    (systole_sq_le_riemannianVolume_of_homeomorph_realProjectivePlane I hE e)

/-- **Exercise 5.6.12** (p. 206): if every noncontractible loop in a Riemannian manifold
homeomorphic to the projective plane has length at least `1`, then the area of the manifold is at
least `1/16`. -/
theorem exercise_5_6_12 (hE : finrank ℝ E = 2) (e : M ≃ₜ RealProjectiveSpace 2)
    (h : ∀ (x : M) (γ : Path x x), ¬ γ.Homotopic (Path.refl x) → 1 ≤ eVariationOn γ univ) :
    1 / 16 ≤ riemannianVolume I M univ :=
  (ENNReal.div_le_div_left (by norm_num) 1).trans (exercise_5_6_12_quarter I hE e h)

/-- **Exercise 5.6.14** (p. 206): if every noncontractible loop in a Riemannian manifold
homeomorphic to the torus `S¹ × S¹` has length at least `1`, then the area of the manifold is at
least `1/4`. -/
theorem exercise_5_6_14 (hE : finrank ℝ E = 2) (e : M ≃ₜ Circle × Circle)
    (h : ∀ (x : M) (γ : Path x x), ¬ γ.Homotopic (Path.refl x) → 1 ≤ eVariationOn γ univ) :
    1 / 4 ≤ riemannianVolume I M univ :=
  quarter_le (le_systole_iff.2 h) (systole_sq_le_riemannianVolume_of_homeomorph_torus I hE e)

end MetricGeometry
