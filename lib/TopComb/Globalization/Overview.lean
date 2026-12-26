module

public import TopComb.Globalization.Diameter
import TopComb.Circle.Arcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Toponogov's globalization theorem

Curvature at least `κ` in the sense of A. D. Alexandrov is a local condition: every point has a
neighbourhood in which triangles are compared with triangles in the plane of curvature `κ`. In
complete length spaces the comparison then holds for all triangles. This is Theorem 10.3.1 of D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001); the consequences for `κ > 0` are
their Theorem 10.4.1 and Corollary 10.4.2.

## Definitions

* `HingeAt κ ℓ x`, `AdjacentAt x`: the comparison for hinges at a point `x` with sides of total
  length less than `ℓ`, and the inequality for adjacent angles.
* `Ultrapower X`: the bounded sequences of points of `X` with the limit of the distances along an
  ultrafilter. It is complete, contains `X`, and is geodesic if `X` is a length space.
* `IsExceptional κ X`: the line, the half-line, the segments longer than `π / √κ` and the circles
  longer than `2π / √κ`.

## Main results

* `quadrupleOn_univ_of_forall_nhds`: **the globalization theorem** for all complete length spaces.
  Neither local compactness nor the existence of shortest paths is needed.
* `cevianDist_le_dist_of_curvatureGE`: the theorem for triangles in complete length spaces.
* `isCBBSpace_of_curvatureGE`, `isCBBSpace_of_curvatureGE_of_locallyCompact`: complete geodesic
  spaces and complete locally compact length spaces of curvature at least `κ` are CBB(κ) spaces.
* `isAlexandrov_iff_curvatureGE`: the local and the global definition of Alexandrov spaces agree;
  only the exceptional spaces are to be excluded.
* `isExceptional_of_lt_dist`, `perimeter_le_of_forall_nhds`: for `κ > 0`, distances are at most
  `π / √κ` and perimeters are at most `2π / √κ`, apart from the exceptional spaces.
* `quadrupleOn_univ_anti_curvature`, `isCBBSpace_anti_curvature`: a lower curvature bound in the
  large implies the smaller ones.
* `isGeodesicSpace_of_isCBBSpace`: shortest paths exist in complete length spaces that satisfy the
  comparison in the large.
* `hingeAt_of_forall_two_thirds`: the comparison for hinges with sides of total length less than
  `2ℓ / 3` implies the comparison for hinges with sides of total length less than `ℓ`. This is the
  main step of the proof.

The example is the circle. It is locally isometric to the line, so it has curvature at least `κ` for
every `κ` in the local sense; it is an Alexandrov space of curvature at least `κ > 0` if and only if
its length is at most `2π / √κ` (`isAlexandrov_addCircle_iff`).
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces

namespace TopComb.Globalization

/-- Any two points of a circle are joined by a shortest path. -/
theorem isGeodesicSpace_addCircle {ℓ : ℝ} (hℓ : 0 < ℓ) : IsGeodesicSpace (AddCircle ℓ) := by
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  refine isGeodesicSpace_of_exists_midpoint fun w z => ?_
  obtain ⟨a, ha, haw⟩ := AddCircle.exists_coe_eq_sub w z
  have h1 : ‖((a / 2 : ℝ) : _root_.AddCircle ℓ)‖ ≤ dist w z / 2 := by
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, abs_div, haw, abs_two]
  have h2 : ((a / 2 : ℝ) : _root_.AddCircle ℓ) + ((a / 2 : ℝ) : _root_.AddCircle ℓ) = w - z := by
    rw [← ha, ← _root_.AddCircle.coe_add, add_halves]
  refine ⟨z + ((a / 2 : ℝ) : _root_.AddCircle ℓ), ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_sub, ← h2, add_sub_cancel_right]
    exact h1
  · rw [dist_eq_norm, add_sub_cancel_left]
    exact h1

/-- **Circles as Alexandrov spaces of positive curvature**: a circle of length `ℓ` is an Alexandrov
space of curvature at least `κ > 0` if and only if `ℓ ≤ 2π / √κ`. -/
theorem isAlexandrov_addCircle_iff {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) :
    IsAlexandrov κ (AddCircle ℓ) ↔ ℓ ≤ 2 * (π / √κ) := by
  have : Fact (0 < ℓ) := ⟨hℓ⟩
  have := isGeodesicSpace_addCircle hℓ
  have := curvatureGE_addCircle hℓ κ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    exact IsExceptional.not_isAlexandrov
      ⟨hκ, Or.inr (Or.inr (Or.inr ⟨ℓ, hlt, ⟨IsometryEquiv.refl _⟩⟩))⟩ h
  · refine isAlexandrov_of_curvatureGE fun hE => ?_
    obtain ⟨x, y, hxy⟩ := hE.exists_lt_dist
    have h1 : dist x y ≤ |ℓ| / 2 := by
      rw [dist_eq_norm]
      exact AddCircle.norm_le_half_period ℓ hℓ.ne'
    rw [abs_of_pos hℓ] at h1
    linarith

/-- The circle of length `2π` is an Alexandrov space of curvature at least `1`. -/
example : IsAlexandrov 1 (AddCircle (2 * π)) :=
  (isAlexandrov_addCircle_iff one_pos (by positivity)).2 (by simp)

/-- The circle of length `7` is not, although it has curvature at least `1` in the local sense. -/
example : CurvatureGE 1 (AddCircle (7 : ℝ)) ∧ ¬ IsAlexandrov 1 (AddCircle (7 : ℝ)) := by
  refine ⟨curvatureGE_addCircle (by norm_num) 1, fun h => ?_⟩
  have := (isAlexandrov_addCircle_iff one_pos (by norm_num)).1 h
  rw [sqrt_one, div_one] at this
  linarith [pi_lt_d2]

end TopComb.Globalization
