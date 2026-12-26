module

public import TopComb.ConeCurvature.ConesOverMaps
public import TopComb.ConeCurvature.LengthSpaceBase
public import Mathlib.Analysis.Normed.Group.AddCircle
import TopComb.Globalization.Overview
import TopComb.LengthSpaces.UpperBounds

/-!
# Cones over circles and segments

The circle of length `ℓ > 0` is `AddCircle ℓ`, the segment of length `L ≥ 0` is `Set.Icc 0 L`.

* `isCATSpace_one_addCircle_iff`: a circle has curvature at most `1` in the large if and only if its
  length is at least `2π`.
* `isCATSpace_kCone_addCircle_iff`, `isCBBSpace_kCone_addCircle_iff`: **the cone over a circle of
  length `ℓ` has curvature at most `κ` if and only if `ℓ ≥ 2π`, and curvature at least `κ` if and
  only if `ℓ ≤ 2π`**; the same for the local bounds.
* `isCATSpace_kCone_Icc`, `isCBBSpace_kCone_Icc_iff`: the cone over a segment of length `L` has
  curvature at most `κ`, and curvature at least `κ` if and only if `L ≤ π`.

For `κ = 0` these are the examples of cones in Section 4.1 of D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001).
-/

public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone

namespace TopComb.ConeCurvature

variable {κ ℓ L : ℝ}

/-! ### Circles -/

theorem dist_addCircle_of_le (hℓ : 0 < ℓ) {s t : ℝ} (h : |s - t| ≤ ℓ / 2) :
    dist (s : AddCircle ℓ) t = |s - t| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2 (by rwa [abs_of_pos hℓ])

/-- Every circle is a scaled unit circle. -/
theorem dist_addCircle_eq_mul_dist_circlePoint (hℓ : 0 < ℓ) (s t : ℝ) :
    dist ((ℓ / (2 * π) * s : ℝ) : AddCircle ℓ) ((ℓ / (2 * π) * t : ℝ) : AddCircle ℓ) =
      ℓ / (2 * π) * dist (circlePoint s) (circlePoint t) := by
  have h2 : 0 < 2 * π := by positivity
  -- move `s` by a multiple of `2π` to a parameter near `t`
  set k : ℤ := round ((s - t) / (2 * π))
  have h1 : |s - k * (2 * π) - t| ≤ π := by
    have h3 : s - k * (2 * π) - t = ((s - t) / (2 * π) - k) * (2 * π) := by
      field_simp
      ring
    have h4 := abs_sub_round ((s - t) / (2 * π))
    rw [h3, abs_mul, abs_of_pos h2]
    nlinarith [pi_pos]
  have h3 : circlePoint (s - k * (2 * π)) = circlePoint s := by
    refine TopComb.Discontinuity.AngSphere.ext ?_
    rw [coe_circlePoint, coe_circlePoint, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  have h4 : ((ℓ / (2 * π) * s : ℝ) : AddCircle ℓ) =
      ((ℓ / (2 * π) * (s - k * (2 * π)) : ℝ) : AddCircle ℓ) := by
    refine sub_eq_zero.1 ?_
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    field_simp
    ring
  have h5 : ℓ / (2 * π) * (s - k * (2 * π)) - ℓ / (2 * π) * t =
      ℓ / (2 * π) * (s - k * (2 * π) - t) := by ring
  have h6 : 0 < ℓ / (2 * π) := by positivity
  rw [h4, dist_addCircle_of_le hℓ, h5, abs_mul, abs_of_pos h6, ← h3, dist_circlePoint h1]
  rw [h5, abs_mul, abs_of_pos h6]
  calc ℓ / (2 * π) * |s - k * (2 * π) - t| ≤ ℓ / (2 * π) * π := by gcongr
    _ = ℓ / 2 := by field_simp

/-- **A circle has curvature at most `1` in the large if and only if its length is at least
`2π`.** -/
theorem isCATSpace_one_addCircle_iff (hℓ : 0 < ℓ) :
    IsCATSpace 1 (AddCircle ℓ) ↔ 2 * π ≤ ℓ := by
  have h2 : 0 < 2 * π := by positivity
  constructor
  · intro h
    by_contra! hlt
    -- opposite points are joined by two shortest paths
    have h1 : dist ((0 : ℝ) : AddCircle ℓ) ((ℓ / 2 : ℝ) : AddCircle ℓ) = ℓ / 2 := by
      rw [dist_addCircle_of_le hℓ] <;> rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    have h3 : dist ((0 : ℝ) : AddCircle ℓ) ((ℓ / 4 : ℝ) : AddCircle ℓ) = ℓ / 4 := by
      rw [dist_addCircle_of_le hℓ] <;> rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h4 : dist ((ℓ / 4 : ℝ) : AddCircle ℓ) ((ℓ / 2 : ℝ) : AddCircle ℓ) = ℓ / 4 := by
      have : ℓ / 4 - ℓ / 2 = -(ℓ / 4) := by ring
      rw [dist_addCircle_of_le hℓ] <;> rw [this, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h5 : dist ((0 : ℝ) : AddCircle ℓ) ((-(ℓ / 4) : ℝ) : AddCircle ℓ) = ℓ / 4 := by
      rw [dist_addCircle_of_le hℓ] <;> rw [zero_sub, neg_neg, abs_of_pos (by positivity)]
      linarith
    have h6 : dist ((-(ℓ / 4) : ℝ) : AddCircle ℓ) ((ℓ / 2 : ℝ) : AddCircle ℓ) = ℓ / 4 := by
      have h7 : ((ℓ / 2 : ℝ) : AddCircle ℓ) = ((ℓ / 2 - ℓ : ℝ) : AddCircle ℓ) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have h8 : -(ℓ / 4) - (ℓ / 2 - ℓ) = ℓ / 4 := by ring
      rw [h7, dist_addCircle_of_le hℓ] <;> rw [h8, abs_of_pos (by positivity)]
      linarith
    have h7 := (IsCATSpace.isCATOn (κ := 1) univ).dist_eq_zero_of_between
      (mem_univ ((0 : ℝ) : AddCircle ℓ)) (mem_univ ((ℓ / 2 : ℝ) : AddCircle ℓ))
      (mem_univ ((-(ℓ / 4) : ℝ) : AddCircle ℓ)) (m := ((ℓ / 4 : ℝ) : AddCircle ℓ))
      (by rw [h1, sqrt_one]; linarith) (by rw [h1, h3, h4]; ring) (by rw [h1, h5, h6]; ring)
      (by rw [h3, h5])
    have h8 : -(ℓ / 4) - ℓ / 4 = -(ℓ / 2) := by ring
    rw [dist_addCircle_of_le hℓ, h8, abs_neg, abs_of_pos (by positivity)] at h7
    · linarith
    · rw [h8, abs_neg, abs_of_pos (by positivity)]
  · intro h
    have h6 : 0 < ℓ / (2 * π) := by positivity
    have hs := surjective_circlePoint
    have := IsCATSpace.of_dilation (κ := 1) (X := TopComb.Discontinuity.AngSphere ℂ) h6
      (f := fun x => ((ℓ / (2 * π) * Function.surjInv hs x : ℝ) : AddCircle ℓ))
      (fun x y => by
        rw [dist_addCircle_eq_mul_dist_circlePoint hℓ, Function.surjInv_eq hs,
          Function.surjInv_eq hs])
      (fun u => by
        induction u using QuotientAddGroup.induction_on with | H u => ?_
        refine ⟨circlePoint (u / (ℓ / (2 * π))), dist_eq_zero.1 ?_⟩
        have h7 : u = ℓ / (2 * π) * (u / (ℓ / (2 * π))) := by field_simp
        conv_lhs => rw [h7]
        rw [dist_addCircle_eq_mul_dist_circlePoint hℓ, Function.surjInv_eq hs, ← h7, dist_self,
          mul_zero])
    refine this.mono_curvature ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ ((one_le_div h2).2 h)

theorem isCBBSpace_one_addCircle (hℓ : 0 < ℓ) (h : ℓ ≤ 2 * π) :
    IsCBBSpace 1 (AddCircle ℓ) ∧
      ∀ x y z : AddCircle ℓ, dist x y + dist y z + dist z x ≤ 2 * π := by
  have := (Globalization.isAlexandrov_addCircle_iff one_pos hℓ).2 (by simpa using h)
  refine ⟨this.toIsCBBSpace, fun x y z => ?_⟩
  have := AlexandrovSpaces.IsAlexandrov.perimeter_le 1 x y z
  rwa [sqrt_one, one_mul] at this

/-- **The cone over a circle of length `ℓ` has curvature at most `κ` in the large if and only if
`ℓ ≥ 2π`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.1.4 and
Exercise 4.1.6 for `κ = 0`). -/
theorem isCATSpace_kCone_addCircle_iff (κ : ℝ) (hℓ : 0 < ℓ) :
    IsCATSpace κ (KCone κ (AddCircle ℓ)) ↔ 2 * π ≤ ℓ :=
  isCATSpace_kCone_iff_metricSpace.trans (isCATSpace_one_addCircle_iff hℓ)

/-- The cone over a circle of length `ℓ` has curvature at most `κ` in the local sense if and only if
`ℓ ≥ 2π`. -/
theorem curvatureLE_kCone_addCircle_iff (κ : ℝ) (hℓ : 0 < ℓ) :
    CurvatureLE κ (KCone κ (AddCircle ℓ)) ↔ 2 * π ≤ ℓ :=
  curvatureLE_kCone_iff.trans
    (isCATSpace_kCone_iff.symm.trans (isCATSpace_kCone_addCircle_iff κ hℓ))

/-- **The cone over a circle of length `ℓ` has curvature at least `κ` in the large if and only if
`ℓ ≤ 2π`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.1.4 and
Exercise 4.1.6 for `κ = 0`). -/
theorem isCBBSpace_kCone_addCircle_iff (κ : ℝ) (hℓ : 0 < ℓ) :
    IsCBBSpace κ (KCone κ (AddCircle ℓ)) ↔ ℓ ≤ 2 * π := by
  refine ⟨fun h => ?_, fun h => isCBBSpace_kCone_iff_metricSpace.2
    (.inr (isCBBSpace_one_addCircle hℓ h))⟩
  by_contra! hlt
  -- the points `0`, `a`, `b` divide the circle into parts of length less than `π` or have a
  -- large distance
  have h1 (s t : ℝ) (hs : |s - t| = ℓ / 3) :
      min (ℓ / 3) π = angDist (s : AddCircle ℓ) (t : AddCircle ℓ) := by
    have : dist (s : AddCircle ℓ) (t : AddCircle ℓ) = ℓ / 3 := by
      rw [dist_addCircle_of_le hℓ, hs]
      rw [hs]; linarith
    rw [← this]
    refine (ENNReal.ofReal_eq_ofReal_iff (le_min dist_nonneg pi_pos.le) (angDist_nonneg _ _)).1 ?_
    rw [ofReal_angDist, edist_dist, ENNReal.ofReal_min]
  have h2 := (isCBBSpace_kCone_iff.1 h).2 ((0 : ℝ) : AddCircle ℓ) ((ℓ / 3 : ℝ) : AddCircle ℓ)
    ((2 * ℓ / 3 : ℝ) : AddCircle ℓ)
  have h3 : ((0 : ℝ) : AddCircle ℓ) = (ℓ : ℝ) := by
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  rw [← h1 0 (ℓ / 3), ← h1 (ℓ / 3) (2 * ℓ / 3), h3, ← h1 (2 * ℓ / 3) ℓ] at h2
  · rcases min_choice (ℓ / 3) π with h4 | h4 <;> rw [h4] at h2 <;> linarith [pi_pos]
  · rw [show 2 * ℓ / 3 - ℓ = -(ℓ / 3) by ring, abs_neg, abs_of_pos (by positivity)]
  · rw [show ℓ / 3 - 2 * ℓ / 3 = -(ℓ / 3) by ring, abs_neg, abs_of_pos (by positivity)]
  · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]

/-- The cone over a circle of length `ℓ` has curvature at least `κ` in the local sense if and only
if `ℓ ≤ 2π`. -/
theorem curvatureGE_kCone_addCircle_iff (κ : ℝ) (hℓ : 0 < ℓ) :
    CurvatureGE κ (KCone κ (AddCircle ℓ)) ↔ ℓ ≤ 2 * π :=
  curvatureGE_kCone_iff.trans
    (isCBBSpace_kCone_iff.symm.trans (isCBBSpace_kCone_addCircle_iff κ hℓ))

/-! ### Segments -/

/-- **The cone over an interval has curvature at most `κ` in the large** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.1.7 (1) for `κ = 0` and segments). -/
theorem isCATSpace_kCone_of_ordConnected (κ : ℝ) {s : Set ℝ} (hs : s.OrdConnected) :
    IsCATSpace κ (KCone κ s) := by
  have : IsCATSpace 1 ℝ := IsCATSpace.mono_curvature zero_le_one
  refine isCATSpace_kCone_iff_metricSpace.2 (.of_isometry (Y := ℝ) isometry_subtype_coe
    fun x y _ => ?_)
  exact (Globalization.isCBBSpace_of_ordConnected hs 0).isGeodesicSpace le_rfl
    |>.exists_isGeodesicSegment x y

/-- **The cone over a segment of length `L` has curvature at least `κ` in the large if and only if
`L ≤ π`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.1.7 (2)
for `κ = 0`). -/
theorem isCBBSpace_kCone_Icc_iff (κ : ℝ) (hL : 0 ≤ L) :
    IsCBBSpace κ (KCone κ (Icc 0 L)) ↔ L ≤ π := by
  refine ⟨fun h => ?_, fun h => (isCATSpace_and_isCBBSpace_interval κ hL (by simpa using h)).2⟩
  by_contra! hlt
  have h0 := pi_pos
  rcases isCBBSpace_kCone_iff_metricSpace.1 h with ⟨x, y, -, h1⟩ | ⟨-, h1⟩
  · have h2 := h1 ⟨0, le_rfl, hL⟩
    have h3 := h1 ⟨L / 2, by constructor <;> linarith⟩
    have h4 := h1 ⟨L, hL, le_rfl⟩
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      rw [Subtype.ext_iff] at h2 h3 h4 <;> simp only at h2 h3 h4 <;> linarith
  · have h2 := h1 ⟨0, le_rfl, hL⟩ ⟨L / 2, by constructor <;> linarith⟩ ⟨L, hL, le_rfl⟩
    simp only [Subtype.dist_eq, Real.dist_eq] at h2
    linarith [neg_le_abs (0 - L / 2), neg_le_abs (L / 2 - L), le_abs_self (L - 0)]

/-- The local form of `isCBBSpace_kCone_Icc_iff`. -/
theorem curvatureGE_kCone_Icc_iff (κ : ℝ) (hL : 0 ≤ L) :
    CurvatureGE κ (KCone κ (Icc 0 L)) ↔ L ≤ π :=
  curvatureGE_kCone_iff.trans (isCBBSpace_kCone_iff.symm.trans (isCBBSpace_kCone_Icc_iff κ hL))

end TopComb.ConeCurvature
