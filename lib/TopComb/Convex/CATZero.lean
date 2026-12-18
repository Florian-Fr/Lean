module

public import TauCeti.Topology.MetricSpace.CATZero
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

/-!
# Quadrilateral comparison and contraction in CAT(0) spaces

Squared-distance convexity along a diagonal gives the four-point comparison.
It also gives a uniform distance bound between geodesics from a common
point, which makes the geodesic contraction continuous.
-/

noncomputable section

open Metric Real Set TauCeti
open scoped ContinuousMap NNReal

namespace TopComb

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X]

/-- The Reshetnyak quadrilateral inequality in a CAT(0) space. -/
theorem catZero_quadrilateral_inequality (x y u v : X) :
    dist x v ^ 2 + dist y u ^ 2 ≤
      dist x u ^ 2 + dist y v ^ 2 + 2 * dist x y * dist u v := by
  by_cases hxy : x = y
  · subst y
    simp [add_comm]
  by_cases huv : u = v
  · subst v
    simp
  let a := dist x y
  let b := dist u v
  have ha : 0 < a := dist_pos.mpr hxy
  have hb : 0 < b := dist_pos.mpr huv
  have hab : 0 < a + b := add_pos ha hb
  let t := a / (a + b)
  have htm : t * (a + b) = a := div_mul_cancel₀ _ hab.ne'
  have htc : (1 - t) * (a + b) = b := by linarith only [htm]
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.le hab.le, (div_le_one hab).mpr (le_add_of_nonneg_right hb.le)⟩
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x v
  let m := γ t
  have h₁ := hγ.dist_sq_le y ht
  have h₂ := hγ.dist_sq_le u ht
  change dist y m ^ 2 ≤ (1 - t) * dist y x ^ 2 + t * dist y v ^ 2 -
      t * (1 - t) * dist x v ^ 2 at h₁
  change dist u m ^ 2 ≤ (1 - t) * dist u x ^ 2 + t * dist u v ^ 2 -
      t * (1 - t) * dist x v ^ 2 at h₂
  rw [dist_comm y x] at h₁
  rw [dist_comm u x] at h₂
  change dist y m ^ 2 ≤ (1 - t) * a ^ 2 + t * dist y v ^ 2 -
      t * (1 - t) * dist x v ^ 2 at h₁
  change dist u m ^ 2 ≤ (1 - t) * dist x u ^ 2 + t * b ^ 2 -
      t * (1 - t) * dist x v ^ 2 at h₂
  have htri : dist y u ≤ dist y m + dist u m := by
    rw [dist_comm u m]
    exact dist_triangle _ _ _
  have hquad : a * b * dist y u ^ 2 ≤
      b * (a + b) * dist y m ^ 2 + a * (a + b) * dist u m ^ 2 := by
    calc
      _ ≤ a * b * (dist y m + dist u m) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg htri _) (mul_nonneg ha.le hb.le)
      _ ≤ _ := by nlinarith only [sq_nonneg (b * dist y m - a * dist u m)]
  have hf : a * b * dist y u ^ 2 ≤
      a * b * (dist x u ^ 2 + dist y v ^ 2 + 2 * a * b - dist x v ^ 2) := by
    calc
      _ ≤ b * (a + b) * dist y m ^ 2 + a * (a + b) * dist u m ^ 2 := hquad
      _ ≤ b * (a + b) * ((1 - t) * a ^ 2 + t * dist y v ^ 2 - t * (1 - t) * dist x v ^ 2) +
          a * (a + b) * ((1 - t) * dist x u ^ 2 + t * b ^ 2 - t * (1 - t) * dist x v ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hb.le hab.le))
          (mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha.le hab.le))
      _ = b * (((1 - t) * (a + b)) * a ^ 2 + (t * (a + b)) * dist y v ^ 2 -
            t * ((1 - t) * (a + b)) * dist x v ^ 2) +
          a * (((1 - t) * (a + b)) * dist x u ^ 2 + (t * (a + b)) * b ^ 2 -
            t * ((1 - t) * (a + b)) * dist x v ^ 2) := by ring
      _ = b ^ 2 * a ^ 2 + a * b * dist y v ^ 2 + a * b * dist x u ^ 2 +
          a ^ 2 * b ^ 2 - (t * (a + b)) * b * dist x v ^ 2 := by
        conv_lhs => rw [htm, htc]
        ring
      _ = _ := by rw [htm]; ring
  have hh := le_of_mul_le_mul_left hf (mul_pos ha hb)
  change _ ≤ dist x u ^ 2 + dist y v ^ 2 + 2 * a * b
  linarith only [hh]

/-- Geodesic segments in a CAT(0) space starting at the same point contract
distances between their endpoints by the segment parameter. -/
theorem catZero_dist_geodesicSegments_le {p x y : X} {γ η : ℝ → X}
    (hγ : IsGeodesicSegment γ p x) (hη : IsGeodesicSegment η p y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) (η t) ≤ t * dist x y := by
  have ha := hγ.dist_sq_le (η t) ht
  have hb := hη.dist_sq_le x ht
  rw [dist_comm (η t) (γ t), dist_comm (η t) p, hη.dist_source_apply ht,
    dist_comm (η t) x] at ha
  rw [dist_comm x p] at hb
  apply le_of_sq_le_sq _ (mul_nonneg ht.1 dist_nonneg)
  have hc := mul_le_mul_of_nonneg_left hb ht.1
  nlinarith only [ha, hc]

/-- A nonempty CAT(0) metric space contracts to any chosen point along its
geodesic segments. Completeness is unnecessary for this contraction. -/
theorem contractibleSpace_of_catZero (p : X) : ContractibleSpace X := by
  choose γ hγ using fun x : X => IsGeodesicSpace.exists_isGeodesicSegment p x
  let F (q : unitInterval × X) := γ q.2 q.1
  have hF : Continuous F := by
    apply continuous_prod_of_continuous_lipschitzWith' _ 1
    · intro t
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [NNReal.coe_one, one_mul] using
        (catZero_dist_geodesicSegments_le (hγ x) (hγ y) t.2).trans
          (mul_le_of_le_one_left dist_nonneg t.2.2)
    · exact fun x => (hγ x).continuousOn.domRestrict
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨p, ⟨({
    toFun := F
    continuous_toFun := hF
    map_zero_left := fun x => (hγ x).source
    map_one_left := fun x => (hγ x).target } :
      (ContinuousMap.const X p).Homotopy (ContinuousMap.id X)).symm⟩⟩

end TopComb
