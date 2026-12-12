module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# The Gromov–Hausdorff distance through distortion and codistortion

For functions `g : X → Y` and `h : Y → X` between metric spaces, the codistortion
`codis(g, h) = sup_{x, y} |d(x, h y) − d(g x, y)|` is PaperLib's `Metric.pairECodistortion g h`.
Kalton and Ostrovskii observed that
`2 d_GH(X, Y) = inf_{g, h} max {dis g, dis h, codis(g, h)}`.
PaperLib proves this for its correspondence distance on all pseudometric spaces
(`Metric.kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist`); this file states it for Mathlib's
`GromovHausdorff.ghDist` on nonempty compact metric spaces, and records the consequence that
`g` and `h` are inverse to each other up to the codistortion. Both appear in §3 of
arXiv:2301.00246 (H. Adams et al., *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and
Vietoris–Rips complexes*) and in arXiv:2309.16648.

## Main results

* `TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion`: the Kalton–Ostrovskii formula.
* `TopComb.edist_comp_le_pairECodistortion`, `TopComb.edist_comp_le_pairECodistortion'`:
  `d(x, h (g x)) ≤ codis(g, h)` and `d(g (h y), y) ≤ codis(g, h)`.
* `TopComb.dist_comp_lt_of_pairECodistortion_lt`: if `codis(g, h) < ε`, then
  `d(x, h (g x)) < ε` and `d(g (h y), y) < ε` for all `x`, `y`.
-/

@[expose] public section

open Metric GromovHausdorff
open scoped ENNReal

namespace TopComb

section Pseudo

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `d(x, h (g x))` is at most the codistortion of `g` and `h`. -/
theorem edist_comp_le_pairECodistortion (g : X → Y) (h : Y → X) (x : X) :
    ENNReal.ofReal (dist x (h (g x))) ≤ pairECodistortion g h := by
  have e := edist_dist_le_pairECodistortion g h x (g x)
  rwa [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at e

/-- `d(g (h y), y)` is at most the codistortion of `g` and `h`. -/
theorem edist_comp_le_pairECodistortion' (g : X → Y) (h : Y → X) (y : Y) :
    ENNReal.ofReal (dist (g (h y)) y) ≤ pairECodistortion g h := by
  have e := edist_dist_le_pairECodistortion g h (h y) y
  rwa [dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at e

/-- If the codistortion of `g` and `h` is less than `ε`, then `g` and `h` are inverse to each
other up to `ε` (§3 of arXiv:2301.00246). -/
theorem dist_comp_lt_of_pairECodistortion_lt {g : X → Y} {h : Y → X} {ε : ℝ}
    (hε : pairECodistortion g h < ENNReal.ofReal ε) :
    (∀ x, dist x (h (g x)) < ε) ∧ ∀ y, dist (g (h y)) y < ε := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp
      ((edist_comp_le_pairECodistortion g h x).trans_lt hε)).1
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp
      ((edist_comp_le_pairECodistortion' g h y).trans_lt hε)).1

end Pseudo

variable (X Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- The Kalton–Ostrovskii formula `2 d_GH(X, Y) = inf_{g, h} max {dis g, dis h, codis(g, h)}`
for Mathlib's Gromov–Hausdorff distance between nonempty compact metric spaces, the infimum
running over all (not necessarily continuous) functions `g : X → Y` and `h : Y → X`
(§3 of arXiv:2301.00246). -/
theorem ofReal_two_mul_ghDist_eq_iInf_codistortion :
    ENNReal.ofReal (2 * ghDist X Y) =
      ⨅ (g : X → Y) (h : Y → X),
        max (max (mapEDistortion g) (mapEDistortion h)) (pairECodistortion g h) := by
  have h2 := kaltonOstrovskiiEGHDist_eq_correspondenceEGHDist (X := X) (Y := Y)
  rw [kaltonOstrovskiiEGHDist_def, correspondenceEGHDist_eq_ofReal_ghDist] at h2
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← h2,
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The real form of the Kalton–Ostrovskii formula. -/
theorem two_mul_ghDist_eq_toReal_iInf_codistortion :
    2 * ghDist X Y =
      (⨅ (g : X → Y) (h : Y → X),
        max (max (mapEDistortion g) (mapEDistortion h)) (pairECodistortion g h)).toReal := by
  have hgh : 0 ≤ ghDist X Y := dist_nonneg
  rw [← ofReal_two_mul_ghDist_eq_iInf_codistortion, ENNReal.toReal_ofReal (by positivity)]

end TopComb
