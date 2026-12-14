module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.MetricSpace.Gluing

@[expose] public section

/-!
# Gluing two metric spaces along a correspondence

Let `R` be a nonempty relation between metric spaces `X` and `Y` (typically a correspondence)
whose distortion is at most `2ε`, with `ε > 0`. Gluing `X` and `Y` along `R` (Mathlib's
`Metric.glueMetricApprox`) gives the metric on `X ⊕ Y` with
`d(x, y) = inf_{(x', y') ∈ R} (d(x, x') + d(y', y)) + ε` (`TopComb.correspondenceGlueMetric`;
Burago–Burago–Ivanov, Theorem 7.3.25). Both inclusions are isometric and every pair of `R` is at
distance `ε`, so the ranges of the two inclusions are within Hausdorff distance `ε`.

Consequently, if `d_GH(X, Y) < ε`, then `X` and `Y` embed isometrically into a common metric space
in which every point of each image lies within `ε` of the other image, through a pairing that is
a correspondence of `X` and `Y` (`TopComb.exists_isometry_of_correspondenceEGHDist_lt`). This is the
ambient space in the proofs of Lemmas A.1 and A.3 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open Metric
open scoped ENNReal

namespace TopComb

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- The metric on `X ⊕ Y` glued along a nonempty relation `R` of distortion at most `2ε`, `ε > 0`:
`d(x, y) = inf_{(x', y') ∈ R} (d(x, x') + d(y', y)) + ε` for `x ∈ X`, `y ∈ Y`. -/
@[instance_reducible]
def correspondenceGlueMetric (R : Set (X × Y)) [Nonempty R] {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * ε) : MetricSpace (X ⊕ Y) :=
  glueMetricApprox (fun p : R => p.1.1) (fun p : R => p.1.2) ε hε fun p q => hR p.1 p.2 q.1 q.2

section Glue

variable (R : Set (X × Y)) [Nonempty R] {ε : ℝ} (hε : 0 < ε)
  (hR : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * ε)

theorem isometry_inl_correspondenceGlue :
    letI := correspondenceGlueMetric R hε hR
    Isometry (Sum.inl : X → X ⊕ Y) :=
  letI := correspondenceGlueMetric R hε hR
  Isometry.of_dist_eq fun _ _ => rfl

theorem isometry_inr_correspondenceGlue :
    letI := correspondenceGlueMetric R hε hR
    Isometry (Sum.inr : Y → X ⊕ Y) :=
  letI := correspondenceGlueMetric R hε hR
  Isometry.of_dist_eq fun _ _ => rfl

/-- In the glued space, the two points of a pair of `R` are at distance `ε`. -/
theorem dist_inl_inr_correspondenceGlue {p : X × Y} (hp : p ∈ R) :
    letI := correspondenceGlueMetric R hε hR
    dist (Sum.inl p.1 : X ⊕ Y) (Sum.inr p.2) = ε :=
  glueDist_glued_points (fun p : R => p.1.1) (fun p : R => p.1.2) ε ⟨p, hp⟩

end Glue

/-- A relation of distortion less than `2ε` satisfies the distance condition of the gluing. -/
theorem abs_dist_sub_le_of_edistortion_le {R : Set (X × Y)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : edistortion R ≤ ENNReal.ofReal (2 * ε)) :
    ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * ε := by
  intro p hp q hq
  have e := (edist_dist_le_edistortion hp hq).trans h
  rw [edist_dist, Real.dist_eq] at e
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e

/-- If `d_GH(X, Y) < ε`, then `X` and `Y` embed isometrically into a common metric space through
`φ` and `ψ`, and a correspondence `R` pairs points whose images are at distance at most `ε`; in
particular the two images are within Hausdorff distance `ε` (Burago–Burago–Ivanov, Theorem
7.3.25; the ambient space of Lemmas A.1 and A.3 of arXiv:1706.04876). -/
theorem exists_isometry_of_correspondenceEGHDist_lt {ε : ℝ} (hε : 0 < ε)
    (h : correspondenceEGHDist X Y < ENNReal.ofReal ε) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (φ : X → Z) (ψ : Y → Z) (R : Set (X × Y)),
      Isometry φ ∧ Isometry ψ ∧ IsCorrespondence R ∧ ∀ p ∈ R, dist (φ p.1) (ψ p.2) ≤ ε := by
  rw [correspondenceEGHDist_def,
    ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hε.le, mul_comm] at h
  obtain ⟨R, hR⟩ := iInf_lt_iff.mp h
  obtain ⟨hRc, hRd⟩ := iInf_lt_iff.mp hR
  rcases isEmpty_or_nonempty X with hX | hX
  · let := Metric.metricSpaceSum (X := X) (Y := Y)
    refine ⟨X ⊕ Y, inferInstance, Sum.inl, Sum.inr, R, Metric.isometry_inl, Metric.isometry_inr,
      hRc, fun p _ => isEmptyElim p.1⟩
  · obtain ⟨x⟩ := hX
    obtain ⟨y, hxy⟩ := hRc.exists_right x
    have : Nonempty R := ⟨⟨(x, y), hxy⟩⟩
    have hd := abs_dist_sub_le_of_edistortion_le hε.le hRd.le
    let := correspondenceGlueMetric R hε hd
    exact ⟨X ⊕ Y, inferInstance, Sum.inl, Sum.inr, R, isometry_inl_correspondenceGlue R hε hd,
      isometry_inr_correspondenceGlue R hε hd, hRc,
      fun p hp => (dist_inl_inr_correspondenceGlue R hε hd hp).le⟩

end TopComb
