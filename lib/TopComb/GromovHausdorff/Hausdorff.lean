module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# The Gromov–Hausdorff distance is at most the Hausdorff distance

If `φ : X → F` and `ψ : Y → F` are isometric embeddings of pseudometric spaces into a common
space `F`, the correspondence Gromov–Hausdorff distance `Metric.correspondenceEGHDist X Y` is at
most the Hausdorff distance between their ranges. For two subsets of one space this is the
inequality `d_GH(X, Y) ≤ d_H(X, Y)`, inequality (1) of arXiv:2309.16648 (H. Adams, F. Frick,
S. Majhi, N. McBride). It is the analogue of Mathlib's `GromovHausdorff.ghDist_le_hausdorffDist`
for the extended distance `Metric.correspondenceEGHDist`, which is defined for all pseudometric
spaces.

## Main results

* `TopComb.correspondenceEGHDist_le_hausdorffEDist_range`: the bound for isometric embeddings.
* `TopComb.correspondenceEGHDist_le_hausdorffEDist_image`: the bound for `X ⊆ E`, `Y ⊆ F` and an
  isometry `E → F`.
* `TopComb.correspondenceEGHDist_le_hausdorffEDist`: the bound for subsets of one space.
-/

@[expose] public section

open Metric ENNReal

namespace TopComb

/-- The correspondence Gromov–Hausdorff distance between two pseudometric spaces is at most the
Hausdorff distance between the ranges of isometric embeddings `φ : X → F` and `ψ : Y → F` into a
common space (arXiv:2309.16648, inequality (1)). -/
theorem correspondenceEGHDist_le_hausdorffEDist_range {X Y F : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace F] {φ : X → F} {ψ : Y → F} (hφ : Isometry φ)
    (hψ : Isometry ψ) :
    correspondenceEGHDist X Y ≤ hausdorffEDist (Set.range φ) (Set.range ψ) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  set c' := c.toReal
  have hcc : ENNReal.ofReal c' = c := ofReal_toReal hctop
  -- The relation `dist (φ x) (ψ y) < c'` is a correspondence of distortion at most `2 c'`.
  let R : Set (X × Y) := {p | dist (φ p.1) (ψ p.2) < c'}
  have hR : IsCorrespondence R := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b, ⟨y, rfl⟩, hxy⟩ :=
        exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hc
      refine ⟨y, ?_⟩
      rw [edist_dist, ← hcc] at hxy
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hxy
    · rw [hausdorffEDist_comm] at hc
      obtain ⟨a, ⟨x, rfl⟩, hya⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self y) hc
      refine ⟨x, ?_⟩
      rw [edist_dist, ← hcc, dist_comm] at hya
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hya
  have hdis : edistortion R ≤ ENNReal.ofReal (2 * c') := by
    rw [edistortion_le_iff]
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
    simp only [R, Set.mem_ofPred_eq] at hp hq
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : dist x x' = dist (φ x) (φ x') := (hφ.dist_eq x x').symm
    have h2 : dist y y' = dist (ψ y) (ψ y') := (hψ.dist_eq y y').symm
    simp only [h1, h2]
    rw [abs_le]
    constructor <;>
    linarith [dist_triangle4 (φ x) (ψ y) (ψ y') (φ x'), dist_triangle4 (ψ y) (φ x) (φ x') (ψ y'),
      dist_comm (φ x) (ψ y), dist_comm (φ x') (ψ y')]
  calc correspondenceEGHDist X Y
      ≤ edistortion R / 2 := by
        rw [correspondenceEGHDist_def]
        gcongr
        exact iInf₂_le R hR
    _ ≤ ENNReal.ofReal (2 * c') / 2 := by gcongr
    _ = c := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hcc, mul_comm]
        exact ENNReal.mul_div_cancel_right two_ne_zero ofNat_ne_top

/-- The correspondence Gromov–Hausdorff distance between `X ⊆ E` and `Y ⊆ F` is at most the
Hausdorff distance in `F` between `Y` and the image of `X` under an isometry `φ : E → F`
(arXiv:2309.16648, inequality (1) and the proof of Theorem 5). -/
theorem correspondenceEGHDist_le_hausdorffEDist_image {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {φ : E → F} (hφ : Isometry φ) (X : Set E) (Y : Set F) :
    correspondenceEGHDist X Y ≤ hausdorffEDist (φ '' X) Y := by
  have h := correspondenceEGHDist_le_hausdorffEDist_range (hφ.comp (isometry_subtype_coe (s := X)))
    (isometry_subtype_coe (s := Y))
  rwa [Set.range_comp, Subtype.range_coe, Subtype.range_coe] at h

/-- The correspondence Gromov–Hausdorff distance between two subsets of a pseudometric space is
at most their Hausdorff distance: inequality (1) of arXiv:2309.16648. -/
theorem correspondenceEGHDist_le_hausdorffEDist {E : Type*} [PseudoMetricSpace E] (X Y : Set E) :
    correspondenceEGHDist X Y ≤ hausdorffEDist X Y := by
  simpa using correspondenceEGHDist_le_hausdorffEDist_image isometry_id X Y

end TopComb
