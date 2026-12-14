module

public import TopComb.GromovHausdorff.Hausdorff

/-!
# `r`-thickenings and the Gromov–Hausdorff distance

Following Gromov (*Filling Riemannian manifolds*, 1.B), a metric space `Z` is an `r`-thickening of
`X` if `X` sits isometrically in `Z` and every point of `Z` is within distance `r` of `X`. Here the
inclusion is an arbitrary isometric embedding `f : X → Z` (`TopComb.IsRThickening`), and the
distance from `z` to `X` is the infimum `Metric.infEDist z (Set.range f)`, so that `r` need not be
attained. An `r`-thickening is within correspondence Gromov–Hausdorff distance `r` of `X`
(`TopComb.IsRThickening.correspondenceEGHDist_le`), as in Section 2 of arXiv:1706.04876.
-/

@[expose] public section

open Metric ENNReal

namespace TopComb

variable {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]

/-- `f` exhibits `Z` as an `r`-thickening of `X`: `f` is an isometric embedding and every point of
`Z` is within distance `r` of its range. -/
def IsRThickening (r : ℝ) (f : X → Z) : Prop :=
  Isometry f ∧ ∀ z, infEDist z (Set.range f) ≤ ENNReal.ofReal r

namespace IsRThickening

variable {r : ℝ} {f : X → Z}

theorem isometry (h : IsRThickening r f) : Isometry f := h.1

theorem infEDist_le (h : IsRThickening r f) (z : Z) :
    infEDist z (Set.range f) ≤ ENNReal.ofReal r := h.2 z

/-- A point within distance `r` of the range for every point of `Z` gives an `r`-thickening. -/
theorem of_exists_dist_le (hf : Isometry f) (h : ∀ z, ∃ x, dist z (f x) ≤ r) :
    IsRThickening r f := by
  refine ⟨hf, fun z => ?_⟩
  obtain ⟨x, hx⟩ := h z
  calc infEDist z (Set.range f) ≤ edist z (f x) := infEDist_le_edist_of_mem ⟨x, rfl⟩
    _ = ENNReal.ofReal (dist z (f x)) := edist_dist z (f x)
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hx

theorem mono {r' : ℝ} (h : IsRThickening r f) (hrr' : r ≤ r') : IsRThickening r' f :=
  ⟨h.1, fun z => (h.2 z).trans (ENNReal.ofReal_le_ofReal hrr')⟩

/-- An `r`-thickening of `X` is within correspondence Gromov–Hausdorff distance `r` of `X`. -/
theorem correspondenceEGHDist_le (h : IsRThickening r f) :
    correspondenceEGHDist X Z ≤ ENNReal.ofReal r := by
  refine (correspondenceEGHDist_le_hausdorffEDist_range h.1 isometry_id).trans ?_
  rw [Set.range_id]
  refine hausdorffEDist_le_of_infEDist (fun z _ => ?_) (fun z _ => h.2 z)
  exact (infEDist_le_edist_of_mem (Set.mem_univ z)).trans (by simp)

end IsRThickening

end TopComb
