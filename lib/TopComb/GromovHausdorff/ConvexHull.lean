module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hausdorff distance of convex hulls

In a real normed space, the Hausdorff distance between the convex hulls of two sets is at most
the Hausdorff distance between the sets: the closed `r`-thickening of a convex set is convex.
This is used in Remark 8.1 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride).

## Main results

* `TopComb.hausdorffEDist_convexHull_le`
-/

@[expose] public section

open Metric

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every point of `s` is within `r` of `t`, every point of `convexHull ℝ s` is within `r` of
`convexHull ℝ t`. -/
theorem infEDist_convexHull_le {s t : Set E} {r : ℝ}
    (h : ∀ x ∈ s, infEDist x t ≤ ENNReal.ofReal r)
    {x : E} (hx : x ∈ convexHull ℝ s) : infEDist x (convexHull ℝ t) ≤ ENNReal.ofReal r := by
  have hsub : s ⊆ cthickening r (convexHull ℝ t) := fun y hy ↦
    mem_cthickening_iff.mpr ((infEDist_anti (subset_convexHull ℝ t)).trans (h y hy))
  exact mem_cthickening_iff.mp
    (convexHull_min hsub ((convex_convexHull ℝ t).cthickening r) hx)

/-- The Hausdorff distance between convex hulls is at most the Hausdorff distance between the
sets (arXiv:2309.16648, Remark 8.1). -/
theorem hausdorffEDist_convexHull_le (s t : Set E) :
    hausdorffEDist (convexHull ℝ s) (convexHull ℝ t) ≤ hausdorffEDist s t := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  have hcc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hctop
  have h1 : ∀ x ∈ s, infEDist x t ≤ ENNReal.ofReal c.toReal := fun x hx ↦ by
    rw [hcc]; exact (infEDist_le_hausdorffEDist_of_mem hx).trans hc.le
  have h2 : ∀ x ∈ t, infEDist x s ≤ ENNReal.ofReal c.toReal := fun x hx ↦ by
    rw [hcc]
    exact (infEDist_le_hausdorffEDist_of_mem hx).trans (hausdorffEDist_comm.trans_lt hc).le
  rw [← hcc]
  exact hausdorffEDist_le_of_infEDist (fun x hx ↦ infEDist_convexHull_le h1 hx)
    (fun x hx ↦ infEDist_convexHull_le h2 hx)

end TopComb
