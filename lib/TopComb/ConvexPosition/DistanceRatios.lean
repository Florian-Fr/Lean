module

public import Mathlib.Topology.MetricSpace.Infsep
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# The ratio of the largest and the smallest distance of finitely many points

Let the distances of any two different points of a finite set `X` in a normed space of dimension
`d` be between `δ > 0` and `D`. The balls of radius `δ / 2` around the points are disjoint and lie
in a ball of radius `D + δ / 2`, so `X` has at most `(1 + 2 D / δ)^d` points. Sets for which this
bound is sharp up to a constant factor are called dense; the convex independent subsets of dense
sets in the plane were studied by N. Alon, M. Katchalski, W. R. Pulleyblank and by P. Valtr.

## Main results

* `TopComb.ConvexPosition.card_le_one_add_div_pow`: the bound for the number of points.
* `TopComb.ConvexPosition.sqrt_card_div_three_le`: for at least two points in the plane the ratio of
  the largest and the smallest distance is at least `√n / 3`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1, bibliography and remarks.
-/

public section

open Finset Module

namespace TopComb.ConvexPosition

/-- **Points with bounded distances.** If the distances of different points of `X` are at least
`δ > 0` and at most `D`, then `X` has at most `(1 + 2 D / δ)^d` points, where `d` is the dimension.
-/
theorem card_le_one_add_div_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Finset E} {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) (h2 : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) :
    (#X : ℝ) ≤ (1 + 2 * D / δ) ^ finrank ℝ E := by
  obtain rfl | ⟨x, hx⟩ := X.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero]
    positivity
  lift D to NNReal using hD
  -- the bound for separated sets, with a smaller distance
  have h3 : ∀ ε ∈ Set.Ioo 0 δ, (#X : ℝ) ≤ (1 + 2 * D / ε) ^ finrank ℝ E := by
    intro ε hε
    obtain ⟨hε0, hεδ⟩ := hε
    lift ε to NNReal using hε0.le
    refine TauCeti.card_le_of_isSeparated_of_subset_closedBall (x := x)
      (by exact_mod_cast hε0.ne') (fun y hy z hz hyz => ?_) fun y hy => h2 y hy x hx
    change (ε : ENNReal) < edist y z
    rw [edist_nndist, ENNReal.coe_lt_coe]
    exact_mod_cast hεδ.trans_le (h1 y hy z hz hyz)
  have h4 : ContinuousAt (fun ε : ℝ => (1 + 2 * D / ε) ^ finrank ℝ E) δ :=
    (continuousAt_const.add (continuousAt_const.div continuousAt_id hδ.ne')).pow _
  exact ge_of_tendsto (h4.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hδ) h3)

/-- **The ratio of the distances in the plane.** For `n ≥ 2` points in the plane the ratio of the
largest and the smallest distance is at least `√n / 3`. -/
theorem sqrt_card_div_three_le {X : Finset (EuclideanSpace ℝ (Fin 2))} (hX : 2 ≤ #X) :
    √(#X : ℝ) / 3 ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin 2))) /
      Set.infsep (X : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hX
  have hfin := X.finite_toSet
  have hδ : 0 < Set.infsep (X : Set (EuclideanSpace ℝ (Fin 2))) :=
    hfin.infsep_pos_iff_nontrivial.2 ⟨x, hx, y, hy, hxy⟩
  have h1 := card_le_one_add_div_pow (X := X) hδ Metric.diam_nonneg
    (fun x hx y hy hxy => Set.infsep_le_dist_of_mem hx hy hxy)
    fun x hx y hy => Metric.dist_le_diam_of_mem hfin.isBounded hx hy
  have h2 : 1 ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin 2))) /
      Set.infsep (X : Set (EuclideanSpace ℝ (Fin 2))) :=
    (one_le_div hδ).2 ((Set.infsep_le_dist_of_mem hx hy hxy).trans
      (Metric.dist_le_diam_of_mem hfin.isBounded hx hy))
  rw [finrank_euclideanSpace_fin, mul_div_assoc] at h1
  have h3 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  linarith

end TopComb.ConvexPosition
