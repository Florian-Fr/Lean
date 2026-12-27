module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The isoperimetric inequality for neighbourhoods in Euclidean space

Among the nonempty sets of a given volume in Euclidean space the ball has the closed neighbourhoods
of the smallest volume. This follows from the inequality of Brunn and Minkowski, because the closed
`t`-neighbourhood of `A` contains the sum of `A` and the ball of radius `t`.

* `TopComb.volume_closedBall_add_le_volume_cthickening`: if a ball of radius `r` has at most the
  volume of `A`, then the ball of radius `r + t` has at most the volume of the closed
  `t`-neighbourhood of `A`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Proposition 14.2.1.
-/

public section

open MeasureTheory Metric Module

open scoped ENNReal Pointwise

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The isoperimetric inequality for neighbourhoods** (J. Matoušek, *Lectures on Discrete
Geometry*, Proposition 14.2.1). Let `A` be a nonempty set in a Euclidean space, and let the volume
of a ball of radius `r ≥ 0` be at most the volume of `A`. Then for `t ≥ 0` the volume of a ball of
radius `r + t` is at most the volume of the closed `t`-neighbourhood of `A`. The set `A` need not be
measurable. -/
theorem volume_closedBall_add_le_volume_cthickening {A : Set E} (hA : A.Nonempty) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) {c : E} (h : volume (closedBall c r) ≤ volume A) (c' : E) :
    volume (closedBall c' (r + t)) ≤ volume (cthickening t A) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨a, ha⟩ := hA
    refine measure_mono fun x _ => ?_
    rw [Subsingleton.elim x a]
    exact self_subset_cthickening A ha
  have hn : finrank ℝ E ≠ 0 := finrank_pos.ne'
  have hn' : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  have hinv : 0 ≤ ((finrank ℝ E : ℝ)⁻¹) := by positivity
  have hball : ∀ (x : E) {s : ℝ}, 0 ≤ s → volume (closedBall x s) ^ ((finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal s * volume (ball (0 : E) 1) ^ ((finrank ℝ E : ℝ)⁻¹) := fun x s hs => by
    rw [Measure.addHaar_closedBall _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ hinv,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv, Real.pow_rpow_inv_natCast hs hn]
  have hsub : A + closedBall (0 : E) t ⊆ cthickening t A := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine mem_cthickening_of_dist_le _ a t A ha ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 hb
  have h1 := TauCeti.volume_rpow_add_volume_rpow_le hn hA (nonempty_closedBall.2 ht)
    (measurableSet_closedBall (x := (0 : E)) (ε := t)).nullMeasurableSet
  have h2 : volume (closedBall c' (r + t)) ^ ((finrank ℝ E : ℝ)⁻¹) ≤
      volume (cthickening t A) ^ ((finrank ℝ E : ℝ)⁻¹) := by
    refine le_trans ?_ (h1.trans (ENNReal.rpow_le_rpow (measure_mono hsub) hinv))
    rw [hball c' (by positivity), hball 0 ht, ENNReal.ofReal_add hr ht, add_mul, ← hball c hr]
    gcongr
  exact (ENNReal.rpow_le_rpow_iff (inv_pos.2 (by positivity))).1 h2

end TopComb
