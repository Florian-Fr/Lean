module

public import TopComb.CubeSlicing.HyperplaneSections
import Mathlib.Analysis.Complex.ExponentialBounds
import TopComb.ConvexVolume.BallAsymptotics

/-!
# Central sections of a cube and of a ball

In high dimension there is a ball of volume smaller than one, all of whose central hyperplane
sections are larger than those of the unit cube with the same centre. The sections of the cube have
volume at most `√2` by Ball's theorem, and those of the ball of volume one have volumes that tend to
`√e`. Hence in high dimension the question of Busemann and Petty, whether smaller central sections
of symmetric convex bodies imply a smaller volume, has a negative answer.

## Main result

* `TopComb.CubeSlicing.eventually_exists_ball_sections_gt_cube`

## References

* K. Ball, *Some remarks on the geometry of convex sets*, in: Geometric Aspects of Functional
  Analysis (1986/87), Lecture Notes in Math. 1317 (1988), 224–231
* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1, p. 313
-/

public section

open MeasureTheory Metric Set Real Filter Module
open scoped ENNReal Topology
open TopComb.FinslerVolume

namespace TopComb.CubeSlicing

/-- The volume of the cube `[-1/2, 1/2]^n` is one. -/
theorem volume_centeredCube (n : ℕ) :
    volume {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} = 1 := by
  have h : MeasurableSet (centeredCube n) := .univ_pi fun _ ↦ measurableSet_Icc
  have h1 := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h.nullMeasurableSet
  refine h1.trans ?_
  rw [centeredCube, volume_pi_pi]
  norm_num

/-- **The cube and the ball.** In every sufficiently high dimension there is a ball with centre `0`
of volume smaller than that of the cube `[-1/2, 1/2]^n`, such that every section of the cube by a
hyperplane through `0` has smaller volume than the section of the ball. -/
theorem eventually_exists_ball_sections_gt_cube : ∀ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
    (∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ L + 1 = n →
      volume {x : L | (x : EuclideanSpace ℝ (Fin n)).ofLp ∈ centeredCube n} <
        volume {x : L | (x : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 r}) ∧
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) <
      volume {x : EuclideanSpace ℝ (Fin n) | x.ofLp ∈ centeredCube n} := by
  have h1 : √2 < √(exp 1) := sqrt_lt_sqrt two_pos.le (by linarith [exp_one_gt_d9])
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [tendsto_volume_section_unitVolumeBall.eventually (lt_mem_nhds h1)] with n hn
  have hR := unitVolumeRadius_pos (n + 1)
  have hc : Continuous fun r : ℝ ↦ r ^ n * euclideanBallVolume n := by fun_prop
  have h2 := ((hc.tendsto (unitVolumeRadius (n + 1))).mono_left
    (nhdsWithin_le_nhds (s := Iio (unitVolumeRadius (n + 1))))).eventually (lt_mem_nhds hn)
  obtain ⟨r, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT hR)).exists
  refine ⟨r, h4.1, fun L hL ↦ ?_, ?_⟩
  · refine (volume_centeredCube_section_le hL).trans_lt ?_
    have h5 := volume_real_section_closedBall L h4.1.le
    rw [show finrank ℝ L = n by omega] at h5
    have h6 : 0 < r ^ n * euclideanBallVolume n := (sqrt_pos.2 two_pos).trans h3
    rw [← h5] at h3 h6
    rw [← ofReal_measureReal (by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_top] at h6
      exact h6.false)]
    exact (ENNReal.ofReal_lt_ofReal_iff h6).2 h3
  · rw [volume_centeredCube, ← ofReal_measureReal measure_closedBall_lt_top.ne,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos,
      Measure.addHaar_real_closedBall' volume _ h4.1.le,
      volume_real_closedBall_eq_euclideanBallVolume, finrank_euclideanSpace, Fintype.card_fin]
    have h5 := unitVolumeRadius_pow (n := n + 1) (by omega)
    have h6 := euclideanBallVolume_pos (n + 1)
    calc r ^ (n + 1) * euclideanBallVolume (n + 1)
        < unitVolumeRadius (n + 1) ^ (n + 1) * euclideanBallVolume (n + 1) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h4.2 h4.1.le (by omega)) h6
      _ = 1 := by rw [h5, inv_mul_cancel₀ h6.ne']

end TopComb.CubeSlicing
