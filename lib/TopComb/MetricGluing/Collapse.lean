module

public import TopComb.MetricGluing.MetricQuotient
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Quotients that identify more points

The metric quotient by an equivalence relation identifies all points at gluing distance `0`, and
these can be many more points than those that are related.

* `subsingleton_metricQuotient_of_dense`: if some class is dense, then the metric quotient is a
  point. An example is the interval `[0, 1]` with all rational points glued together.
* `gluingEDist_eq_zero_of_contraction`: if each point is identified with its image under a map that
  contracts all distances by a factor `C < 1`, then the gluing distance is `0` for points at finite
  distance. An example is the plane with `(x, y)` glued to `(-y, 2 x)`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.1.10 and the
  text after Exercise 3.1.13.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

variable {X : Type*} [PseudoEMetricSpace X] {r : X → X → Prop}

/-- If the points at gluing distance `0` from `x` are dense, then the metric quotient is a point. -/
theorem subsingleton_metricQuotient_of_dense {x : X} (h : Dense {y | gluingEDist r x y = 0}) :
    Subsingleton (MetricQuotient r) := by
  refine ⟨fun p q => ?_⟩
  induction p with | _ y => ?_
  induction q with | _ z => ?_
  refine MetricQuotient.mk_eq_mk.2 (nonpos_iff_eq_zero.1 ?_)
  refine (gluingEDist_triangle r y x z).trans_eq ?_
  rw [gluingEDist_comm, gluingEDist_eq_zero_of_dense h, gluingEDist_eq_zero_of_dense h, add_zero]

/-- **Gluing along a contraction.** Let `f` contract all distances by a factor `C < 1`, and let each
point `x` have gluing distance `0` from `f x`. Then points at finite distance have gluing
distance `0`. -/
theorem gluingEDist_eq_zero_of_contraction {f : X → X} {C : ℝ≥0} (hC : C < 1)
    (hf : LipschitzWith C f) (hr : ∀ x, gluingEDist r x (f x) = 0) {x y : X}
    (hxy : edist x y ≠ ∞) : gluingEDist r x y = 0 := by
  have h1 (n : ℕ) (x : X) : gluingEDist r x (f^[n] x) = 0 := by
    induction n with
    | zero => exact gluingEDist_self r x
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine nonpos_iff_eq_zero.1 ((gluingEDist_triangle r x (f^[n] x) _).trans_eq ?_)
      rw [ih, hr, add_zero]
  have h2 (n : ℕ) : gluingEDist r x y ≤ (C : ℝ≥0∞) ^ n * edist x y := by
    rw [gluingEDist_congr_left (h1 n x), gluingEDist_congr_right (h1 n y)]
    refine (gluingEDist_le_edist r _ _).trans ?_
    simpa using hf.iterate n x y
  have h3 : Tendsto (fun n : ℕ => (C : ℝ≥0∞) ^ n * edist x y) atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.mul_const (b := edist x y)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.coe_lt_one_iff.2 hC)) (.inr hxy)
    rwa [zero_mul] at h4
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h3 h2)

/-- **The interval `[0, 1]` with all rational points glued is a point** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, after Exercise 3.1.13). -/
theorem subsingleton_metricQuotient_rational : Subsingleton (MetricQuotient
    fun s t : Icc (0 : ℝ) 1 => s = t ∨ ((∃ a : ℚ, (a : ℝ) = s) ∧ ∃ b : ℚ, (b : ℝ) = t)) := by
  refine subsingleton_metricQuotient_of_dense (x := ⟨0, by simp⟩) (Metric.dense_iff.2 ?_)
  rintro ⟨x, hx⟩ ε hε
  obtain ⟨y, hy1, hy⟩ : ∃ a : ℚ, (a : ℝ) ∈ Icc (0 : ℝ) 1 ∧ dist (a : ℝ) x < ε := by
    rcases hx.1.eq_or_lt with rfl | h0
    · exact ⟨0, by simp, by simpa using hε⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt h0 (sub_lt_self x hε))
      rw [max_lt_iff] at ha1
      refine ⟨a, ⟨ha1.1.le, ha2.le.trans hx.2⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ha2)]
      linarith [ha1.2]
  exact ⟨⟨y, hy1⟩, hy, gluingEDist_eq_zero_of_rel (.inr ⟨⟨0, by simp⟩, y, rfl⟩)⟩

/-- **Gluing along a linear map with `T² = -2`.** If each point `v` is glued to `T v`, then all
gluing distances are `0`. For the plane and `T (x, y) = (-y, 2 x)` this is Example 3.1.10 of
D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001. The reason is that
`-v / 2` is glued to `T (-v / 2)`, and this point to `T (T (-v / 2)) = v`. -/
theorem gluingEDist_eq_zero_of_sq_eq_neg_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →ₗ[ℝ] E} (hT : ∀ v, T (T v) = (-2 : ℝ) • v) (v w : E) :
    gluingEDist (fun v w : E => w = T v) v w = 0 := by
  refine gluingEDist_eq_zero_of_contraction (f := fun v => (-(2 : ℝ)⁻¹) • v) (C := 2⁻¹)
    (NNReal.coe_lt_coe.1 (by norm_num)) (LipschitzWith.of_dist_le_mul fun v w => ?_) (fun v => ?_)
    (edist_ne_top v w)
  · rw [dist_smul₀, norm_neg]
    simp
  · refine nonpos_iff_eq_zero.1 ((gluingEDist_triangle _ v (T ((-(2 : ℝ)⁻¹) • v)) _).trans_eq ?_)
    have h1 : T (T ((-(2 : ℝ)⁻¹) • v)) = v := by
      rw [hT, smul_smul]
      norm_num
    have h2 : gluingEDist (fun v w : E => w = T v) v (T ((-(2 : ℝ)⁻¹) • v)) = 0 :=
      (gluingEDist_comm _ _ _).trans (gluingEDist_eq_zero_of_rel h1.symm)
    have h3 : gluingEDist (fun v w : E => w = T v) (T ((-(2 : ℝ)⁻¹) • v)) (-(2 : ℝ)⁻¹ • v) = 0 :=
      (gluingEDist_comm _ _ _).trans (gluingEDist_eq_zero_of_rel rfl)
    rw [h2, h3, add_zero]

end TopComb.MetricGluing
