module

public import TopComb.NormalBalls.BoundaryPoints
public import TopComb.NormalBalls.Extension
import TauCeti.Topology.Circle.Normalize
import TopComb.LengthSpaces.Midpoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# A cone with a geodesic that is not extendible

The quotient of the plane `ℂ` by `z ↦ -z`, with the quotient metric, is a cone of total angle `π`.
The map `z ↦ z ^ 2` identifies it with `ℂ`; this gives the metric space `HalfCone`: the distance of
`a ^ 2` and `b ^ 2` is the minimum of `‖a - b‖` and `‖a + b‖` (`HalfCone.dist_mk`).

* `HalfCone.isGeodesicSpace`, `HalfCone.completeSpace`: the cone is a complete geodesic space.
* `HalfCone.homeomorph`: it is homeomorphic to `ℂ`.
* `HalfCone.not_isExtendibleBeyond`: no geodesic that ends in the vertex is extendible beyond it.
* `HalfCone.not_contractibleSpace_ball_diff`: no punctured ball around the vertex is contractible.

Hence the statement that small punctured balls at the end of a geodesic that is not extendible are
contractible (`eventually_contractibleSpace_ball_diff`) needs the upper curvature bound, and the
cone is not a space of curvature bounded above (`HalfCone.not_curvatureBoundedAbove`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Exercise 9.1.27 (2).
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

/-- The **cone of total angle `π`**: the quotient of `ℂ` by `z ↦ -z`. The point of the cone given by
`a` is `a ^ 2`. -/
def HalfCone : Type := ℂ

namespace HalfCone

/-- The identity map from `ℂ` to the cone. -/
def ofComplex : ℂ ≃ HalfCone := Equiv.refl ℂ

/-- The quotient map from the plane to the cone. -/
def mk (a : ℂ) : HalfCone := ofComplex (a ^ 2)

theorem surjective_mk : Function.Surjective mk := fun z => by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (ofComplex.symm z) two_pos
  exact ⟨a, by rw [mk, ha, Equiv.apply_symm_apply]⟩

theorem mk_eq_mk_iff {a b : ℂ} : mk a = mk b ↔ a = b ∨ a = -b :=
  ofComplex.injective.eq_iff.trans sq_eq_sq_iff_eq_or_eq_neg

/-- A square root of a point of the cone. -/
noncomputable def rt : HalfCone → ℂ := Function.surjInv surjective_mk

private theorem mk_rt (z : HalfCone) : mk (rt z) = z := Function.surjInv_eq surjective_mk z

private theorem rt_mk (a : ℂ) : rt (mk a) = a ∨ rt (mk a) = -a := mk_eq_mk_iff.1 (mk_rt _)

noncomputable instance : Dist HalfCone := ⟨fun z w => min ‖rt z - rt w‖ ‖rt z + rt w‖⟩

/-- **The metric of the cone.** -/
theorem dist_mk (a b : ℂ) : dist (mk a) (mk b) = min ‖a - b‖ ‖a + b‖ := by
  change min ‖rt (mk a) - rt (mk b)‖ ‖rt (mk a) + rt (mk b)‖ = _
  have e1 : ‖-a + b‖ = ‖a - b‖ := by rw [← norm_neg]; congr 1; ring
  have e2 : ‖-a - b‖ = ‖a + b‖ := by rw [← norm_neg]; congr 1; ring
  rcases rt_mk a with ha | ha <;> rcases rt_mk b with hb | hb <;> rw [ha, hb]
  · rw [sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
  · rw [e1, e2, min_comm]
  · rw [sub_neg_eq_add, ← sub_eq_add_neg, e1, e2]

theorem dist_mk_le (a b : ℂ) : dist (mk a) (mk b) ≤ ‖a - b‖ := by
  rw [dist_mk]; exact min_le_left _ _

/-- For given `a` a point has a representative `b` that realizes the distance. -/
theorem exists_dist_eq (a : ℂ) (w : HalfCone) : ∃ b, mk b = w ∧ dist (mk a) w = ‖a - b‖ := by
  obtain ⟨b, rfl⟩ := surjective_mk w
  rw [dist_mk]
  rcases min_choice ‖a - b‖ ‖a + b‖ with h | h
  · exact ⟨b, rfl, h⟩
  · exact ⟨-b, mk_eq_mk_iff.2 (.inr rfl), by rw [h, sub_neg_eq_add]⟩

noncomputable instance : MetricSpace HalfCone where
  dist_self z := by
    obtain ⟨a, rfl⟩ := surjective_mk z
    rw [dist_mk, sub_self, norm_zero]
    exact min_eq_left (norm_nonneg _)
  dist_comm z w := by
    obtain ⟨a, rfl⟩ := surjective_mk z
    obtain ⟨b, rfl⟩ := surjective_mk w
    rw [dist_mk, dist_mk, norm_sub_rev, add_comm]
  dist_triangle x y z := by
    obtain ⟨b, rfl⟩ := surjective_mk y
    obtain ⟨a, ha, h1⟩ := exists_dist_eq b x
    obtain ⟨c, hc, h2⟩ := exists_dist_eq b z
    have h3 : dist x (mk b) = ‖a - b‖ := by
      rw [← ha, dist_mk, norm_sub_rev, add_comm, ← dist_mk, ha, h1, norm_sub_rev]
    rw [h2, h3, ← ha, ← hc]
    exact (dist_mk_le a c).trans (norm_sub_le_norm_sub_add_norm_sub a b c)
  eq_of_dist_eq_zero {z w} h := by
    obtain ⟨a, rfl⟩ := surjective_mk z
    obtain ⟨b, hb, h1⟩ := exists_dist_eq a w
    rw [h] at h1
    rw [← hb, sub_eq_zero.1 (norm_eq_zero.1 h1.symm)]

/-- The vertex of the cone. -/
def vertex : HalfCone := mk 0

theorem dist_vertex (a : ℂ) : dist (mk a) vertex = ‖a‖ := by
  rw [vertex, dist_mk, sub_zero, add_zero, min_self]

/-! ### The cone as a topological space -/

theorem continuous_mk : Continuous mk := by
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun b => dist_mk_le b a) ?_
  have h : Continuous fun b : ℂ => ‖b - a‖ := by fun_prop
  simpa using h.tendsto a

/-- The identity from `ℂ` to the cone is Hölder continuous with the exponent `1 / 2`. -/
theorem dist_sq_le (z w : ℂ) : dist (ofComplex z) (ofComplex w) ^ 2 ≤ ‖z - w‖ := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have e : z - w = (a - b) * (a + b) := by
    rw [← ha, ← hb]; ring
  rw [e, norm_mul, ← ha, ← hb, ← mk, ← mk, dist_mk, sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

theorem norm_sub_le (a b : ℂ) : ‖a ^ 2 - b ^ 2‖ ≤ dist (mk a) (mk b) * (‖a‖ + ‖b‖) := by
  have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [e, norm_mul, dist_mk]
  rcases min_choice ‖a - b‖ ‖a + b‖ with h | h <;> rw [h]
  · exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (_root_.norm_sub_le _ _) (norm_nonneg _)

/-- **The cone is homeomorphic to the plane.** -/
def homeomorph : ℂ ≃ₜ HalfCone where
  toEquiv := ofComplex
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun w => tendsto_iff_dist_tendsto_zero.2 ?_
    have h : Continuous fun z : ℂ => √‖z - w‖ := by fun_prop
    have h0 := h.tendsto w
    rw [sub_self, norm_zero, sqrt_zero] at h0
    exact squeeze_zero (fun _ => dist_nonneg) (fun z => le_sqrt_of_sq_le (dist_sq_le z w)) h0
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun w => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    obtain ⟨b, rfl⟩ := surjective_mk w
    have h : Continuous fun z : HalfCone =>
        dist z (mk b) * (dist z vertex + dist (mk b) vertex) := by fun_prop
    have h0 := h.tendsto (mk b)
    rw [dist_self, zero_mul] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h0
    obtain ⟨a, rfl⟩ := surjective_mk z
    rw [dist_vertex, dist_vertex]
    exact norm_sub_le a b

/-! ### The cone as a metric space -/

/-- The cone is a geodesic space: the images of suitable segments are shortest paths. -/
instance isGeodesicSpace : IsGeodesicSpace HalfCone where
  exists_isGeodesicSegment x y := by
    obtain ⟨a, rfl⟩ := surjective_mk x
    obtain ⟨b, rfl, hd⟩ := exists_dist_eq a y
    have hle (s t : ℝ) : dist (mk (a + (s : ℂ) * (b - a))) (mk (a + (t : ℂ) * (b - a))) ≤
        |s - t| * dist (mk a) (mk b) := by
      refine (dist_mk_le _ _).trans_eq ?_
      rw [hd, show a + (s : ℂ) * (b - a) - (a + (t : ℂ) * (b - a)) = ((s - t : ℝ) : ℂ) * (b - a) by
        push_cast; ring, norm_mul, Complex.norm_real, norm_eq_abs, norm_sub_rev b a]
    refine ⟨fun t => mk (a + (t : ℂ) * (b - a)), isGeodesicSegment_of_dist_le_mul_abs (by simp)
      (by simp) fun s _ t _ => (hle s t).trans_eq (mul_comm _ _)⟩

/-- The cone is complete. -/
instance completeSpace : CompleteSpace HalfCone := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- the points are in a closed ball, which is compact
  obtain ⟨R, hR⟩ := hu.isBounded_range.subset_closedBall vertex
  have hK : IsCompact (closedBall vertex R) := by
    refine ((isCompact_closedBall (0 : ℂ) R).image continuous_mk).of_isClosed_subset
      isClosed_closedBall fun z hz => ?_
    obtain ⟨a, rfl⟩ := surjective_mk z
    rw [mem_closedBall, dist_vertex] at hz
    exact ⟨a, by rwa [mem_closedBall, dist_zero_right], rfl⟩
  obtain ⟨z, -, hz⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete
    (fun n => hR (mem_range_self n)) hu
  exact ⟨z, hz⟩

/-- **No geodesic passes through the vertex of the cone.** -/
theorem not_isExtendibleBeyond {γ : ℝ → HalfCone} {a : ℝ} (ha : 0 < a)
    (hγ : γ a = vertex) : ¬IsExtendibleBeyond γ a := by
  rintro ⟨b, hb, σ, hσ, hE⟩
  obtain ⟨ε, hε, h⟩ := hσ a ⟨ha.le, hb.le⟩
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η > 0, η < ε ∧ η ≤ a ∧ η ≤ b - a :=
    ⟨min (ε / 2) (min a (b - a)), lt_min (half_pos hε) (lt_min ha (sub_pos.2 hb)),
      (min_le_left _ _).trans_lt (half_lt_self hε), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have m0 : a ∈ Icc 0 b ∩ ball a ε := ⟨⟨ha.le, hb.le⟩, mem_ball_self hε⟩
  have m1 : a - η ∈ Icc 0 b ∩ ball a ε := ⟨⟨by linarith, by linarith⟩, by
    rw [mem_ball, Real.dist_eq, show a - η - a = -η by ring, abs_neg, abs_of_pos hη]; exact h1⟩
  have m2 : a + η ∈ Icc 0 b ∩ ball a ε := ⟨⟨by linarith, by linarith⟩, by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; exact h1⟩
  have hv : σ a = vertex := by rw [hE ⟨ha.le, le_rfl⟩, hγ]
  have d1 := h _ m1 _ m0
  have d2 := h _ m2 _ m0
  have d3 := h _ m1 _ m2
  obtain ⟨u, hu⟩ := surjective_mk (σ (a - η))
  obtain ⟨w, hw⟩ := surjective_mk (σ (a + η))
  rw [hv, ← hu, dist_vertex, show a - η - a = -η by ring, abs_neg, abs_of_pos hη] at d1
  rw [hv, ← hw, dist_vertex, add_sub_cancel_left, abs_of_pos hη] at d2
  rw [← hu, ← hw, dist_mk, show a - η - (a + η) = -(2 * η) by ring, abs_neg,
    abs_of_pos (by positivity)] at d3
  have h4 := min_le_left ‖u - w‖ ‖u + w‖
  have h5 := min_le_right ‖u - w‖ ‖u + w‖
  rw [d3] at h4 h5
  have h6 := parallelogram_law_with_norm ℝ u w
  rw [d1, d2] at h6
  nlinarith

/-- There are geodesics that end in the vertex. -/
theorem exists_isShortestOn_vertex :
    ∃ γ : ℝ → HalfCone, IsShortestOn γ (Icc 0 1) ∧ γ 1 = vertex := by
  refine ⟨fun t => mk ((1 - t : ℝ) : ℂ), fun s hs t ht => ?_, by simp [vertex]⟩
  have h1 : (0 : ℝ) ≤ (1 - s) + (1 - t) := by linarith [hs.2, ht.2]
  rw [dist_mk, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    norm_eq_abs, norm_eq_abs, abs_of_nonneg h1, show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]
  refine min_eq_left (abs_le.2 ⟨by linarith [hs.2, ht.2, hs.1, ht.1], by
    linarith [hs.2, ht.2, hs.1, ht.1]⟩)

/-- **Punctured balls around the vertex are not contractible.** -/
theorem not_contractibleSpace_ball_diff {r : ℝ} (hr : 0 < r) :
    ¬ContractibleSpace (ball vertex r \ {vertex} : Set HalfCone) := by
  -- the circle of the points `(r / 2) ^ 2 * z` of the cone
  have hr2 : (0 : ℝ) < (r / 2) ^ 2 := by positivity
  have hne (z : HalfCone) (hz : z ≠ vertex) : homeomorph.symm z ≠ 0 := fun h => hz (by
    rw [← homeomorph.apply_symm_apply z, h, vertex, mk, zero_pow two_ne_zero]; rfl)
  have h1 (z : Circle) : homeomorph (((r / 2) ^ 2 : ℝ) * (z : ℂ)) ∈ ball vertex r \ {vertex} := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (((r / 2) ^ 2 : ℝ) * (z : ℂ)) two_pos
    have hn : ‖a‖ ^ 2 = (r / 2) ^ 2 := by
      rw [← norm_pow, ha, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, norm_eq_abs,
        abs_of_pos hr2]
    have hn' : ‖a‖ = r / 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hn
    rw [← ha]
    change mk a ∈ _
    refine ⟨by rw [mem_ball, dist_vertex, hn']; linarith, fun h => ?_⟩
    have := dist_vertex a
    rw [mem_singleton_iff.1 h, dist_self, hn'] at this
    linarith
  let g : C((ball vertex r \ {vertex} : Set HalfCone), ℂ) :=
    ⟨fun z => homeomorph.symm z, by fun_prop⟩
  refine not_contractibleSpace_of_circle
    ⟨fun z => ⟨homeomorph (((r / 2) ^ 2 : ℝ) * (z : ℂ)), h1 z⟩, by fun_prop⟩
    (g.normalizeToCircle fun z => hne z z.2.2) fun z => Circle.ext ?_
  rw [ContinuousMap.coe_normalizeToCircle_apply]
  simp only [ContinuousMap.coe_mk, g, Homeomorph.symm_apply_apply, norm_mul, Complex.norm_real,
    Circle.norm_coe, mul_one, norm_eq_abs, abs_of_pos hr2]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hr2.ne')

/-- **The cone of angle `π` is not a space of curvature bounded above.** -/
theorem not_curvatureBoundedAbove : ¬CurvatureBoundedAbove HalfCone := by
  intro h
  obtain ⟨γ, h1, h2⟩ := exists_isShortestOn_vertex
  have h3 := eventually_contractibleSpace_ball_diff one_pos h1.isLocalGeodesicOn
    (not_isExtendibleBeyond one_pos h2)
  obtain ⟨r, hr, hr'⟩ := (h3.and self_mem_nhdsWithin).exists
  rw [h2] at hr
  exact not_contractibleSpace_ball_diff hr' hr

end HalfCone

end TopComb.NormalBalls
