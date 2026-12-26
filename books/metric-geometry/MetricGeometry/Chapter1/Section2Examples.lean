module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TopComb.Discontinuity.AngularSphere
public import TopComb.MetricConvergence.ScaledSpace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import MetricGeometry.Chapter1.Section1Metrics
import MetricGeometry.Chapter2.Section3CircleMetric

/-!
# Chapter 1, Section 2: first examples of metric spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 1.2, pp. 3–4 and 7.

* The direct product of two metric spaces is `WithLp 2 (X × Y)`, the coordinate space `ℝⁿ` is
  `EuclideanSpace ℝ (Fin n)`.
* The space `X` dilated by `c` is `TopComb.MetricConvergence.ScaledSpace c X`.
* The unit sphere with the angular metric is `TopComb.Discontinuity.AngSphere E`.
-/

@[expose] public section

open Set TopComb.Discontinuity TopComb.MetricConvergence
open scoped ENNReal Real

namespace MetricGeometry

/-! ### Metrics on arbitrary sets and on the line -/

/-- **Example 1.2.1** (p. 3): on each set, `|xy| = 0` for `x = y` and `|xy| = 1` for `x ≠ y` defines
a metric. -/
theorem example_1_2_1 (X : Type*) :
    ∃ m : MetricSpace X, ∀ x y, (x = y → m.dist x y = 0) ∧ (x ≠ y → m.dist x y = 1) := by
  classical
  refine ⟨{ dist := fun x y => if x = y then 0 else 1
            dist_self := fun x => ite_eq_left rfl
            dist_comm := fun x y => by simp only [eq_comm]
            dist_triangle := fun x y z => ?_
            eq_of_dist_eq_zero := fun {x y} h => by by_contra hne; simp [hne] at h },
    fun x y => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩
  by_cases h1 : x = y
  · subst h1; simp
  · by_cases h2 : x = z
    · subst h2; simp only [ite_true]; positivity
    · simp only [h1, h2, ite_false]
      exact le_add_of_nonneg_right (by positivity)

/-- **Example 1.2.2** (p. 3): the distance on the real line is `|x - y|`. -/
theorem example_1_2_2 (x y : ℝ) : dist x y = |x - y| := rfl

/-- **Example 1.2.2** (p. 3), another metric on the line: `d(x, y) = log (1 + |x - y|)` is a
metric on `ℝ`. -/
theorem example_1_2_2_log : ∃ m : MetricSpace ℝ, ∀ x y, m.dist x y = Real.log (1 + |x - y|) := by
  refine ⟨{ dist := fun x y => Real.log (1 + |x - y|)
            dist_self := fun x => by simp
            dist_comm := fun x y => by simp only [abs_sub_comm]
            dist_triangle := fun x y z => ?_
            eq_of_dist_eq_zero := fun {x y} h => ?_ }, fun _ _ => rfl⟩
  · rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_sub_le x y z, abs_nonneg (x - y), abs_nonneg (y - z),
      mul_nonneg (abs_nonneg (x - y)) (abs_nonneg (y - z))]
  · by_contra hne
    have := Real.log_pos (show 1 < 1 + |x - y| by linarith [abs_pos.2 (sub_ne_zero.2 hne)])
    exact this.ne' h

/-- **Example 1.2.2** (p. 3): the function `log |x - y|` itself is not a metric on `ℝ`, because it
vanishes for `|x - y| = 1`. -/
theorem example_1_2_2_not_metric : ¬∃ m : MetricSpace ℝ, ∀ x y, m.dist x y = Real.log |x - y| := by
  rintro ⟨m, h⟩
  have h1 := h 1 0
  rw [sub_zero, abs_one, Real.log_one] at h1
  exact one_ne_zero (@eq_of_dist_eq_zero ℝ m 1 0 h1)

/-! ### Products and coordinate spaces -/

/-- **Example 1.2.3** (p. 3): the distance of the Euclidean plane. -/
theorem example_1_2_3 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- **Example 1.2.4** (p. 3), direct products: on the product of two metric spaces, with distances
in `[0, ∞]`, the function `√(|x₁x₂|² + |y₁y₂|²)` is a metric; it is the distance of
`WithLp 2 (X × Y)`. -/
theorem example_1_2_4 (X Y : Type*) [EMetricSpace X] [EMetricSpace Y] :
    ∃ m : EMetricSpace (X × Y), ∀ p q,
      m.edist p q = (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ) := by
  refine ⟨.induced (WithLp.toLp 2) (WithLp.toLp_injective 2) inferInstance, fun p q => ?_⟩
  change edist (WithLp.toLp 2 p) (WithLp.toLp 2 q) = _
  rw [WithLp.prod_edist_eq_add (by simp)]
  simp

/-- **Example 1.2.4** (p. 3) for finite metrics. -/
theorem example_1_2_4_finite {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : WithLp 2 (X × Y)) : dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by simp), Real.sqrt_eq_rpow]
  simp

/-- **Example 1.2.4** (p. 3): in particular `ℝ × ℝ = ℝ²`. -/
theorem example_1_2_4_plane : Nonempty (WithLp 2 (ℝ × ℝ) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨⟨fun p => !₂[p.fst, p.snd], fun x => WithLp.toLp 2 (x 0, x 1), fun p => rfl, fun x => by
    ext i; fin_cases i <;> rfl⟩, Isometry.of_dist_eq fun p q => by
      rw [example_1_2_3, example_1_2_4_finite]
      simp [Real.dist_eq, sq_abs]⟩⟩

/-- **Exercise 1.2.5** (p. 3): the triangle inequality for direct products. -/
theorem exercise_1_2_5 {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] (p q r : X × Y) :
    (edist p.1 r.1 ^ 2 + edist p.2 r.2 ^ 2) ^ (1 / 2 : ℝ) ≤
      (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) ^ (1 / 2 : ℝ) +
        (edist q.1 r.1 ^ 2 + edist q.2 r.2 ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨m, hm⟩ := example_1_2_4 X Y
  rw [← hm, ← hm, ← hm]
  exact m.edist_triangle p q r

/-- **Example 1.2.6** (p. 3): the standard Euclidean distance on `ℝⁿ`. -/
theorem example_1_2_6 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = √(∑ i, (x i - y i) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

/-- **Example 1.2.6** (p. 3): `ℝⁿ` is the `n`-fold direct product of lines: `ℝⁿ⁺¹` is isometric to
the direct product of `ℝⁿ` and `ℝ`. -/
theorem example_1_2_6_product (n : ℕ) :
    Nonempty (EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  refine ⟨⟨⟨fun x => WithLp.toLp 2 (WithLp.toLp 2 fun i => x i.castSucc, x (Fin.last n)),
    fun p => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) p.fst p.snd), fun x => ?_, fun p => ?_⟩,
    Isometry.of_dist_eq fun x y => ?_⟩⟩
  · ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · ext i; simp
    · simp
  · rw [example_1_2_4_finite, example_1_2_6, example_1_2_6, Real.sq_sqrt (by positivity),
      Fin.sum_univ_castSucc]
    simp [Real.dist_eq, sq_abs]

/-- **Example 1.2.7** (p. 4), dilated spaces: for `c > 0` the function `c d_X` is a metric on `X`.
-/
theorem example_1_2_7 (X : Type*) [d : EMetricSpace X] {c : ℝ} (hc : 0 < c) :
    ∃ m : EMetricSpace X, ∀ x y, m.edist x y = ENNReal.ofReal c * d.edist x y := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  refine exists_eMetricSpace (fun x y => ENNReal.ofReal c * edist x y) (fun x y => ?_)
    (fun x y => by rw [edist_comm]) fun x y z => ?_
  · rw [mul_eq_zero, or_iff_right h0, edist_eq_zero]
  · rw [← mul_add]
    gcongr
    exact edist_triangle x y z

/-- **Example 1.2.7** (p. 4): the space `ScaledSpace c X` of the library, for finite metrics. -/
theorem example_1_2_7_scaledSpace {X : Type*} [MetricSpace X] {c : ℝ} (hc : 0 < c) (x y : X) :
    dist (toScaled c x) (toScaled c y) = c * dist x y := by
  rw [dist_toScaled, abs_of_pos hc]

/-- **Example 1.2.8** (p. 4), subspaces: the distance of two points of a subset is their distance in
the space. -/
theorem example_1_2_8 {X : Type*} [EMetricSpace X] {Y : Set X} (x y : Y) :
    edist x y = edist (x : X) y := rfl

/-! ### The circle and the spheres -/

/-- The point `(cos t, sin t)` of the unit circle, with the angular metric. -/
noncomputable def circlePoint (t : ℝ) : AngSphere (EuclideanSpace ℝ (Fin 2)) :=
  .ofSphere ⟨!₂[Real.cos t, Real.sin t], by simp [EuclideanSpace.norm_eq]⟩

theorem coe_circlePoint (t : ℝ) :
    (circlePoint t : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos t, Real.sin t] := rfl

/-- **Example 1.2.9** (p. 4): the circle with the length of the shorter arc as distance. Each point
of the circle is `(cos t, sin t)` for some `t`, and for `|s - t| ≤ π` the points with parameters `s`
and `t` have distance `|s - t|`. -/
theorem example_1_2_9 : Function.Surjective circlePoint ∧
    ∀ s t : ℝ, |s - t| ≤ π → dist (circlePoint s) (circlePoint t) = |s - t| := by
  refine ⟨fun p => ?_, fun s t h => exercise_2_3_6_param h⟩
  have hp : (p : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have h : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let z : ℂ := ⟨(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one, ← hp]
    ring
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  refine ⟨z.arg, Subtype.ext ?_⟩
  change (!₂[Real.cos z.arg, Real.sin z.arg] : EuclideanSpace ℝ (Fin 2)) = p
  rw [Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one]
  ext i
  fin_cases i <;> rfl

/-- **Example 1.2.9** (p. 4): opposite points of the circle have distance `π`. -/
theorem example_1_2_9_opposite (p : AngSphere (EuclideanSpace ℝ (Fin 2))) : dist p (-p) = π := by
  rw [AngSphere.dist_neg_right, dist_self, sub_zero]

/-- **Example 1.2.9** (p. 4): adjacent vertices of a regular `n`-gon have distance `2π / n`. -/
theorem example_1_2_9_polygon {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    dist (circlePoint (2 * π * k / n)) (circlePoint (2 * π * (k + 1 : ℕ) / n)) = 2 * π / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : |2 * π * k / n - 2 * π * (k + 1 : ℕ) / n| = 2 * π / n := by
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg]
    · push_cast; ring
    · push_cast
      refine div_nonneg ?_ (by linarith)
      nlinarith [Real.pi_pos]
  rw [example_1_2_9.2 _ _ (h.trans_le ?_), h]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- **Exercise 1.2.10** (a) (p. 4): an arc of length at most `π` of the circle, with the arc length
metric, is isometric to a segment of the line. -/
theorem exercise_1_2_10_a {a b : ℝ} (h : b - a ≤ π) :
    ∃ e : Icc a b ≃ᵢ circlePoint '' Icc a b,
      ∀ t : Icc a b, (e t : AngSphere _) = circlePoint t := by
  have hi : Isometry fun t : Icc a b => circlePoint t := Isometry.of_dist_eq fun s t => by
    rw [example_1_2_9.2 s t (abs_le.2 ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩)]
    rfl
  refine ⟨⟨Equiv.ofBijective (fun t => ⟨circlePoint t, mem_image_of_mem _ t.2⟩) ⟨fun s t hst => ?_,
    ?_⟩, fun s t => hi s t⟩, fun t => rfl⟩
  · exact hi.injective (congrArg Subtype.val hst)
  · rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- **Exercise 1.2.10** (b) (p. 4): the circle with the arc length metric is not isometric to a
subset of the plane. Two opposite points have two different midpoints on the circle; the proof
shows that no inner product space contains the circle. -/
theorem exercise_1_2_10_b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬∃ f : AngSphere (EuclideanSpace ℝ (Fin 2)) → E, Isometry f := by
  rintro ⟨f, hf⟩
  have hπ := Real.pi_pos
  have hd {s t : ℝ} (h : |s - t| ≤ π) : dist (f (circlePoint s)) (f (circlePoint t)) = |s - t| := by
    rw [hf.dist_eq, example_1_2_9.2 s t h]
  have key (t : ℝ) (ht : |t| = π / 2) (h : dist (f (circlePoint t)) (f (circlePoint π)) = π / 2) :
      f (circlePoint t) = midpoint ℝ (f (circlePoint 0)) (f (circlePoint π)) := by
    have h0 : dist (f (circlePoint 0)) (f (circlePoint π)) = π := by
      rw [hd (by simp [abs_of_pos hπ]), zero_sub, abs_neg, abs_of_pos hπ]
    refine eq_midpoint_of_dist_eq_half ?_ ?_
    · rw [hd (by rw [zero_sub, abs_neg, ht]; linarith), zero_sub, abs_neg, ht, h0]
    · rw [h, h0]
  have h2 : dist (circlePoint (-(π / 2))) (circlePoint π) = π / 2 := by
    have : circlePoint π = circlePoint (-π) := Subtype.ext (by
      change (!₂[Real.cos π, Real.sin π] : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (-π), Real.sin (-π)]
      simp)
    have h3 : |-(π / 2) - -π| = π / 2 := by
      rw [show -(π / 2) - -π = π / 2 by ring, abs_of_pos (by linarith)]
    rw [this, example_1_2_9.2 _ _ (by rw [h3]; linarith), h3]
  have h1 : |π / 2 - π| = π / 2 := by
    rw [show π / 2 - π = -(π / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  have h4 := (key (π / 2) (abs_of_pos (by linarith)) (by rw [hd (by rw [h1]; linarith), h1])).trans
    (key (-(π / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]) (by rw [hf.dist_eq, h2])).symm
  have h5 := hd (s := π / 2) (t := -(π / 2)) (by
    rw [show π / 2 - -(π / 2) = π by ring, abs_of_pos hπ])
  rw [h4, dist_self, show π / 2 - -(π / 2) = π by ring, abs_of_pos hπ] at h5
  exact hπ.ne h5

/-- **Example 1.2.25** (p. 7): the angular metric on the sphere `Sⁿ`, with its two formulas
`arccos ⟨x, y⟩` and `2 arcsin (|x - y| / 2)`. The circle of Example 1.2.9 is the case `n = 1`. -/
theorem example_1_2_25 (n : ℕ) (x y : AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    dist x y = Real.arccos (inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) y) ∧
      dist x y =
        2 * Real.arcsin (‖(x : EuclideanSpace ℝ (Fin (n + 1))) - y‖ / 2) := by
  refine ⟨AngSphere.dist_eq_arccos x y, ?_⟩
  have h := AngSphere.chord_eq_two_mul_sin (AngSphere.toSphere x) (AngSphere.toSphere y)
  have h' : ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - y‖ = 2 * Real.sin (dist x y / 2) := by
    rw [← dist_eq_norm]
    exact h
  rw [h', mul_div_cancel_left₀ _ two_ne_zero, Real.arcsin_sin (by
    linarith [dist_nonneg (x := x) (y := y), Real.pi_pos]) (by linarith [AngSphere.dist_le_pi x y])]
  ring

end MetricGeometry
