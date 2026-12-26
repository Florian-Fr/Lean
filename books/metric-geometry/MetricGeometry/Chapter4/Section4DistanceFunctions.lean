module

public import TopComb.MetricAngles.Overview

/-!
# Chapter 4, Section 4: analysis of distance functions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 119–121: 4.4.1–4.4.8.

`IsConvexRel F s g` and `IsConcaveRel F s g` say that `g` is `F`-convex and `F`-concave on the set
`s` of real numbers. The class `E` of the functions `√((t + c)² + h²)` is `euclideanDistances`. For
a real number `κ` the class `modelDistances κ` consists of the distance functions along lines in the
plane of curvature `κ`, and `modelDistances 0 = euclideanDistances`. The functions on `ℝ` of the
book are the case `s = univ`; here `s` is an interval, open where this is stated. A one-dimensional
distance function is `t ↦ d(p, γ t)` for a shortest path `γ` with unit speed.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricAngles
open scoped Topology

namespace MetricGeometry

variable {s : Set ℝ} {g : ℝ → ℝ}

/-- **Exercise 4.4.1** (p. 120): the distance function along a shortest path is nonexpanding. -/
theorem exercise_4_4_1 {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} (hγ : IsShortestOn γ s) (p : X)
    :
    ∀ x ∈ s, ∀ y ∈ s, |dist p (γ x) - dist p (γ y)| ≤ |x - y| := fun x hx y hy => by
  rw [← hγ x hx y hy, dist_comm p, dist_comm p]
  exact abs_dist_sub_le _ _ _

/-- The distance functions along lines with unit speed in Euclidean spaces belong to the class `E`
(p. 120), and in the plane they are all functions of this class. -/
theorem euclideanDistances_eq_range : euclideanDistances =
    {f | ∃ p a u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ f = fun t : ℝ => dist p (a + t • u)} := by
  ext f
  refine ⟨?_, fun ⟨p, a, u, hu, hf⟩ => hf ▸ dist_line_mem_euclideanDistances p a u hu⟩
  rintro ⟨c, h, rfl⟩
  refine ⟨!₂[-c, h], 0, !₂[1, 0], by simp [EuclideanSpace.norm_eq], funext fun t => ?_⟩
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, zero_add, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

/-- **Definition 4.4.2** (p. 120): `g` is `F`-convex if `g ≤ f` between two points at which `g`
agrees with a function `f` of the class `F`. -/
theorem definition_4_4_2_convex {F : Set (ℝ → ℝ)} : IsConvexRel F s g ↔
    ∀ f ∈ F, ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x = g x → f y = g y → ∀ z ∈ Icc x y, g z ≤ f z := .rfl

/-- **Definition 4.4.2** (p. 120): `g` is `F`-concave if `f ≤ g` between two points at which `g`
agrees with a function `f` of the class `F`. -/
theorem definition_4_4_2_concave {F : Set (ℝ → ℝ)} : IsConcaveRel F s g ↔
    ∀ f ∈ F, ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x = g x → f y = g y → ∀ z ∈ Icc x y, f z ≤ g z := .rfl

/-- **Example 4.4.3** (p. 120): for the class of the linear functions `a t + b` these are the convex
and the concave functions. -/
theorem example_4_4_3 (hs : Convex ℝ s) :
    (IsConvexRel {f | ∃ a b, f = fun t => a * t + b} s g ↔ ConvexOn ℝ s g) ∧
      (IsConcaveRel {f | ∃ a b, f = fun t => a * t + b} s g ↔ ConcaveOn ℝ s g) :=
  ⟨isConvexRel_affine_iff hs, isConcaveRel_affine_iff hs⟩

/-- **Example 4.4.4** (p. 120): a function on an open interval is convex relative to the class of
the functions `λ t² + a t + b` if and only if each point of its graph is touched from below by the
graph of a function of this class. -/
theorem example_4_4_4 (hs : Convex ℝ s) (hso : IsOpen s) (l : ℝ) :
    IsConvexRel {f | ∃ a b, f = fun t => l * t ^ 2 + a * t + b} s g ↔
      ∀ x ∈ s, ∃ a b, l * x ^ 2 + a * x + b = g x ∧ ∀ t ∈ s, l * t ^ 2 + a * t + b ≤ g t := by
  refine (isConvexRel_parabola_iff_support hs hso l).trans (forall₂_congr fun x _ => ?_)
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨_, ⟨a, b, rfl⟩, h⟩

/-- **Example 4.4.4** (p. 120), the condition with second derivatives: a function on an open
interval with second derivative `g''` is convex relative to the class of the functions
`λ t² + a t + b` if and only if `g'' ≥ 2 λ`. -/
theorem example_4_4_4_second_deriv (hs : Convex ℝ s) (hso : IsOpen s) (l : ℝ) {g' g'' : ℝ → ℝ}
    (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConvexRel {f | ∃ a b, f = fun t => l * t ^ 2 + a * t + b} s g ↔ ∀ t ∈ s, 2 * l ≤ g'' t :=
  isConvexRel_parabola_iff_second_deriv hs hso l h₁ h₂

section Spaces

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]

/-- **Distance functions in spaces of nonpositive curvature** (p. 120), for all triangles: a space
with strictly intrinsic metric is a CAT(0) space if and only if all distance functions along
shortest paths are `E`-convex. -/
theorem isCATSpace_zero_iff_E_convex : IsCATSpace 0 X ↔
    ∀ (p : X) (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      IsConvexRel euclideanDistances (Icc 0 a) fun t => dist p (γ t) := by
  simp only [isCATSpace_iff_isConvexRel, modelDistances_zero, sqrt_zero, zero_mul,
    show (0 : ℝ) < 2 * π by positivity, true_imp_iff]

/-- **Distance functions in spaces of nonnegative curvature** (p. 120), for all triangles: a space
with strictly intrinsic metric satisfies the comparison with `κ = 0` for all triangles if and only
if all distance functions along shortest paths are `E`-concave. -/
theorem isCBBSpace_zero_iff_E_concave : IsCBBSpace 0 X ↔
    ∀ (p : X) (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      IsConcaveRel euclideanDistances (Icc 0 a) fun t => dist p (γ t) := by
  simp only [isCBBSpace_iff_isConcaveRel, modelDistances_zero, sqrt_zero, zero_mul,
    show (0 : ℝ) < 2 * π by positivity, true_imp_iff]

/-- **Remark 4.4.5** (p. 120), curvature bounded above by `κ`: this is the condition that each point
has a neighbourhood `U` such that the distance functions of points of `U` along shortest paths in
`U` are convex relative to the distance functions along lines in the plane of curvature `κ`. -/
theorem remark_4_4_5_convex {κ : ℝ} : CurvatureLE κ X ↔
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      MapsTo γ (Icc 0 a) U → √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConvexRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) := curvatureLE_iff_isConvexRel

/-- **Remark 4.4.5** (p. 120), curvature bounded below by `κ`: this is the condition that each point
has a neighbourhood `U` such that the distance functions of points of `U` along shortest paths in
`U` are concave relative to the distance functions along lines in the plane of curvature `κ`. -/
theorem remark_4_4_5_concave {κ : ℝ} : CurvatureGE κ X ↔
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      MapsTo γ (Icc 0 a) U → √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConcaveRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) :=
        curvatureGE_iff_isConcaveRel

end Spaces

section Classes

variable (hs : Convex ℝ s) (hg : ∀ t ∈ s, 0 ≤ g t) (hL : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ |x - y|)
include hs hg hL

/-- **Exercise 4.4.6** (p. 121), convex functions: a positive nonexpanding function on an open
interval is `E`-convex if and only if at each point there is a function `f ≤ g` of the class `E`
that agrees with `g` at the point. -/
theorem exercise_4_4_6_convex (hso : IsOpen s) (hpos : ∀ t ∈ s, 0 < g t) :
    IsConvexRel euclideanDistances s g ↔
      ∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, f t ≤ g t :=
  isConvexRel_euclidean_iff_support hs hg hL hso hpos

/-- **Exercise 4.4.6** (p. 121), convex functions with zeros: for a nonnegative nonexpanding
function on an open interval such functions `f` exist if and only if `g` is `E`-convex and
`|x - y| ≤ g x + g y` for all `x`, `y`. The last inequality holds for distance functions along
shortest paths. -/
theorem exercise_4_4_6_convex_nonneg (hso : IsOpen s) :
    (∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, f t ≤ g t) ↔
      IsConvexRel euclideanDistances s g ∧ ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ g x + g y :=
  support_euclidean_iff hs hg hL hso

/-- **Exercise 4.4.6** (p. 121), concave functions: a nonnegative nonexpanding function on an open
interval is `E`-concave if and only if at each point there is a function `f ≥ g` of the class `E`
that agrees with `g` at the point. -/
theorem exercise_4_4_6_concave (hso : IsOpen s) : IsConcaveRel euclideanDistances s g ↔
    ∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, g t ≤ f t :=
  isConcaveRel_euclidean_iff_support hs hg hL hso

/-- **After Exercise 4.4.6** (p. 121): nonnegative nonexpanding `E`-convex functions are convex. -/
theorem convexOn_of_E_convex (h : IsConvexRel euclideanDistances s g) : ConvexOn ℝ s g :=
  h.convexOn_euclidean hs hg hL

omit hg in
/-- **Exercise 4.4.7** (p. 121), convex functions: a positive nonexpanding function on an open
interval with second derivative is `E`-convex if and only if `g'' ≥ (1 - g'²) / g`. -/
theorem exercise_4_4_7_convex (hso : IsOpen s) {g' g'' : ℝ → ℝ} (hpos : ∀ t ∈ s, 0 < g t)
    (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConvexRel euclideanDistances s g ↔ ∀ t ∈ s, (1 - g' t ^ 2) / g t ≤ g'' t :=
  isConvexRel_euclidean_iff_second_deriv hs hL hso hpos h₁ h₂

omit hg in
/-- **Exercise 4.4.7** (p. 121), concave functions: a positive nonexpanding function on an open
interval with second derivative is `E`-concave if and only if `g'' ≤ (1 - g'²) / g`. -/
theorem exercise_4_4_7_concave (hso : IsOpen s) {g' g'' : ℝ → ℝ} (hpos : ∀ t ∈ s, 0 < g t)
    (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConcaveRel euclideanDistances s g ↔ ∀ t ∈ s, g'' t ≤ (1 - g' t ^ 2) / g t :=
  isConcaveRel_euclidean_iff_second_deriv hs hL hso hpos h₁ h₂

/-- **Exercise 4.4.8** (p. 121), convex functions: a nonnegative nonexpanding `E`-convex function on
an open interval is continuous, it has one-sided derivatives, the left one being at most the right
one, it is differentiable with countably many exceptions, and its derivative is continuous where it
exists. -/
theorem exercise_4_4_8_convex (hso : IsOpen s) (h : IsConvexRel euclideanDistances s g) :
    ContinuousOn g s ∧
      (∀ t ∈ s, ∃ a b, a ≤ b ∧ HasDerivWithinAt g a (Iic t) t ∧ HasDerivWithinAt g b (Ici t) t) ∧
        {t ∈ s | ¬ DifferentiableAt ℝ g t}.Countable ∧
          ContinuousOn (deriv g) {t ∈ s | DifferentiableAt ℝ g t} := by
  have hc := h.convexOn_euclidean hs hg hL
  have hi := hso.interior_eq
  refine ⟨continuousOn_of_abs_sub_le hL, fun t ht => exists_oneSided_deriv hc (by rwa [hi]), ?_, ?_⟩
  · simpa only [hi] using countable_not_differentiableAt hc
  · simpa only [hi] using continuousOn_deriv hc

/-- **Exercise 4.4.8** (p. 121), concave functions: a nonnegative nonexpanding `E`-concave function
on an open interval is continuous. At the points where it is positive it has one-sided derivatives,
the left one being at least the right one, it is differentiable with countably many exceptions, and
its derivative is continuous where it exists. -/
theorem exercise_4_4_8_concave (hso : IsOpen s) (h : IsConcaveRel euclideanDistances s g) :
    ContinuousOn g s ∧
      (∀ t ∈ s, 0 < g t →
        ∃ a b, b ≤ a ∧ HasDerivWithinAt g a (Iic t) t ∧ HasDerivWithinAt g b (Ici t) t) ∧
        {t ∈ s | 0 < g t ∧ ¬ DifferentiableAt ℝ g t}.Countable ∧
          ContinuousOn (deriv g) {t ∈ s | 0 < g t ∧ DifferentiableAt ℝ g t} :=
  ⟨continuousOn_of_abs_sub_le hL, fun _ ht h0 => h.exists_oneSided_deriv hs hg hL hso ht h0.ne',
    (h.countable_not_differentiableAt hs hg hL hso).mono
      (ofPred_subset_ofPred.2 fun _ ht => ⟨ht.1, ht.2.1.ne', ht.2.2⟩),
    (h.continuousOn_deriv hs hg hL hso).mono
      (ofPred_subset_ofPred.2 fun _ ht => ⟨ht.1, ht.2.1.ne', ht.2.2⟩)⟩

end Classes

/-- **Exercise 4.4.6** (p. 121) for the function `0`: it is nonnegative, nonexpanding and
`E`-convex, and no function of the class `E` is at most `0`. -/
theorem exercise_4_4_6_counterexample : IsConvexRel euclideanDistances univ (fun _ => 0) ∧
    ¬ ∃ f ∈ euclideanDistances, ∀ t, f t ≤ 0 := not_support_zero

/-- **Exercise 4.4.8 (2)** (p. 121) at a zero of the function: `|t|` is `E`-concave, and its left
derivative `-1` at `0` is less than its right derivative `1`. -/
theorem exercise_4_4_8_counterexample :
    IsConcaveRel euclideanDistances univ (fun t : ℝ => |t|) ∧
      HasDerivWithinAt (fun t : ℝ => |t|) (-1) (Iic 0) 0 ∧
        HasDerivWithinAt (fun t : ℝ => |t|) 1 (Ici 0) 0 := isConcaveRel_abs

end MetricGeometry
