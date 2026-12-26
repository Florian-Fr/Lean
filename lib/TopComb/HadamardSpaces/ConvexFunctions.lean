module

public import TopComb.HadamardSpaces.LocalConvexity
public import TopComb.LengthSpaces.Hadamard
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
import TauCeti.Analysis.Convex.Midpoint
import Mathlib.Tactic.Ring

/-!
# Convex functions on metric spaces

A real function `f` on a metric space is `m`-convex if along every geodesic segment `γ` from `x` to
`y`, parametrized on `[0, 1]`,
`f (γ t) ≤ (1 - t) f x + t f y - (m / 2) t (1 - t) d(x, y)²`.
This is TauCeti's `ConvexAlongGeodesics m` for real functions; `IsGeodConvexFun m f` abbreviates it.
For `m = 0` these are the convex functions. For smooth functions on the line it means `f'' ≥ m`.

* `isGeodConvexFun_iff_convexOn`: `f` is `m`-convex if and only if `t ↦ f (γ t) - (m / 2) c² t²` is
  convex for every local geodesic `γ` of constant speed `c` on an interval.
* `isGeodConvexFun_iff_midpoint`: in a geodesic space, an upper semicontinuous function is
  `m`-convex if and only if `f z ≤ (f x + f y) / 2 - (m / 8) d(x, y)²` for every midpoint `z` of
  `x` and `y`.
* `IsGeodConvexFun.isGeodConvex_le`, `IsGeodConvexFun.isGeodConvex_isMinOn`: sublevel sets and the
  set of minimum points of a convex function are convex.
* `IsGeodConvexFun.existsUnique_isMinOn`: a lower semicontinuous `m`-convex function with `m > 0`
  that is bounded below on a complete geodesic space has a unique minimum point, and every
  minimizing sequence converges to it (`IsGeodConvexFun.tendsto_of_isMinOn`).

Compare Section 9.2.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001); a
`λ`-convex function in that book is `2λ`-convex here.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.HadamardSpaces

/-! ### Geodesics of constant speed -/

section Geodesics

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {c : ℝ} {s t : Set ℝ}

/-- A curve `γ` is a **geodesic of constant speed** `c` on `s`: every point of `s` has a
neighbourhood in `s` on which `d(γ u, γ v) = c |u - v|`. For `c = 0` it is locally constant. -/
def IsConstSpeedGeodesicOn (c : ℝ) (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ ε > 0, ∀ u ∈ s ∩ Ioo (t - ε) (t + ε), ∀ v ∈ s ∩ Ioo (t - ε) (t + ε),
    dist (γ u) (γ v) = c * |u - v|

theorem IsConstSpeedGeodesicOn.mono (h : IsConstSpeedGeodesicOn c γ t) (hst : s ⊆ t) :
    IsConstSpeedGeodesicOn c γ s := fun u hu => by
  obtain ⟨ε, hε, h'⟩ := h u (hst hu)
  exact ⟨ε, hε, fun a ha b hb => h' a ⟨hst ha.1, ha.2⟩ b ⟨hst hb.1, hb.2⟩⟩

/-- The geodesics of speed `1` are the geodesics parametrized by arc length. -/
theorem isConstSpeedGeodesicOn_one : IsConstSpeedGeodesicOn 1 γ s ↔ IsLocalGeodesicOn γ s := by
  simp only [IsConstSpeedGeodesicOn, IsLocalGeodesicOn, IsShortestOn, Real.ball_eq_Ioo, one_mul]

/-- A curve with `d(γ u, γ v) = c |u - v|` on `s` is a geodesic of constant speed. -/
theorem isConstSpeedGeodesicOn_of_dist_eq (h : ∀ u ∈ s, ∀ v ∈ s, dist (γ u) (γ v) = c * |u - v|) :
    IsConstSpeedGeodesicOn c γ s := fun _ _ => ⟨1, one_pos, fun u hu v hv => h u hu.1 v hv.1⟩

/-- A constant curve is a geodesic of speed `0`. -/
theorem isConstSpeedGeodesicOn_const (p : X) (s : Set ℝ) :
    IsConstSpeedGeodesicOn 0 (fun _ => p) s :=
  isConstSpeedGeodesicOn_of_dist_eq fun _ _ _ _ => by rw [dist_self, zero_mul]

/-- A geodesic segment is a geodesic of constant speed on `[0, 1]`. -/
theorem _root_.TauCeti.IsGeodesicSegment.isConstSpeedGeodesicOn {x y : X}
    (h : IsGeodesicSegment γ x y) : IsConstSpeedGeodesicOn (dist x y) γ (Icc 0 1) :=
  isConstSpeedGeodesicOn_of_dist_eq fun u hu v hv => by rw [h.dist_eq u hu v hv, mul_comm]

/-- An isometry maps geodesics of constant speed to geodesics of the same speed. -/
theorem IsConstSpeedGeodesicOn.comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (h : IsConstSpeedGeodesicOn c γ s) (hf : Isometry f) :
    IsConstSpeedGeodesicOn c (fun t => f (γ t)) s := fun t ht => by
  obtain ⟨ε, hε, h'⟩ := h t ht
  exact ⟨ε, hε, fun u hu v hv => (hf.dist_eq _ _).trans (h' u hu v hv)⟩

/-- A piece of a curve on which `d(γ u, γ v) = c |u - v|` is a geodesic segment after an affine
change of the parameter. -/
theorem isGeodesicSegment_of_dist_eq (hs : s.OrdConnected)
    (h : ∀ u ∈ s, ∀ v ∈ s, dist (γ u) (γ v) = c * |u - v|) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    IsGeodesicSegment (fun r => γ (a + r * (b - a))) (γ a) (γ b) where
  source := by simp
  target := by simp
  dist_eq u hu v hv := by
    have hm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : a + r * (b - a) ∈ s := by
      have := hs.convex ha hb (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
      rwa [smul_eq_mul, smul_eq_mul, show (1 - r) * a + r * b = a + r * (b - a) by ring] at this
    rw [h _ (hm hu) _ (hm hv), h a ha b hb, abs_sub_comm a b,
      show a + u * (b - a) - (a + v * (b - a)) = (u - v) * (b - a) by ring, abs_mul]
    ring

end Geodesics

/-! ### Convex functions -/

section Convex

variable {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} {m m' : ℝ}

/-- The real function `f` is **`m`-convex** along geodesics: `f (γ t)` is at most
`(1 - t) f x + t f y - (m / 2) t (1 - t) d(x, y)²` for every geodesic segment `γ` from `x` to `y`.
This is TauCeti's notion for functions with values in the extended real numbers. -/
abbrev IsGeodConvexFun (m : ℝ) (f : X → ℝ) : Prop :=
  ConvexAlongGeodesics m fun x => (f x : EReal)

/-- The definition of `m`-convex functions in terms of real numbers. -/
theorem isGeodConvexFun_iff : IsGeodConvexFun m f ↔ ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄,
    IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) ≤ (1 - t) * f x + t * f y - m / 2 * t * (1 - t) * dist x y ^ 2 := by
  rw [IsGeodConvexFun, convexAlongGeodesics_def]
  refine ⟨fun h x y γ hγ t ht => ?_, fun h x y _ _ γ hγ => hγ.convexAlong_iff.2 fun t ht => ?_⟩
  · exact_mod_cast hγ.convexAlong_iff.1
      (h (EReal.coe_ne_top _) (EReal.coe_ne_top _) hγ) t ht
  · exact_mod_cast h hγ t ht

/-- A function is convex if and only if it is convex along every geodesic segment. -/
theorem isGeodConvexFun_zero_iff : IsGeodConvexFun 0 f ↔ ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄,
    IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f x + t * f y := by
  simp only [isGeodConvexFun_iff, zero_div, zero_mul, sub_zero]

/-- **Convexity along all geodesics.** A function `f` is `m`-convex if and only if for every
geodesic `γ` of constant speed `c` on an interval `s` the function `t ↦ f (γ t) - (m / 2) c² t²` is
convex on `s`. The geodesic need not be a shortest path, and `f` need not be continuous. -/
theorem isGeodConvexFun_iff_convexOn : IsGeodConvexFun m f ↔ ∀ ⦃c : ℝ⦄ ⦃γ : ℝ → X⦄ ⦃s : Set ℝ⦄,
    s.OrdConnected → IsConstSpeedGeodesicOn c γ s →
      ConvexOn ℝ s fun t => f (γ t) - m / 2 * c ^ 2 * t ^ 2 := by
  rw [isGeodConvexFun_iff]
  refine ⟨fun h c γ s hs hγ => convexOn_of_locally hs fun t ht => ?_, fun h x y γ hγ t ht => ?_⟩
  · obtain ⟨ε, hε, hd⟩ := hγ t ht
    refine ⟨ε, hε, convexOn_of_forall_lt (hs.inter ordConnected_Ioo) fun u hu v hv _ r hr => ?_⟩
    have := h (isGeodesicSegment_of_dist_eq (hs.inter ordConnected_Ioo) hd hu hv) r hr
    rw [hd u hu v hv, mul_pow, sq_abs] at this
    linear_combination this
  · have := (h ordConnected_Icc hγ.isConstSpeedGeodesicOn).apply_add_mul_le
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ht
    simp only [zero_add, sub_zero, mul_one, hγ.source, hγ.target] at this
    linear_combination this

/-- A function is convex if and only if its composition with every geodesic of constant speed is a
convex function. -/
theorem isGeodConvexFun_zero_iff_convexOn : IsGeodConvexFun 0 f ↔ ∀ ⦃c : ℝ⦄ ⦃γ : ℝ → X⦄ ⦃s : Set ℝ⦄,
    s.OrdConnected → IsConstSpeedGeodesicOn c γ s → ConvexOn ℝ s fun t => f (γ t) := by
  simp only [isGeodConvexFun_iff_convexOn, zero_div, zero_mul, sub_zero]

/-- **Convexity along geodesics parametrized by arc length**: `f` is `m`-convex if and only if for
every geodesic `γ` parametrized by arc length on an interval `s` the function
`t ↦ f (γ t) - (m / 2) t²` is convex on `s`. -/
theorem isGeodConvexFun_iff_unitSpeed {X : Type*} [MetricSpace X] {f : X → ℝ} :
    IsGeodConvexFun m f ↔ ∀ ⦃γ : ℝ → X⦄ ⦃s : Set ℝ⦄, s.OrdConnected → IsLocalGeodesicOn γ s →
      ConvexOn ℝ s fun t => f (γ t) - m / 2 * t ^ 2 := by
  refine ⟨fun h γ s hs hγ => ?_, fun h => isGeodConvexFun_iff.2 fun x y γ hγ t ht => ?_⟩
  · simpa only [one_pow, mul_one] using
      isGeodConvexFun_iff_convexOn.1 h hs (isConstSpeedGeodesicOn_one.2 hγ)
  · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · obtain rfl := dist_eq_zero.1 h0.symm
      have h1 := hγ.dist_source_apply ht
      rw [dist_self, mul_zero] at h1
      rw [← dist_eq_zero.1 h1, dist_self]
      linarith
    · have h1 := (h ordConnected_Icc hγ.isShortestOn.isLocalGeodesicOn).apply_add_mul_le
        (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) ht
      simp only [zero_add, sub_zero, zero_div, mul_div_cancel_right₀ t h0.ne', div_self h0.ne',
        hγ.source, hγ.target] at h1
      linear_combination h1

/-- The inequality at a point `z` that is a midpoint of `x` and `y`. -/
theorem IsGeodConvexFun.le_of_midpoint {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {f : X → ℝ}
    (h : IsGeodConvexFun m f) {x y z : X} (h1 : dist x z = dist x y / 2)
    (h2 : dist z y = dist x y / 2) : f z ≤ (f x + f y) / 2 - m / 8 * dist x y ^ 2 := by
  obtain ⟨γ, hγ, t, ht, rfl⟩ :=
    exists_isGeodesicSegment_apply_eq (x := x) (y := y) (m := z) (by linarith)
  have hd : dist x y = 0 ∨ t = 1 / 2 := by
    rw [hγ.dist_source_apply ht] at h1
    have : dist x y * (t - 1 / 2) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).imp id fun h => by linarith
  rcases hd with hd | rfl
  · obtain rfl := dist_eq_zero.1 hd
    have : γ t = x := (dist_eq_zero.1 (by rw [h1, dist_self, zero_div])).symm
    rw [this, dist_self]
    linarith
  · have := isGeodConvexFun_iff.1 h hγ _ ht
    linarith

/-- **The midpoint criterion.** An upper semicontinuous function with
`f z ≤ (f x + f y) / 2 - (m / 8) d(x, y)²` for every midpoint `z` of `x` and `y` is `m`-convex. -/
theorem isGeodConvexFun_of_midpoint (hf : UpperSemicontinuous f)
    (h : ∀ x y z : X, dist x z = dist x y / 2 → dist z y = dist x y / 2 →
      f z ≤ (f x + f y) / 2 - m / 8 * dist x y ^ 2) : IsGeodConvexFun m f := by
  refine isGeodConvexFun_iff.2 fun x y γ hγ t ht => ?_
  have husc : UpperSemicontinuousOn
      (fun t => f (γ t) + -(m / 2 * dist x y ^ 2 * t ^ 2)) (Icc 0 1) :=
    ((hf.upperSemicontinuousOn univ).comp hγ.continuousOn (mapsTo_univ _ _)).add
      ((by fun_prop : Continuous fun t : ℝ =>
        -(m / 2 * dist x y ^ 2 * t ^ 2)).upperSemicontinuous.upperSemicontinuousOn _)
  have hc := convexOn_of_midpoint (convex_Icc 0 1) husc fun u hu v hv => by
    have := h _ _ _ (hγ.dist_apply_apply_midpoint hu hv) (hγ.dist_apply_midpoint_apply hu hv)
    rw [hγ.dist_eq u hu v hv, mul_pow, sq_abs] at this
    have e : midpoint ℝ u v = (u + v) / 2 := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
    rw [e] at this ⊢
    linear_combination this
  have := hc.apply_add_mul_le (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ht
  simp only [zero_add, sub_zero, mul_one, hγ.source, hγ.target] at this
  linear_combination this

/-- **The midpoint criterion** in a geodesic space: an upper semicontinuous function is `m`-convex
if and only if `f z ≤ (f x + f y) / 2 - (m / 8) d(x, y)²` for every midpoint `z` of `x` and `y`. -/
theorem isGeodConvexFun_iff_midpoint {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {f : X → ℝ}
    (hf : UpperSemicontinuous f) :
    IsGeodConvexFun m f ↔ ∀ x y z : X, dist x z = dist x y / 2 → dist z y = dist x y / 2 →
      f z ≤ (f x + f y) / 2 - m / 8 * dist x y ^ 2 :=
  ⟨fun h _ _ _ => h.le_of_midpoint, isGeodConvexFun_of_midpoint hf⟩

/-! ### Operations -/

theorem IsGeodConvexFun.add (hf : IsGeodConvexFun m f) (hg : IsGeodConvexFun m' g) :
    IsGeodConvexFun (m + m') fun x => f x + g x :=
  isGeodConvexFun_iff.2 fun x y γ hγ t ht => by
    linarith [isGeodConvexFun_iff.1 hf hγ t ht, isGeodConvexFun_iff.1 hg hγ t ht]

theorem IsGeodConvexFun.const_mul (hf : IsGeodConvexFun m f) {c : ℝ} (hc : 0 ≤ c) :
    IsGeodConvexFun (c * m) fun x => c * f x :=
  isGeodConvexFun_iff.2 fun x y γ hγ t ht => by
    linarith [mul_le_mul_of_nonneg_left (isGeodConvexFun_iff.1 hf hγ t ht) hc]

/-- A weighted sum of convex functions with weights `w i ≥ 0` is convex. -/
theorem IsGeodConvexFun.sum {ι : Type*} {s : Finset ι} {w : ι → ℝ} {F : ι → X → ℝ}
    (hF : ∀ i ∈ s, IsGeodConvexFun m (F i)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    IsGeodConvexFun ((∑ i ∈ s, w i) * m) fun x => ∑ i ∈ s, w i * F i x := by
  refine isGeodConvexFun_iff.2 fun x y γ hγ t ht => ?_
  refine (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (isGeodConvexFun_iff.1 (hF i hi) hγ t ht) (hw i hi)).trans_eq ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The supremum of a family of convex functions that is bounded at every point is convex. -/
theorem IsGeodConvexFun.ciSup {ι : Type*} [Nonempty ι] {F : ι → X → ℝ}
    (hF : ∀ i, IsGeodConvexFun m (F i)) (hb : ∀ x, BddAbove (range fun i => F i x)) :
    IsGeodConvexFun m fun x => ⨆ i, F i x :=
  isGeodConvexFun_iff.2 fun x y γ hγ t ht => ciSup_le fun i =>
    (isGeodConvexFun_iff.1 (hF i) hγ t ht).trans (by
      linarith [mul_le_mul_of_nonneg_left (le_ciSup (hb x) i) (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left (le_ciSup (hb y) i) ht.1])

/-- The composition of an `m`-convex function with an isometric embedding is `m`-convex. -/
theorem IsGeodConvexFun.comp_isometry {Y : Type*} [PseudoMetricSpace Y] (hf : IsGeodConvexFun m f)
    {i : Y → X} (hi : Isometry i) : IsGeodConvexFun m fun y => f (i y) :=
  isGeodConvexFun_iff.2 fun x y γ hγ t ht => by
    simpa only [hi.dist_eq, Function.comp_apply] using
      isGeodConvexFun_iff.1 hf (hγ.comp_isometry hi) t ht

end Convex

/-! ### Sublevel sets and minimum points -/

section Minima

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {f : X → ℝ} {m : ℝ}

/-- **Sublevel sets of convex functions are convex.** -/
theorem IsGeodConvexFun.isGeodConvex_le (h : IsGeodConvexFun 0 f) (a : ℝ) :
    IsGeodConvex {x | f x ≤ a} := by
  intro x hx y hy z hz
  obtain ⟨γ, hγ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hz
  have := isGeodConvexFun_zero_iff.1 h hγ t ht
  have hx' : f x ≤ a := hx
  have hy' : f y ≤ a := hy
  have h1 := mul_le_mul_of_nonneg_left hx' (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left hy' ht.1
  exact this.trans (by linarith)

/-- Open sublevel sets of convex functions are convex. -/
theorem IsGeodConvexFun.isGeodConvex_lt (h : IsGeodConvexFun 0 f) (a : ℝ) :
    IsGeodConvex {x | f x < a} := fun x hx y hy z hz => by
  have hx' : f x < a := hx
  have hy' : f y < a := hy
  have : f z ≤ max (f x) (f y) :=
    h.isGeodConvex_le _ (le_max_left (f x) (f y)) (le_max_right (f x) (f y)) hz
  exact this.trans_lt (max_lt hx' hy')

/-- **The minimum points of a convex function form a convex set.** -/
theorem IsGeodConvexFun.isGeodConvex_isMinOn (h : IsGeodConvexFun 0 f) :
    IsGeodConvex {x | IsMinOn f univ x} := fun x hx _ hy _ hz _ _ =>
  (h.isGeodConvex_le (f x) (le_refl (f x)) (hy (mem_univ x)) hz).trans (hx (mem_univ _))

/-- **Growth away from the minimum**: if `x₀` is a minimum point of the `m`-convex function `f`,
then `f x₀ + (m / 2) d(x₀, x)² ≤ f x`. -/
theorem IsGeodConvexFun.add_le_of_isMinOn (h : IsGeodConvexFun m f) {x₀ : X}
    (h₀ : IsMinOn f univ x₀) (x : X) : f x₀ + m / 2 * dist x₀ x ^ 2 ≤ f x := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₀ x
  refine add_le_of_forall_convex fun t ht => ?_
  have := isGeodConvexFun_iff.1 h hγ t ⟨ht.1.le, ht.2.le⟩
  have h1 : f x₀ ≤ f (γ t) := h₀ (mem_univ _)
  linarith

/-- **Strongly convex functions have a unique minimum point**: let `f` be `m`-convex with `m > 0`,
lower semicontinuous and bounded below on a complete geodesic space. Then `f` has exactly one
minimum point. -/
theorem IsGeodConvexFun.existsUnique_isMinOn [CompleteSpace X] [Nonempty X] (hm : 0 < m)
    (h : IsGeodConvexFun m f) (hf : LowerSemicontinuous f) (hb : BddBelow (range f)) :
    ∃! x, IsMinOn f univ x := by
  have := existsUnique_isMinOn_of_midpoint (C := univ) (f := f) (c := m / 8) (by positivity)
    isComplete_univ univ_nonempty (hf.lowerSemicontinuousOn univ) (by rwa [image_univ])
    fun x _ y _ => by
      obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
      refine ⟨γ (1 / 2), mem_univ _, ?_⟩
      have := isGeodConvexFun_iff.1 h hγ (1 / 2) (by norm_num)
      linarith
  simpa only [mem_univ, true_and] using this

/-- **Minimizing sequences converge**: if `x₀` is the minimum point of the strongly convex function
`f` and `f (x i) → f x₀`, then `x i → x₀`. -/
theorem IsGeodConvexFun.tendsto_of_isMinOn (hm : 0 < m) (h : IsGeodConvexFun m f) {x₀ : X}
    (h₀ : IsMinOn f univ x₀) {ι : Type*} {l : Filter ι} {x : ι → X}
    (hx : Tendsto (fun i => f (x i)) l (𝓝 (f x₀))) : Tendsto x l (𝓝 x₀) := by
  have h1 : Tendsto (fun i => √(2 / m * (f (x i) - f x₀))) l (𝓝 0) := by
    simpa using ((hx.sub_const (f x₀)).const_mul (2 / m)).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h1)
  rw [dist_comm]
  refine Real.le_sqrt_of_sq_le ?_
  have := h.add_le_of_isMinOn h₀ (x i)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

end Minima

end TopComb.HadamardSpaces
