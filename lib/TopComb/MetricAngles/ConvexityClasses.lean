module

public import TopComb.MetricAngles.ConvexDerivatives
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convexity relative to a class of functions

For a class `F` of real functions, a function `g` on a set `s` of real numbers is `F`-convex if
every function `f` of the class that agrees with `g` at two points `x ≤ y` of `s` satisfies `g ≤ f`
on `[x, y]`, and `F`-concave if `f ≤ g` there (`IsConvexRel`, `IsConcaveRel`).

* For affine functions these are the usual notions (`isConvexRel_affine_iff`,
  `isConcaveRel_affine_iff`).
* For the functions `λ t² + a t + b` a function `g` is convex relative to this class if and only if
  `g - λ t²` is convex (`isConvexRel_parabola_iff`), if and only if a translate of the parabola
  touches the graph from below at each point (`isConvexRel_parabola_iff_support`), and for twice
  differentiable functions if and only if `g'' ≥ 2 λ` (`isConvexRel_parabola_iff_second_deriv`).

The main example is the class `euclideanDistances` of the functions `√((t + c)² + h²)`, the distance
functions along lines in the plane (`dist_line_mem_euclideanDistances`). Let `g` be a function on a
convex set `s` with `0 ≤ g` and `|g x - g y| ≤ |x - y|`.

* `isConcaveRel_euclidean_iff`: `g` is concave relative to this class if and only if `g² - t²` is
  concave, and on an open interval if and only if each point has a support function `f ≥ g` of the
  class (`isConcaveRel_euclidean_iff_support`).
* `isConvexRel_euclidean_iff`: the same for convexity if `g > 0`; also if `|x - y| ≤ g x + g y` for
  all `x`, `y`. In general there is a support function `f ≤ g` at each point if and only if `g` is
  convex relative to the class and satisfies this inequality (`support_euclidean_iff`). It cannot be
  omitted: see `not_support_zero` for `g = 0`.
* `IsConvexRel.convexOn_euclidean`: such functions are convex in the usual sense.
* `isConvexRel_euclidean_iff_second_deriv`, `isConcaveRel_euclidean_iff_second_deriv`: for twice
  differentiable functions `g > 0` the conditions are `g'' ≥ (1 - g'²) / g` and
  `g'' ≤ (1 - g'²) / g`.
* `IsConcaveRel.exists_oneSided_deriv` and the results after it: one-sided derivatives, countable
  sets of corners and continuity of the derivative, at the points where `g` is not zero. The
    function
  `|t|` shows that zeros have to be excluded (`isConcaveRel_abs`).

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 4.4.
-/

@[expose] public section

open Real Set Filter TopComb.HadamardSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {F : Set (ℝ → ℝ)} {s : Set ℝ} {g : ℝ → ℝ}

/-! ### The definitions -/

/-- **Convexity relative to a class of functions** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 4.4.2): if a function `f` of the class `F` agrees with `g` at two
points `x ≤ y` of `s`, then `g ≤ f` on `[x, y]`. -/
def IsConvexRel (F : Set (ℝ → ℝ)) (s : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ f ∈ F, ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x = g x → f y = g y → ∀ z ∈ Icc x y, g z ≤ f z

/-- **Concavity relative to a class of functions** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Definition 4.4.2): if a function `f` of the class `F` agrees with `g` at two
points `x ≤ y` of `s`, then `f ≤ g` on `[x, y]`. -/
def IsConcaveRel (F : Set (ℝ → ℝ)) (s : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ f ∈ F, ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x = g x → f y = g y → ∀ z ∈ Icc x y, f z ≤ g z

theorem IsConvexRel.mono {s' : Set ℝ} (h : IsConvexRel F s g) (hs : s' ⊆ s) : IsConvexRel F s' g :=
  fun f hf x hx y hy => h f hf x (hs hx) y (hs hy)

theorem IsConcaveRel.mono {s' : Set ℝ} (h : IsConcaveRel F s g) (hs : s' ⊆ s) :
    IsConcaveRel F s' g := fun f hf x hx y hy => h f hf x (hs hx) y (hs hy)

theorem isConcaveRel_iff_neg : IsConcaveRel F s g ↔ IsConvexRel {f | -f ∈ F} s (-g) := by
  constructor
  · intro h f hf x hx y hy hxy h1 h2 z hz
    have := h (-f) hf x hx y hy hxy (by simp [h1]) (by simp [h2]) z hz
    simp only [Pi.neg_apply] at this ⊢
    linarith
  · intro h f hf x hx y hy hxy h1 h2 z hz
    have := h (-f) (by simpa using hf) x hx y hy hxy (by simp [h1]) (by simp [h2]) z hz
    simp only [Pi.neg_apply] at this
    linarith

/-! ### Affine functions and parabolas -/

/-- The class of the functions `λ t² + a t + b` for a fixed number `λ`. For `λ = 0` these are the
affine functions. -/
def parabolas (l : ℝ) : Set (ℝ → ℝ) := {f | ∃ a b, f = fun t => l * t ^ 2 + a * t + b}

private theorem chord {x y u v l : ℝ} (hxy : x < y) : ∃ f ∈ parabolas l, f x = u ∧ f y = v := by
  have h : y - x ≠ 0 := (sub_pos.2 hxy).ne'
  refine ⟨_, ⟨(v - u) / (y - x) - l * (x + y), u - (v - u) / (y - x) * x + l * x * y, rfl⟩, ?_, ?_⟩
  · ring
  · field_simp; ring

private theorem parabola_apply {f : ℝ → ℝ} {l : ℝ} (hf : f ∈ parabolas l) (x y r : ℝ) :
    f (x + r * (y - x)) - l * (x + r * (y - x)) ^ 2 =
      (1 - r) * (f x - l * x ^ 2) + r * (f y - l * y ^ 2) := by
  obtain ⟨a, b, rfl⟩ := hf
  ring

private theorem exists_eq_add_mul {x y z : ℝ} (hxy : x < y) (hz : z ∈ Icc x y) :
    ∃ r ∈ Icc (0 : ℝ) 1, z = x + r * (y - x) :=
  ⟨(z - x) / (y - x), ⟨div_nonneg (by linarith [hz.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hz.2])⟩, by
      rw [div_mul_cancel₀ _ (by linarith)]; ring⟩

/-- **Parabolas**: `g` is convex relative to the class of the functions `λ t² + a t + b` if and only
if `g - λ t²` is convex (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Example 4.4.4). -/
theorem isConvexRel_parabola_iff (hs : Convex ℝ s) (l : ℝ) :
    IsConvexRel (parabolas l) s g ↔ ConvexOn ℝ s fun t => g t - l * t ^ 2 := by
  constructor
  · intro h
    refine convexOn_of_forall_lt hs.ordConnected fun u hu v hv huv r hr => ?_
    obtain ⟨f, hf, h1, h2⟩ := chord (l := l) (u := g u) (v := g v) huv
    have := h f hf u hu v hv huv.le h1 h2 (u + r * (v - u))
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have h3 := parabola_apply hf u v r
    rw [h1, h2] at h3
    linarith
  · intro h f hf x hx y hy hxy h1 h2 z hz
    rcases hxy.eq_or_lt with rfl | hxy
    · rw [Icc_self, mem_singleton_iff] at hz; rw [hz, h1]
    obtain ⟨r, hr, rfl⟩ := exists_eq_add_mul hxy hz
    have h3 := h.2 hx hy (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    have h4 := parabola_apply hf x y r
    rw [h1, h2] at h4
    simp only [smul_eq_mul, show (1 - r) * x + r * y = x + r * (y - x) by ring] at h3
    linarith

private theorem neg_mem_parabolas_iff {f : ℝ → ℝ} {l : ℝ} :
    -f ∈ parabolas l ↔ f ∈ parabolas (-l) := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨-a, -b, by funext t; have := congrFun h t; simp only [Pi.neg_apply] at this; linarith⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨-a, -b, by funext t; simp only [Pi.neg_apply]; ring⟩

/-- **Parabolas**: `g` is concave relative to the class of the functions `λ t² + a t + b` if and
only if `g - λ t²` is concave. -/
theorem isConcaveRel_parabola_iff (hs : Convex ℝ s) (l : ℝ) :
    IsConcaveRel (parabolas l) s g ↔ ConcaveOn ℝ s fun t => g t - l * t ^ 2 := by
  rw [isConcaveRel_iff_neg]
  simp only [neg_mem_parabolas_iff]
  rw [← neg_convexOn_iff]
  exact (isConvexRel_parabola_iff hs (-l)).trans (by
    refine iff_of_eq (congrArg _ (funext fun t => ?_)); simp only [Pi.neg_apply]; ring)

/-- **Affine functions**: convexity relative to the class of affine functions is the usual convexity
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.4.3). -/
theorem isConvexRel_affine_iff (hs : Convex ℝ s) :
    IsConvexRel {f | ∃ a b, f = fun t => a * t + b} s g ↔ ConvexOn ℝ s g := by
  simpa [parabolas] using isConvexRel_parabola_iff (g := g) hs 0

/-- **Affine functions**: concavity relative to the class of affine functions is the usual concavity
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.4.3). -/
theorem isConcaveRel_affine_iff (hs : Convex ℝ s) :
    IsConcaveRel {f | ∃ a b, f = fun t => a * t + b} s g ↔ ConcaveOn ℝ s g := by
  simpa [parabolas] using isConcaveRel_parabola_iff (g := g) hs 0

/-- **Parabolas that touch the graph from below** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Example 4.4.4): on an open interval `g` is convex relative to the class of
the functions `λ t² + a t + b` if and only if for each point there is a function of this class that
agrees with `g` at the point and is at most `g` everywhere. -/
theorem isConvexRel_parabola_iff_support (hs : Convex ℝ s) (hso : IsOpen s) (l : ℝ) :
    IsConvexRel (parabolas l) s g ↔
      ∀ x ∈ s, ∃ f ∈ parabolas l, f x = g x ∧ ∀ t ∈ s, f t ≤ g t := by
  rw [isConvexRel_parabola_iff hs]
  constructor
  · intro h x hx
    obtain ⟨a, ha⟩ := exists_support_slope h (by rwa [hso.interior_eq])
    exact ⟨_, ⟨a, g x - l * x ^ 2 - a * x, rfl⟩, by ring, fun t ht => by linarith [ha t ht]⟩
  · intro h
    refine convexOn_of_support hs fun x hx => ?_
    obtain ⟨_, ⟨a, b, rfl⟩, h1, h2⟩ := h x hx
    exact ⟨a, fun t ht => by linarith [h2 t ht]⟩

/-- **The second derivative**: a twice differentiable function on an open interval is convex
relative to the class of the functions `λ t² + a t + b` if and only if `g'' ≥ 2 λ` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 4.4.4). -/
theorem isConvexRel_parabola_iff_second_deriv (hs : Convex ℝ s) (hso : IsOpen s) (l : ℝ)
    {g' g'' : ℝ → ℝ} (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConvexRel (parabolas l) s g ↔ ∀ t ∈ s, 2 * l ≤ g'' t := by
  rw [isConvexRel_parabola_iff hs, convexOn_iff_second_deriv_nonneg hs hso
    (F' := fun t => g' t - 2 * l * t) (F'' := fun t => g'' t - 2 * l)]
  · simp only [sub_nonneg]
  · intro t ht
    exact ((h₁ t ht).sub ((hasDerivAt_pow 2 t).const_mul l)).congr_deriv (by push_cast; ring)
  · intro t ht
    exact ((h₂ t ht).sub ((hasDerivAt_id t).const_mul (2 * l))).congr_deriv (by ring)

/-! ### The distance functions of the plane -/

/-- The class of the functions `t ↦ √((t + c)² + h²)`: the distance functions of the points of the
plane along lines with unit speed. -/
def euclideanDistances : Set (ℝ → ℝ) := {f | ∃ c h, f = fun t => √((t + c) ^ 2 + h ^ 2)}

/-- The distance from a point along a line with unit speed in an inner product space belongs to the
class `euclideanDistances`. -/
theorem dist_line_mem_euclideanDistances {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p a u : V) (hu : ‖u‖ = 1) : (fun t : ℝ => dist p (a + t • u)) ∈ euclideanDistances := by
  have h0 : 0 ≤ ‖a - p‖ ^ 2 - inner ℝ (a - p) u ^ 2 := by
    have := abs_real_inner_le_norm (a - p) u
    rw [hu, mul_one] at this
    exact sub_nonneg.2 (sq_le_sq.2 (by rwa [abs_norm]))
  refine ⟨inner ℝ (a - p) u, √(‖a - p‖ ^ 2 - inner ℝ (a - p) u ^ 2), funext fun t => ?_⟩
  rw [sq_sqrt h0, dist_comm, dist_eq_norm, ← sqrt_sq (norm_nonneg _),
    show a + t • u - p = (a - p) + t • u by abel, norm_add_sq_real, norm_smul, hu, inner_smul_right,
    mul_one, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

section Euclidean

variable {f : ℝ → ℝ}

theorem nonneg_of_mem_euclideanDistances (hf : f ∈ euclideanDistances) (t : ℝ) : 0 ≤ f t := by
  obtain ⟨c, h, rfl⟩ := hf
  exact sqrt_nonneg _

/-- For a function of the class `euclideanDistances`, the function `f² - t²` is affine. -/
theorem exists_sq_eq_of_mem_euclideanDistances (hf : f ∈ euclideanDistances) :
    ∃ a b, ∀ t, f t ^ 2 - t ^ 2 = a * t + b := by
  obtain ⟨c, h, rfl⟩ := hf
  exact ⟨2 * c, c ^ 2 + h ^ 2, fun t => by rw [sq_sqrt (by positivity)]; ring⟩

/-- The triangle inequality for functions of the class `euclideanDistances`. -/
theorem abs_sub_le_add_of_mem_euclideanDistances (hf : f ∈ euclideanDistances) (x y : ℝ) :
    |x - y| ≤ f x + f y := by
  obtain ⟨c, h, rfl⟩ := hf
  have key (t : ℝ) : |t + c| ≤ √((t + c) ^ 2 + h ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg h])
  calc |x - y| = |(x + c) - (y + c)| := by congr 1; ring
    _ ≤ |x + c| + |y + c| := abs_sub _ _
    _ ≤ _ := add_le_add (key x) (key y)

/-- A function of the class `euclideanDistances` with a given value at `x` and a given slope of
`f² - t²`. -/
theorem exists_mem_euclideanDistances {x A m : ℝ} (hA : 0 ≤ A) (hm : |m + 2 * x| ≤ 2 * A) :
    ∃ f ∈ euclideanDistances, f x = A ∧ ∀ t, f t ^ 2 = A ^ 2 - x ^ 2 + m * (t - x) + t ^ 2 := by
  have h0 : 0 ≤ A ^ 2 - (x + m / 2) ^ 2 := by
    rw [abs_le] at hm
    nlinarith
  have key (t : ℝ) : √((t + m / 2) ^ 2 + √(A ^ 2 - (x + m / 2) ^ 2) ^ 2) ^ 2 =
      A ^ 2 - x ^ 2 + m * (t - x) + t ^ 2 := by
    rw [sq_sqrt (by positivity), sq_sqrt h0]; ring
  exact ⟨_, ⟨m / 2, √(A ^ 2 - (x + m / 2) ^ 2), rfl⟩, by
    rw [sq_sqrt h0, add_sub_cancel, sqrt_sq hA], key⟩

/-- There is a function of the class `euclideanDistances` with given values at two points if and
only if the triangle inequalities hold. -/
theorem exists_mem_euclideanDistances_of_two {x y A B : ℝ} (hxy : x < y) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h₁ : |A - B| ≤ y - x) (h₂ : y - x ≤ A + B) :
    ∃ f ∈ euclideanDistances, f x = A ∧ f y = B := by
  have hd : 0 < y - x := sub_pos.2 hxy
  rw [abs_le] at h₁
  obtain ⟨f, hf, h3, h4⟩ := exists_mem_euclideanDistances (x := x)
    (m := (B ^ 2 - A ^ 2) / (y - x) - (x + y)) hA (by
      rw [show (B ^ 2 - A ^ 2) / (y - x) - (x + y) + 2 * x =
        (B ^ 2 - A ^ 2 - (y - x) ^ 2) / (y - x) by field_simp; ring, abs_div, abs_of_pos hd,
        div_le_iff₀ hd, abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 h₂) (by linarith [h₁.2] : 0 ≤ B + (y - x) - A)]
      · nlinarith [mul_nonneg (by linarith [h₁.1] : 0 ≤ A + (y - x) - B)
          (by linarith : 0 ≤ A + (y - x) + B)])
  refine ⟨f, hf, h3, ?_⟩
  have h5 := h4 y
  rw [sub_mul, div_mul_cancel₀ _ hd.ne'] at h5
  exact (sq_eq_sq₀ (nonneg_of_mem_euclideanDistances hf y) hB).1 (by linarith)

theorem continuousOn_of_abs_sub_le (hL : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ |x - y|) :
    ContinuousOn g s :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
    simpa [Real.dist_eq] using hL x hx y hy).continuousOn

/-- Near a point `m` where `g` is positive there are functions of the class `euclideanDistances`
that agree with `g` at `m - δ` and `m + δ`. -/
private theorem exists_midpoint (hg : ∀ t ∈ s, 0 ≤ g t)
    (hL : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ |x - y|) {m : ℝ} (hm : m ∈ interior s) (hpos : 0 < g m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ m - δ ∈ s ∧ m + δ ∈ s ∧
      ∃ f ∈ euclideanDistances, f (m - δ) = g (m - δ) ∧ f (m + δ) = g (m + δ) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hm)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε (half_pos hpos))] with δ hδ
  obtain ⟨hδ0, h⟩ := hδ
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  have hm' := interior_subset hm
  have h3 : m - δ ∈ s := hεs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
    linarith)
  have h4 : m + δ ∈ s := hεs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
    linarith)
  have h5 := hL _ h3 _ hm'
  have h6 := hL _ h4 _ hm'
  rw [show m - δ - m = -δ by ring, abs_neg, abs_of_pos hδ0, abs_le] at h5
  rw [show m + δ - m = δ by ring, abs_of_pos hδ0, abs_le] at h6
  have h7 := hL _ h3 _ h4
  rw [show m - δ - (m + δ) = -(m + δ - (m - δ)) by ring, abs_neg,
    abs_of_nonneg (a := m + δ - (m - δ)) (by linarith)] at h7
  exact ⟨hδ0, h3, h4, exists_mem_euclideanDistances_of_two (by linarith) (hg _ h3) (hg _ h4) h7
    (by linarith)⟩

/-- The value at the midpoint of a function of the class. -/
private theorem sq_midpoint (hf : f ∈ euclideanDistances) (m δ : ℝ) :
    2 * f m ^ 2 = f (m - δ) ^ 2 + f (m + δ) ^ 2 - 2 * δ ^ 2 := by
  obtain ⟨a, b, h⟩ := exists_sq_eq_of_mem_euclideanDistances hf
  linear_combination 2 * h m - h (m - δ) - h (m + δ)

private theorem sq_apply (hf : f ∈ euclideanDistances) (x y r : ℝ) :
    f (x + r * (y - x)) ^ 2 - (x + r * (y - x)) ^ 2 =
      (1 - r) * (f x ^ 2 - x ^ 2) + r * (f y ^ 2 - y ^ 2) := by
  obtain ⟨a, b, h⟩ := exists_sq_eq_of_mem_euclideanDistances hf
  rw [h, h, h]
  ring

/-! ### The function `g² - t²` -/

/-- If `g² - t²` is convex, `g` is convex relative to the class `euclideanDistances`. -/
theorem isConvexRel_of_convexOn_sq (hg : ∀ t ∈ s, 0 ≤ g t)
    (h : ConvexOn ℝ s fun t => g t ^ 2 - t ^ 2) : IsConvexRel euclideanDistances s g := by
  intro f hf x hx y hy hxy h1 h2 z hz
  rcases hxy.eq_or_lt with rfl | hxy
  · rw [Icc_self, mem_singleton_iff] at hz; rw [hz, h1]
  have hzs := h.1.ordConnected.out hx hy hz
  obtain ⟨r, hr, rfl⟩ := exists_eq_add_mul hxy hz
  have h3 := h.2 hx hy (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
  have h4 := sq_apply hf x y r
  rw [h1, h2] at h4
  simp only [smul_eq_mul, show (1 - r) * x + r * y = x + r * (y - x) by ring] at h3
  exact (sq_le_sq₀ (hg _ hzs) (nonneg_of_mem_euclideanDistances hf _)).1 (by linarith)

/-- If `g² - t²` is concave, `g` is concave relative to the class `euclideanDistances`. -/
theorem isConcaveRel_of_concaveOn_sq (hg : ∀ t ∈ s, 0 ≤ g t)
    (h : ConcaveOn ℝ s fun t => g t ^ 2 - t ^ 2) : IsConcaveRel euclideanDistances s g := by
  intro f hf x hx y hy hxy h1 h2 z hz
  rcases hxy.eq_or_lt with rfl | hxy
  · rw [Icc_self, mem_singleton_iff] at hz; rw [hz, h1]
  have hzs := h.1.ordConnected.out hx hy hz
  obtain ⟨r, hr, rfl⟩ := exists_eq_add_mul hxy hz
  have h3 := h.2 hx hy (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
  have h4 := sq_apply hf x y r
  rw [h1, h2] at h4
  simp only [smul_eq_mul, show (1 - r) * x + r * y = x + r * (y - x) by ring] at h3
  exact (sq_le_sq₀ (nonneg_of_mem_euclideanDistances hf _) (hg _ hzs)).1 (by linarith)

variable (hs : Convex ℝ s) (hg : ∀ t ∈ s, 0 ≤ g t) (hL : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ |x - y|)
include hs hg hL

/-- **Concavity relative to the distance functions of the plane** (D. Burago, Y. Burago, S. Ivanov,
  *A
Course in Metric Geometry*, 2001, Section 4.4): a nonnegative function `g` with
`|g x - g y| ≤ |x - y|` is concave relative to the functions `√((t + c)² + h²)` if and only if
`g² - t²` is concave. -/
theorem isConcaveRel_euclidean_iff :
    IsConcaveRel euclideanDistances s g ↔ ConcaveOn ℝ s fun t => g t ^ 2 - t ^ 2 := by
  refine ⟨fun h => neg_convexOn_iff.1 ?_, isConcaveRel_of_concaveOn_sq hg⟩
  have hc := continuousOn_of_abs_sub_le hL
  refine convexOn_of_support_or_midpoint hs.ordConnected
    ((hc.pow 2).sub (continuous_pow 2).continuousOn).neg fun m hm => ?_
  have hms := interior_subset hm
  rcases (hg m hms).eq_or_lt with h0 | h0
  · refine .inl ⟨2 * m, fun t ht => ?_⟩
    have h1 := hL t ht m hms
    rw [← h0, sub_zero] at h1
    have h2 := sq_le_sq.2 h1
    simp only [Pi.neg_apply, ← h0]
    nlinarith
  · refine .inr (Eventually.frequently ?_)
    filter_upwards [exists_midpoint hg hL hm h0] with δ ⟨hδ, h1, h2, f, hf, h3, h4⟩
    have h5 := h f hf _ h1 _ h2 (by linarith) h3 h4 m ⟨by linarith, by linarith⟩
    have h6 := sq_midpoint hf m δ
    have h7 := pow_le_pow_left₀ (nonneg_of_mem_euclideanDistances hf m) h5 2
    rw [h3, h4] at h6
    simp only [Pi.neg_apply]
    nlinarith

/-- **Functions that are convex relative to the distance functions of the plane are convex** in the
usual sense (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, p. 121). -/
theorem IsConvexRel.convexOn_euclidean (h : IsConvexRel euclideanDistances s g) :
    ConvexOn ℝ s g := by
  refine convexOn_of_support_or_midpoint hs.ordConnected (continuousOn_of_abs_sub_le hL)
    fun m hm => ?_
  have hms := interior_subset hm
  rcases (hg m hms).eq_or_lt with h0 | h0
  · exact .inl ⟨0, fun t ht => by rw [← h0]; linarith [hg t ht]⟩
  · refine .inr (Eventually.frequently ?_)
    filter_upwards [exists_midpoint hg hL hm h0] with δ ⟨hδ, h1, h2, f, hf, h3, h4⟩
    have h5 := h f hf _ h1 _ h2 (by linarith) h3 h4 m ⟨by linarith, by linarith⟩
    have h6 := sq_midpoint hf m δ
    have h7 := pow_le_pow_left₀ (hg m hms) h5 2
    rw [h3, h4] at h6
    have h8 := sq_le_sq.2 (hL _ h1 _ h2)
    refine le_of_sq_le_sq (a := 2 * g m) ?_ (add_nonneg (hg _ h1) (hg _ h2))
    nlinarith

/-- **Convexity relative to the distance functions of the plane, for positive functions** (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 4.4): a positive function
`g` with `|g x - g y| ≤ |x - y|` is convex relative to the functions `√((t + c)² + h²)` if and only
if `g² - t²` is convex. -/
theorem isConvexRel_euclidean_iff (hpos : ∀ t ∈ interior s, 0 < g t) :
    IsConvexRel euclideanDistances s g ↔ ConvexOn ℝ s fun t => g t ^ 2 - t ^ 2 := by
  refine ⟨fun h => ?_, isConvexRel_of_convexOn_sq hg⟩
  have hc := continuousOn_of_abs_sub_le hL
  refine convexOn_of_support_or_midpoint hs.ordConnected
    ((hc.pow 2).sub (continuous_pow 2).continuousOn) fun m hm => .inr (Eventually.frequently ?_)
  filter_upwards [exists_midpoint hg hL hm (hpos m hm)] with δ ⟨hδ, h1, h2, f, hf, h3, h4⟩
  have h5 := h f hf _ h1 _ h2 (by linarith) h3 h4 m ⟨by linarith, by linarith⟩
  have h6 := sq_midpoint hf m δ
  have h7 := pow_le_pow_left₀ (hg m (interior_subset hm)) h5 2
  rw [h3, h4] at h6
  nlinarith

omit hs in
/-- For a function that satisfies all triangle inequalities, convexity relative to the distance
functions of the plane is the convexity of `g² - t²`. -/
theorem isConvexRel_euclidean_iff_of_le_add (hs : Convex ℝ s)
    (hadd : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ g x + g y) :
    IsConvexRel euclideanDistances s g ↔ ConvexOn ℝ s fun t => g t ^ 2 - t ^ 2 := by
  refine ⟨fun h => convexOn_of_forall_lt hs.ordConnected fun u hu v hv huv r hr => ?_,
    isConvexRel_of_convexOn_sq hg⟩
  have h1 := hL u hu v hv
  have h2 := hadd u hu v hv
  rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 huv)] at h1 h2
  obtain ⟨f, hf, h3, h4⟩ := exists_mem_euclideanDistances_of_two huv (hg u hu) (hg v hv) h1 h2
  have hz : u + r * (v - u) ∈ Icc u v := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have h5 := h f hf u hu v hv huv.le h3 h4 _ hz
  have h6 := sq_apply hf u v r
  have h7 := pow_le_pow_left₀ (hg _ (hs.ordConnected.out hu hv hz)) h5 2
  rw [h3, h4] at h6
  linarith

/-! ### Support functions -/

variable (hso : IsOpen s)
include hso

omit hs in
/-- A support function from below for a function `g` such that `g² - t²` is convex. -/
private theorem exists_support_below (h : ConvexOn ℝ s fun t => g t ^ 2 - t ^ 2) {x : ℝ}
    (hx : x ∈ s) : ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, f t ≤ g t := by
  obtain ⟨m, hm⟩ := exists_support_slope h (by rwa [hso.interior_eq])
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |m + 2 * x| ≤ 2 * g x + 2 * δ := by
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hso.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    have h3 : x - δ ∈ s := hεs (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hδ.1, hδ.2])
    have h4 : x + δ ∈ s := hεs (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hδ.1, hδ.2])
    have hδ0 := hδ.1
    have h5 := hL _ h3 _ hx
    have h6 := hL _ h4 _ hx
    rw [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ0, abs_le] at h5
    rw [show x + δ - x = δ by ring, abs_of_pos hδ0, abs_le] at h6
    have h7 := hm _ h3
    have h8 := hm _ h4
    have h9 := pow_le_pow_left₀ (hg _ h3) (show g (x - δ) ≤ g x + δ by linarith) 2
    have h10 := pow_le_pow_left₀ (hg _ h4) (show g (x + δ) ≤ g x + δ by linarith) 2
    refine abs_le.2 ⟨?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hδ0; nlinarith
    · refine le_of_mul_le_mul_right ?_ hδ0; nlinarith
  have hm' : |m + 2 * x| ≤ 2 * g x := by
    have h1 : Tendsto (fun δ : ℝ => 2 * g x + 2 * δ) (𝓝[>] 0) (𝓝 (2 * g x + 2 * 0)) :=
      ((by fun_prop : Continuous fun δ : ℝ => 2 * g x + 2 * δ).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa using ge_of_tendsto h1 key
  obtain ⟨f, hf, h1, h2⟩ := exists_mem_euclideanDistances (hg x hx) hm'
  refine ⟨f, hf, h1, fun t ht => (sq_le_sq₀ (nonneg_of_mem_euclideanDistances hf t) (hg t ht)).1 ?_⟩
  linarith [h2 t, hm t ht]

/-- **Support functions from below** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, a form of Exercise 4.4.6): for a nonnegative function `g` on an open interval with
`|g x - g y| ≤ |x - y|` there is at each point a function `f ≤ g` of the form `√((t + c)² + h²)`
that agrees with `g` at the point if and only if `g` is convex relative to these functions and
`|x - y| ≤ g x + g y` for all `x`, `y`. -/
theorem support_euclidean_iff :
    (∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, f t ≤ g t) ↔
      IsConvexRel euclideanDistances s g ∧ ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ g x + g y := by
  constructor
  · intro h
    refine ⟨isConvexRel_of_convexOn_sq hg (convexOn_of_support hs fun x hx => ?_),
      fun x hx y hy => ?_⟩
    · obtain ⟨f, hf, h1, h2⟩ := h x hx
      obtain ⟨a, b, h3⟩ := exists_sq_eq_of_mem_euclideanDistances hf
      refine ⟨a, fun t ht => ?_⟩
      have h4 := pow_le_pow_left₀ (nonneg_of_mem_euclideanDistances hf t) (h2 t ht) 2
      have h5 := h3 x
      rw [h1] at h5
      linarith [h3 t]
    · obtain ⟨f, hf, h1, h2⟩ := h x hx
      have := abs_sub_le_add_of_mem_euclideanDistances hf x y
      linarith [h2 y hy]
  · rintro ⟨h, hadd⟩ x hx
    exact exists_support_below hg hL hso
      ((isConvexRel_euclidean_iff_of_le_add hg hL hs hadd).1 h) hx

/-- **Support functions from below for positive functions** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 4.4.6). -/
theorem isConvexRel_euclidean_iff_support (hpos : ∀ t ∈ s, 0 < g t) :
    IsConvexRel euclideanDistances s g ↔
      ∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, f t ≤ g t :=
  ⟨fun h _ hx => exists_support_below hg hL hso ((isConvexRel_euclidean_iff hs hg hL
    fun t ht => hpos t (interior_subset ht)).1 h) hx,
    fun h => ((support_euclidean_iff hs hg hL hso).1 h).1⟩

/-- **Support functions from above** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 4.4.6): a nonnegative function `g` on an open interval with `|g x - g y| ≤
|x - y|` is concave relative to the functions `√((t + c)² + h²)` if and only if at each point there
is such a function `f ≥ g` that agrees with `g` at the point. -/
theorem isConcaveRel_euclidean_iff_support : IsConcaveRel euclideanDistances s g ↔
    ∀ x ∈ s, ∃ f ∈ euclideanDistances, f x = g x ∧ ∀ t ∈ s, g t ≤ f t := by
  rw [isConcaveRel_euclidean_iff hs hg hL]
  constructor
  · intro h x hx
    rcases (hg x hx).eq_or_lt with h0 | h0
    · refine ⟨_, ⟨-x, 0, rfl⟩, by simp [← h0], fun t ht => le_sqrt_of_sq_le ?_⟩
      have h1 := hL t ht x hx
      rw [← h0, sub_zero] at h1
      have h2 := sq_le_sq.2 h1
      linarith
    obtain ⟨m, hm⟩ := exists_support_slope (neg_convexOn_iff.2 h) (by rwa [hso.interior_eq])
    simp only [Pi.neg_apply] at hm
    have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |-m + 2 * x| ≤ 2 * g x := by
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hso.mem_nhds hx)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε h0)] with δ hδ
      obtain ⟨hδ0, hδ⟩ := hδ
      obtain ⟨hδε, hδg⟩ := lt_min_iff.1 hδ
      have h3 : x - δ ∈ s := hεs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h4 : x + δ ∈ s := hεs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h5 := hL _ h3 _ hx
      have h6 := hL _ h4 _ hx
      rw [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ0, abs_le] at h5
      rw [show x + δ - x = δ by ring, abs_of_pos hδ0, abs_le] at h6
      have h7 := hm _ h3
      have h8 := hm _ h4
      have h9 := pow_le_pow_left₀ (by linarith) (show g x - δ ≤ g (x - δ) by linarith) 2
      have h10 := pow_le_pow_left₀ (by linarith) (show g x - δ ≤ g (x + δ) by linarith) 2
      refine abs_le.2 ⟨?_, ?_⟩
      · refine le_of_mul_le_mul_right ?_ hδ0; nlinarith
      · refine le_of_mul_le_mul_right ?_ hδ0; nlinarith
    obtain ⟨f, hf, h1, h2⟩ := exists_mem_euclideanDistances (hg x hx) key.exists.choose_spec
    refine ⟨f, hf, h1, fun t ht =>
      (sq_le_sq₀ (hg t ht) (nonneg_of_mem_euclideanDistances hf t)).1 ?_⟩
    linarith [h2 t, hm t ht]
  · intro h
    refine neg_convexOn_iff.1 (convexOn_of_support hs fun x hx => ?_)
    obtain ⟨f, hf, h1, h2⟩ := h x hx
    obtain ⟨a, b, h3⟩ := exists_sq_eq_of_mem_euclideanDistances hf
    refine ⟨-a, fun t ht => ?_⟩
    have h4 := pow_le_pow_left₀ (hg t ht) (h2 t ht) 2
    have h5 := h3 x
    rw [h1] at h5
    simp only [Pi.neg_apply]
    linarith [h3 t]

/-! ### The differential inequalities -/

section SecondDeriv

variable {g' g'' : ℝ → ℝ}

omit hs hg hL hso in
private theorem hasDerivAt_sq_sub {t : ℝ} (h₁ : HasDerivAt g (g' t) t) :
    HasDerivAt (fun t => g t ^ 2 - t ^ 2) (2 * g t * g' t - 2 * t) t :=
  ((h₁.pow 2).sub (hasDerivAt_pow 2 t)).congr_deriv (by push_cast; ring)

omit hs hg hL hso in
private theorem hasDerivAt_sq_sub' {t : ℝ} (h₁ : HasDerivAt g (g' t) t)
    (h₂ : HasDerivAt g' (g'' t) t) :
    HasDerivAt (fun t => 2 * g t * g' t - 2 * t) (2 * (g t * g'' t - (1 - g' t ^ 2))) t :=
  (((h₁.const_mul 2).mul h₂).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)

omit hg in
/-- **The differential inequality for convexity** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 4.4.7): a positive twice differentiable function `g` on an open
interval with `|g x - g y| ≤ |x - y|` is convex relative to the functions `√((t + c)² + h²)` if and
only if `g'' ≥ (1 - g'²) / g`. -/
theorem isConvexRel_euclidean_iff_second_deriv (hpos : ∀ t ∈ s, 0 < g t)
    (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConvexRel euclideanDistances s g ↔ ∀ t ∈ s, (1 - g' t ^ 2) / g t ≤ g'' t := by
  rw [isConvexRel_euclidean_iff hs (fun t ht => (hpos t ht).le) hL
    fun t ht => hpos t (interior_subset ht), convexOn_iff_second_deriv_nonneg hs hso
    (fun t ht => hasDerivAt_sq_sub (h₁ t ht)) fun t ht => hasDerivAt_sq_sub' (h₁ t ht) (h₂ t ht)]
  refine forall₂_congr fun t ht => ?_
  rw [div_le_iff₀ (hpos t ht)]
  constructor <;> intro h <;> linarith

omit hg in
/-- **The differential inequality for concavity** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 4.4.7): a positive twice differentiable function `g` on an open
interval with `|g x - g y| ≤ |x - y|` is concave relative to the functions `√((t + c)² + h²)` if and
only if `g'' ≤ (1 - g'²) / g`. -/
theorem isConcaveRel_euclidean_iff_second_deriv (hpos : ∀ t ∈ s, 0 < g t)
    (h₁ : ∀ t ∈ s, HasDerivAt g (g' t) t) (h₂ : ∀ t ∈ s, HasDerivAt g' (g'' t) t) :
    IsConcaveRel euclideanDistances s g ↔ ∀ t ∈ s, g'' t ≤ (1 - g' t ^ 2) / g t := by
  rw [isConcaveRel_euclidean_iff hs (fun t ht => (hpos t ht).le) hL, ← neg_convexOn_iff,
    convexOn_iff_second_deriv_nonneg hs hso (fun t ht => (hasDerivAt_sq_sub (h₁ t ht)).neg)
      fun t ht => (hasDerivAt_sq_sub' (h₁ t ht) (h₂ t ht)).neg]
  refine forall₂_congr fun t ht => ?_
  rw [le_div_iff₀ (hpos t ht)]
  constructor <;> intro h <;> linarith

end SecondDeriv

/-! ### Derivatives of concave functions relative to the distance functions of the plane -/

omit hs hg hL hso in
private theorem hasDerivWithinAt_of_sq {S : Set ℝ} {t d : ℝ} (hg : ∀ t ∈ s, 0 ≤ g t)
    (hts : s ∈ 𝓝 t) (h0 : g t ≠ 0) (h : HasDerivWithinAt (fun t => g t ^ 2 - t ^ 2) d S t) :
    HasDerivWithinAt g ((d + 2 * t) / (2 * g t)) S t := by
  have h1 := h.add (hasDerivAt_pow 2 t).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t => √(g t ^ 2 - t ^ 2 + t ^ 2)) _ S t :=
    h1.sqrt (by rw [Pi.add_apply, sub_add_cancel]; exact pow_ne_zero 2 h0)
  have h3 {u : ℝ} (hu : u ∈ s) : √(g u ^ 2 - u ^ 2 + u ^ 2) = g u := by
    rw [sub_add_cancel, sqrt_sq (hg u hu)]
  refine (h2.congr_of_eventuallyEq ?_ (h3 (mem_of_mem_nhds hts)).symm).congr_deriv ?_
  · filter_upwards [nhdsWithin_le_nhds hts] with u hu using (h3 hu).symm
  · rw [Pi.add_apply, h3 (mem_of_mem_nhds hts)]; push_cast; ring

/-- **One-sided derivatives in the concave case** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 4.4.8 (2)): at each point where `g` is not zero there are one-sided
derivatives, and the left derivative is at least the right derivative. -/
theorem IsConcaveRel.exists_oneSided_deriv (h : IsConcaveRel euclideanDistances s g) {t : ℝ}
    (ht : t ∈ s) (h0 : g t ≠ 0) :
    ∃ a b, b ≤ a ∧ HasDerivWithinAt g a (Iic t) t ∧ HasDerivWithinAt g b (Ici t) t := by
  have hG := neg_convexOn_iff.2 ((isConcaveRel_euclidean_iff hs hg hL).1 h)
  obtain ⟨a, b, hab, h1, h2⟩ := MetricAngles.exists_oneSided_deriv hG (by rwa [hso.interior_eq])
  have h1' := h1.neg
  have h2' := h2.neg
  rw [neg_neg] at h1' h2'
  refine ⟨_, _, ?_, hasDerivWithinAt_of_sq hg (hso.mem_nhds ht) h0 h1',
    hasDerivWithinAt_of_sq hg (hso.mem_nhds ht) h0 h2'⟩
  have : 0 < g t := (hg t ht).lt_of_ne' h0
  gcongr

omit hs hg hL hso in
private theorem differentiableAt_sq_iff {t : ℝ} (hg : ∀ t ∈ s, 0 ≤ g t) (hts : s ∈ 𝓝 t)
    (h0 : g t ≠ 0) :
    DifferentiableAt ℝ (-fun t => g t ^ 2 - t ^ 2) t ↔ DifferentiableAt ℝ g t := by
  constructor
  · intro h
    have h1 := h.neg.hasDerivAt.hasDerivWithinAt (s := univ)
    rw [neg_neg] at h1
    exact (hasDerivWithinAt_univ.1 (hasDerivWithinAt_of_sq hg hts h0 h1)).differentiableAt
  · intro h
    exact ((h.pow 2).sub (differentiableAt_pow 2)).neg

/-- **Corners in the concave case** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 4.4.8 (3)): the set of the points where `g` is not zero and not differentiable is
countable. -/
theorem IsConcaveRel.countable_not_differentiableAt (h : IsConcaveRel euclideanDistances s g) :
    {t ∈ s | g t ≠ 0 ∧ ¬ DifferentiableAt ℝ g t}.Countable := by
  have hG := neg_convexOn_iff.2 ((isConcaveRel_euclidean_iff hs hg hL).1 h)
  refine (MetricAngles.countable_not_differentiableAt hG).mono fun t ht => ?_
  rw [hso.interior_eq]
  exact ⟨ht.1, by rw [differentiableAt_sq_iff hg (hso.mem_nhds ht.1) ht.2.1]; exact ht.2.2⟩

/-- **Continuity of the derivative in the concave case** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 4.4.8 (4)): the derivative of `g` is continuous on the set of
the points where `g` is not zero and differentiable. -/
theorem IsConcaveRel.continuousOn_deriv (h : IsConcaveRel euclideanDistances s g) :
    ContinuousOn (deriv g) {t ∈ s | g t ≠ 0 ∧ DifferentiableAt ℝ g t} := by
  have hG := neg_convexOn_iff.2 ((isConcaveRel_euclidean_iff hs hg hL).1 h)
  have h1 : ContinuousOn (deriv (-fun t => g t ^ 2 - t ^ 2))
      {t ∈ s | g t ≠ 0 ∧ DifferentiableAt ℝ g t} :=
    (MetricAngles.continuousOn_deriv hG).mono fun t ht => by
      rw [hso.interior_eq]
      exact ⟨ht.1, (differentiableAt_sq_iff hg (hso.mem_nhds ht.1) ht.2.1).2 ht.2.2⟩
  have hc : ContinuousOn g {t ∈ s | g t ≠ 0 ∧ DifferentiableAt ℝ g t} :=
    (continuousOn_of_abs_sub_le hL).mono fun t ht => ht.1
  refine ((h1.neg.add ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id)).div
    ((continuousOn_const (c := (2 : ℝ))).mul hc)
    fun t ht => mul_ne_zero two_ne_zero ht.2.1).congr fun t ht => ?_
  have h2 : HasDerivAt (-fun t => g t ^ 2 - t ^ 2) (-(2 * g t * deriv g t - 2 * t)) t :=
    (hasDerivAt_sq_sub (g' := deriv g) ht.2.2.hasDerivAt).neg
  have h3 := ht.2.1
  simp only [Pi.div_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, id, h2.deriv]
  field_simp
  ring

omit hs hg hL hso in
/-- The function `|t|` belongs to the class `euclideanDistances` and is concave relative to this
class, but at its zero the left derivative `-1` is less than the right derivative `1`. -/
theorem isConcaveRel_abs : IsConcaveRel euclideanDistances univ (fun t : ℝ => |t|) ∧
    HasDerivWithinAt (fun t : ℝ => |t|) (-1) (Iic 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => |t|) 1 (Ici 0) 0 := by
  refine ⟨isConcaveRel_of_concaveOn_sq (fun t _ => abs_nonneg t) ?_, ?_, ?_⟩
  · simp only [sq_abs, sub_self]
    exact concaveOn_const 0 convex_univ
  · exact (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun t ht => abs_of_nonpos ht) (by simp)
  · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun t ht => abs_of_nonneg ht) (by simp)

omit hs hg hL hso in
/-- The zero function is nonnegative and convex relative to the class `euclideanDistances`, but it
has no support function from below in this class. -/
theorem not_support_zero : IsConvexRel euclideanDistances univ (fun _ => 0) ∧
    ¬ ∃ f ∈ euclideanDistances, ∀ t, f t ≤ 0 := by
  constructor
  · intro f hf x _ y _ hxy h1 h2 z hz
    exact nonneg_of_mem_euclideanDistances hf z
  · rintro ⟨f, hf, h⟩
    have := abs_sub_le_add_of_mem_euclideanDistances hf 1 0
    norm_num at this
    linarith [h 1, h 0]

end Euclidean

end TopComb.MetricAngles
