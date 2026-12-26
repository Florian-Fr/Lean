module

public import TopComb.LengthSpaces.UpperBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normal balls and the convexity radius

Let `X` be a metric space and `κ` a real number. A **normal ball** is an open ball of radius
`r < π / (2 √κ)` in which the triangle condition for curvature at most `κ` holds
(`IsNormalBall κ p r`). A **normal region** is a geodesically convex set with the triangle condition
whose diameter is less than `π / √κ` (`IsNormalRegion κ U`). Normal balls are normal regions
(`IsNormalBall.isNormalRegion`), and for `κ ≤ 0` so is every convex set in a CAT(κ) space.

* `IsNormalRegion.isCATSpace`: a normal region with the restricted distance is a CAT(κ) space.
* `CurvatureLE.exists_isNormalBall`: in a space of curvature at most `κ` every point is the centre
  of a normal ball. `curvatureLE_iff_exists_isOpen`: the definition of curvature at most `κ` by
  open sets that contain shortest paths between their points.
* `CurvatureBoundedAbove X`: every point has a neighbourhood with an upper curvature bound that may
  depend on the point.
* `convexityRadius κ p`: the supremum of the radii of normal balls with centre `p`. It is positive
  on compact sets (`convexityRadius_pos_of_isCompact`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.1.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces
open scoped ENNReal

namespace TopComb.NormalBalls

variable {X : Type*} [MetricSpace X] {κ : ℝ} {U : Set X} {p x y : X} {r : ℝ}

/-! ### Normal regions -/

/-- A **normal region**: a geodesically convex set of diameter less than `π / √κ` (no condition for
`κ ≤ 0`) in which triangles satisfy the comparison for curvature at most `κ`. -/
structure IsNormalRegion (κ : ℝ) (U : Set X) : Prop where
  /-- Triangles with vertices in `U` satisfy the comparison. -/
  isCATOn : IsCATOn κ U
  /-- Points between two points of `U` are in `U`. -/
  isGeodConvex : IsGeodConvex U
  /-- The diameter is less than `π / √κ`. -/
  exists_bound : ∃ c < π, ∀ x ∈ U, ∀ y ∈ U, √κ * dist x y ≤ c

/-- A **normal ball**: a ball of radius less than `π / (2 √κ)` in which triangles satisfy the
comparison for curvature at most `κ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 9.1.15). For `κ ≤ 0` there is no condition on the radius. -/
structure IsNormalBall (κ : ℝ) (p : X) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The radius is less than `π / (2 √κ)`. -/
  lt : √κ * r < π / 2
  /-- Triangles with vertices in the ball satisfy the comparison. -/
  isCATOn : IsCATOn κ (ball p r)

/-- A geodesically convex subset of a geodesic space inherits geodesic segments. -/
theorem exists_isGeodesicSegment_subtype (hU : IsGeodConvex U) {x y : U} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ (x : X) y) :
    ∃ γ' : ℝ → U, IsGeodesicSegment γ' x y ∧ ∀ t ∈ Icc (0 : ℝ) 1, (γ' t : X) = γ t := by
  classical
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => hU.apply_mem hγ x.2 y.2 ht
  have e {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ((if h : γ t ∈ U then ⟨γ t, h⟩ else x : U) : X) = γ t := by rw [dite_eq_left (hm t ht)]
  refine ⟨fun t => if h : γ t ∈ U then ⟨γ t, h⟩ else x, ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩,
    fun t ht => e ht⟩
  · rw [e (by simp), hγ.source]
  · rw [e (by simp), hγ.target]
  · intro s hs t ht
    rw [Subtype.dist_eq, e hs, e ht, hγ.dist_eq s hs t ht]
    rfl

namespace IsNormalRegion

variable (hU : IsNormalRegion κ U)
include hU

/-- Points of a normal region have distance less than `π / √κ`. -/
theorem sqrt_mul_dist_lt (hx : x ∈ U) (hy : y ∈ U) : √κ * dist x y < π := by
  obtain ⟨c, hc, h⟩ := hU.exists_bound
  exact (h x hx y hy).trans_lt hc

/-- Two points of a normal region are joined by a shortest path. -/
theorem exists_isGeodesicSegment (hx : x ∈ U) (hy : y ∈ U) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y :=
  hU.isCATOn.exists_isGeodesicSegment hx hy (hU.sqrt_mul_dist_lt hx hy)

/-- A shortest path between points of a normal region is contained in the region. -/
theorem mapsTo (hx : x ∈ U) (hy : y ∈ U) {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y) :
    MapsTo γ (Icc 0 1) U := fun _ ht => hU.isGeodConvex.apply_mem hγ hx hy ht

/-- **A normal region with the restricted distance is a CAT(κ) space.** -/
theorem isCATSpace : IsCATSpace κ U where
  isCATOn_univ :=
    { exists_isGeodesicSegment := fun {x y} _ _ _ => by
        obtain ⟨γ, hγ⟩ := hU.exists_isGeodesicSegment x.2 y.2
        obtain ⟨γ', h, -⟩ := exists_isGeodesicSegment_subtype hU.isGeodConvex hγ
        exact ⟨γ', h⟩
      dist_le := fun {x y z m} _ _ _ hm h => hU.isCATOn.dist_le x.2 y.2 z.2 hm h }

/-- A normal region with the restricted distance is a geodesic space. -/
theorem isGeodesicSpace : IsGeodesicSpace U where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := hU.exists_isGeodesicSegment x.2 y.2
    obtain ⟨γ', h, -⟩ := exists_isGeodesicSegment_subtype hU.isGeodConvex hγ
    exact ⟨γ', h⟩

/-- A geodesically convex subset of a normal region is a normal region. -/
theorem mono {V : Set X} (hV : IsGeodConvex V) (hVU : V ⊆ U) : IsNormalRegion κ V := by
  obtain ⟨c, hc, h⟩ := hU.exists_bound
  exact ⟨hU.isCATOn.mono hVU, hV, c, hc, fun x hx y hy => h x (hVU hx) y (hVU hy)⟩

/-- **Convexity of balls**: a ball of radius at most `π / (2 √κ)` that is contained in a normal
region is geodesically convex. -/
theorem isGeodConvex_ball {q : X} {s : ℝ} (hs : √κ * s ≤ π / 2) (hq : ball q s ⊆ U) :
    IsGeodConvex (ball q s) := by
  intro x hx y hy m hm
  have hs0 : 0 < s := dist_nonneg.trans_lt hx
  have hx' := mem_ball'.1 hx
  have hy' := mem_ball'.1 hy
  refine mem_ball'.2 ((hU.isCATOn.dist_le_of_between (hq hx) (hq hy) (hq (mem_ball_self hs0)) hm
    (le_max_left _ (dist q y)) (le_max_right _ _) ?_ ?_).trans_lt (max_lt hx' hy'))
  · exact (mul_le_mul_of_nonneg_left (max_lt hx' hy').le (sqrt_nonneg κ)).trans hs
  · have h1 := dist_triangle_left x y q
    have h2 := dist_comm y q
    rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith

end IsNormalRegion

/-- For `κ ≤ 0` a geodesically convex subset of a CAT(κ) space is a normal region. -/
theorem isNormalRegion_of_nonpos [IsCATSpace κ X] (hκ : κ ≤ 0) (hU : IsGeodConvex U) :
    IsNormalRegion κ U :=
  ⟨IsCATSpace.isCATOn U, hU, 0, pi_pos, fun x _ y _ => by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]⟩

/-- For `κ ≤ 0` a CAT(κ) space is a normal region. -/
theorem isNormalRegion_univ [IsCATSpace κ X] (hκ : κ ≤ 0) : IsNormalRegion κ (univ : Set X) :=
  isNormalRegion_of_nonpos hκ isGeodConvex_univ

/-! ### Normal balls -/

namespace IsNormalBall

variable (h : IsNormalBall κ p r)
include h

/-- **Normal balls are convex**: a normal ball contains the shortest paths between its points, and
its diameter is less than `π / √κ` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 9.1.16). -/
theorem isNormalRegion : IsNormalRegion κ (ball p r) where
  isCATOn := h.isCATOn
  isGeodConvex := by
    intro x hx y hy m hm
    have hx' := mem_ball'.1 hx
    have hy' := mem_ball'.1 hy
    refine mem_ball'.2 ((h.isCATOn.dist_le_of_between hx hy (mem_ball_self h.pos) hm
      (le_max_left _ (dist p y)) (le_max_right _ _) ?_ ?_).trans_lt (max_lt hx' hy'))
    · exact (mul_le_mul_of_nonneg_left (max_lt hx' hy').le (sqrt_nonneg κ)).trans h.lt.le
    · have h1 := dist_triangle_left x y p
      have h2 := dist_comm y p
      have h3 := h.lt
      rcases (sqrt_nonneg κ).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; positivity
      · nlinarith
  exists_bound := ⟨√κ * (2 * r), by linarith [h.lt], fun x hx y hy =>
    mul_le_mul_of_nonneg_left (by
      linarith [dist_triangle_right x y p, mem_ball.1 hx, mem_ball.1 hy]) (sqrt_nonneg κ)⟩

/-- A ball in a normal ball that is not larger is normal. -/
theorem of_subset {q : X} {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hq : ball q s ⊆ ball p r) :
    IsNormalBall κ q s :=
  ⟨hs, (mul_le_mul_of_nonneg_left hsr (sqrt_nonneg κ)).trans_lt h.lt, h.isCATOn.mono hq⟩

/-- A smaller ball with the same centre is normal. -/
theorem mono {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : IsNormalBall κ p s :=
  h.of_subset hs hsr (ball_subset_ball hsr)

/-- A point `q` of a normal ball `B_r(p)` is the centre of a normal ball of radius
`r - dist q p`. -/
theorem of_mem {q : X} (hq : q ∈ ball p r) : IsNormalBall κ q (r - dist q p) :=
  h.of_subset (sub_pos.2 hq) (sub_le_self _ dist_nonneg) (ball_subset_ball' (by linarith))

end IsNormalBall

/-- For `κ ≤ 0` all balls of positive radius in a CAT(κ) space are normal. -/
theorem isNormalBall_of_nonpos [IsCATSpace κ X] (hκ : κ ≤ 0) (p : X) (hr : 0 < r) :
    IsNormalBall κ p r :=
  ⟨hr, by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity, IsCATSpace.isCATOn _⟩

/-- Every neighbourhood of `p` in which triangles satisfy the comparison contains a normal ball with
centre `p`. -/
theorem exists_isNormalBall_subset (hU : IsCATOn κ U) (hp : U ∈ nhds p) :
    ∃ r, IsNormalBall κ p r ∧ ball p r ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hp
  have hs : 0 < π / (2 * (√κ + 1)) := by positivity
  refine ⟨min r (π / (2 * (√κ + 1))), ⟨lt_min hr hs, ?_, hU.mono ?_⟩, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg κ)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [pi_pos, sqrt_nonneg κ]
  all_goals exact (ball_subset_ball (min_le_left _ _)).trans hrU

/-- In a space of curvature at most `κ` every point is the centre of arbitrarily small normal
balls. -/
theorem CurvatureLE.exists_isNormalBall [CurvatureLE κ X] (p : X) (hU : U ∈ nhds p) :
    ∃ r, IsNormalBall κ p r ∧ ball p r ⊆ U := by
  obtain ⟨V, hV, hV'⟩ := CurvatureLE.exists_isCATOn (κ := κ) p
  obtain ⟨r, h1, h2⟩ := exists_isNormalBall_subset (hV'.mono inter_subset_right)
    (Filter.inter_mem hU hV)
  exact ⟨r, h1, h2.trans inter_subset_left⟩

/-! ### The definition by open sets -/

/-- **Curvature at most `κ`, defined by open sets**: every point has an open neighbourhood `U` such
that two points of `U` are joined by a shortest path in `U`, and such that for `a, b, c ∈ U` with
perimeter less than `2π / √κ` and every point `d` of a shortest path from `a` to `c` in `U` the
distance `dist b d` is at most the corresponding distance in the model triangle (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 9.1.1). -/
theorem curvatureLE_iff_exists_isOpen : CurvatureLE κ X ↔ ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    (∀ a ∈ U, ∀ b ∈ U, ∃ γ : ℝ → X, IsGeodesicSegment γ a b ∧ MapsTo γ (Icc 0 1) U) ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, √κ * (dist a b + dist b c + dist a c) < 2 * π →
      ∀ γ : ℝ → X, IsGeodesicSegment γ a c → MapsTo γ (Icc 0 1) U → ∀ t ∈ Icc (0 : ℝ) 1,
      dist b (γ t) ≤
        cevianDist κ (dist a b) (dist b c) (dist a (γ t)) (dist (γ t) c) := by
  constructor
  · intro _ p
    obtain ⟨r, hr, -⟩ := CurvatureLE.exists_isNormalBall (κ := κ) p Filter.univ_mem
    have hN := hr.isNormalRegion
    refine ⟨ball p r, isOpen_ball, mem_ball_self hr.pos, fun a ha b hb => ?_,
      fun a ha b hb c hc hp γ hγ _ t ht => ?_⟩
    · obtain ⟨γ, hγ⟩ := hN.exists_isGeodesicSegment ha hb
      exact ⟨γ, hγ, hN.mapsTo ha hb hγ⟩
    · have := hr.isCATOn.dist_le ha hc hb (hγ.dist_add_dist ht) (by
        rw [dist_comm c b, dist_comm b a]; linarith)
      rwa [dist_comm b a] at this
  · intro h
    refine ⟨fun p => ?_⟩
    obtain ⟨U, hUo, hpU, h1, h2⟩ := h p
    obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo (hUo.mem_nhds hpU)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo p hpU
    refine ⟨ball p (r / 3), ball_mem_nhds _ (by positivity), fun {x y} hx hy _ => ?_,
      fun {x y z m} hx hy hz hm hp => ?_⟩
    · have hs : ball p (r / 3) ⊆ U := (ball_subset_ball (by linarith)).trans hrU
      obtain ⟨γ, hγ, -⟩ := h1 x (hs hx) y (hs hy)
      exact ⟨γ, hγ⟩
    · have hs : ball p (r / 3) ⊆ U := (ball_subset_ball (by linarith)).trans hrU
      have hb {w : X} (hw : dist x w + dist w y = dist x y) : w ∈ U := by
        refine hrU (mem_ball.2 ?_)
        have e1 := dist_triangle_right x y p
        have e2 := dist_triangle_left w p x
        have e3 := dist_nonneg (x := w) (y := y)
        rw [mem_ball] at hx hy
        linarith
      obtain ⟨γ₁, hγ₁, -⟩ := h1 x (hs hx) m (hb hm)
      obtain ⟨γ₂, hγ₂, -⟩ := h1 m (hb hm) y (hs hy)
      obtain ⟨τ, hτ, t, ht, rfl⟩ := exists_isGeodesicSegment_through hγ₁ hγ₂ hm
      have := h2 x (hs hx) z (hs hz) y (hs hy) (by
        rw [dist_comm z y, dist_comm x z]; linarith) τ hτ (fun s hs' => hb (hτ.dist_add_dist hs'))
        t ht
      rwa [dist_comm x z] at this

/-- **Curvature bounded above**: every point has a neighbourhood with an upper curvature bound,
which may depend on the point (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 9.1.1). -/
class CurvatureBoundedAbove (X : Type*) [MetricSpace X] : Prop where
  /-- Every point has a neighbourhood with an upper curvature bound. -/
  exists_isCATOn (p : X) : ∃ (κ : ℝ), ∃ U ∈ nhds p, IsCATOn κ U

/-- A space of curvature at most `κ` has curvature bounded above. -/
theorem CurvatureLE.curvatureBoundedAbove (κ : ℝ) [CurvatureLE κ X] : CurvatureBoundedAbove X :=
  ⟨fun p => ⟨κ, CurvatureLE.exists_isCATOn p⟩⟩

/-- In a space of curvature bounded above every point is the centre of arbitrarily small normal
balls. -/
theorem CurvatureBoundedAbove.exists_isNormalBall [CurvatureBoundedAbove X] (p : X)
    (hU : U ∈ nhds p) : ∃ κ r, IsNormalBall κ p r ∧ ball p r ⊆ U := by
  obtain ⟨κ, V, hV, hV'⟩ := CurvatureBoundedAbove.exists_isCATOn p
  obtain ⟨r, h1, h2⟩ := exists_isNormalBall_subset (hV'.mono inter_subset_right)
    (Filter.inter_mem hU hV)
  exact ⟨κ, r, h1, h2.trans inter_subset_left⟩

/-! ### The convexity radius -/

/-- The **convexity radius** at `p` for the curvature bound `κ`: the supremum of the radii of normal
balls with centre `p`, with values in `[0, ∞]` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 9.1.15). The convexity radius of a set `K` is `⨅ p ∈ K,
convexityRadius κ p`. -/
noncomputable def convexityRadius (κ : ℝ) (p : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : IsNormalBall κ p r), ENNReal.ofReal r

/-- A ball whose radius is less than the convexity radius is normal. -/
theorem isNormalBall_of_lt_convexityRadius (hr : 0 < r)
    (h : ENNReal.ofReal r < convexityRadius κ p) : IsNormalBall κ p r := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 h
  obtain ⟨hs, hrs⟩ := lt_iSup_iff.1 hs
  exact hs.mono hr ((ENNReal.ofReal_lt_ofReal_iff hs.pos).1 hrs).le

theorem IsNormalBall.le_convexityRadius (h : IsNormalBall κ p r) :
    ENNReal.ofReal r ≤ convexityRadius κ p := le_iSup₂ (f := fun (r : ℝ) (_ : IsNormalBall κ p r) =>
      ENNReal.ofReal r) r h

/-- For `κ ≤ 0` the convexity radius of a CAT(κ) space is infinite. -/
theorem convexityRadius_eq_top [IsCATSpace κ X] (hκ : κ ≤ 0) (p : X) :
    convexityRadius κ p = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  refine le_trans ?_ (isNormalBall_of_nonpos (κ := κ) hκ p (r := r + 1)
    (by positivity)).le_convexityRadius
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The convexity radius is positive at every point of a space of curvature at most `κ`. -/
theorem convexityRadius_pos [CurvatureLE κ X] (p : X) : 0 < convexityRadius κ p := by
  obtain ⟨r, hr, -⟩ := CurvatureLE.exists_isNormalBall (κ := κ) p Filter.univ_mem
  exact (ENNReal.ofReal_pos.2 hr.pos).trans_le hr.le_convexityRadius

/-- **The convexity radius of a compact set is positive** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Definition 9.1.15): there is a radius for which all balls with
centre in the compact set are normal. -/
theorem exists_forall_isNormalBall [CurvatureLE κ X] {K : Set X} (hK : IsCompact K) :
    ∃ r > 0, ∀ p ∈ K, IsNormalBall κ p r := by
  choose ρ hρ using fun p : X => CurvatureLE.exists_isNormalBall (κ := κ) p Filter.univ_mem
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun p : X => ball p (ρ p)) hK
    (fun _ => isOpen_ball) fun p _ => mem_iUnion.2 ⟨p, mem_ball_self (hρ p).1.pos⟩
  rcases K.eq_empty_or_nonempty with rfl | -
  · exact ⟨1, one_pos, by simp⟩
  -- a radius for which `√κ * r < π / 2`
  have hs : 0 < π / (2 * (√κ + 1)) := by positivity
  refine ⟨min δ (π / (2 * (√κ + 1))), lt_min hδ hs, fun p hp => ⟨lt_min hδ hs, ?_, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg κ)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [pi_pos, sqrt_nonneg κ]
  · obtain ⟨q, hq⟩ := h p hp
    exact (hρ q).1.isCATOn.mono ((ball_subset_ball (min_le_left _ _)).trans hq)

theorem convexityRadius_pos_of_isCompact [CurvatureLE κ X] {K : Set X} (hK : IsCompact K) :
    0 < ⨅ p ∈ K, convexityRadius κ p := by
  obtain ⟨r, hr, h⟩ := exists_forall_isNormalBall (κ := κ) hK
  exact (ENNReal.ofReal_pos.2 hr).trans_le (le_iInf₂ fun p hp => (h p hp).le_convexityRadius)

end TopComb.NormalBalls
