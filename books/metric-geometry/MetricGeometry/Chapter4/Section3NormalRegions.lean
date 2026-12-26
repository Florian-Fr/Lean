module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 4, Section 3: normal regions for the four definitions

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 116: 4.3.5, 4.3.6.

The section shows that four local conditions define the same spaces: the distance condition 4.1.2,
the triangle condition 4.1.9, the angle condition 4.1.15 and the monotonicity condition 4.3.1.
Remark 4.3.6 is about the regions: if one condition holds in a region `U`, then all conditions hold
in a smaller region. Here the four conditions on a set `U` are stated for paths contained in `U`,
for every curvature bound `κ`, and with the condition that the perimeter is less than `2π / √κ`,
which is empty for `κ ≤ 0`. The book has `κ = 0`.

A side of a comparison triangle is given by `cevianDist κ a b p q`, the distance from a vertex to
the point that divides the opposite side in the parts `p` and `q`; `exercise_4_1_10` is the form
with points of the Euclidean plane. The comparison angle is `compAngle κ a b c`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- The **distance condition** (Definition 4.1.2) in the region `U`, curvature at most `κ`. -/
def DistanceConditionLE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (p a b : X) (γ : ℝ → X), p ∈ U → IsGeodesicSegment γ a b → MapsTo γ (Icc 0 1) U →
    √κ * (dist a b + dist b p + dist p a) < 2 * π → ∀ t ∈ Icc (0 : ℝ) 1,
    dist p (γ t) ≤ cevianDist κ (dist p a) (dist p b) (t * dist a b) ((1 - t) * dist a b)

/-- The **distance condition** (Definition 4.1.2) in the region `U`, curvature at least `κ`. -/
def DistanceConditionGE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (p a b : X) (γ : ℝ → X), p ∈ U → IsGeodesicSegment γ a b → MapsTo γ (Icc 0 1) U →
    √κ * (dist a b + dist b p + dist p a) < 2 * π → ∀ t ∈ Icc (0 : ℝ) 1,
    cevianDist κ (dist p a) (dist p b) (t * dist a b) ((1 - t) * dist a b) ≤ dist p (γ t)

/-- The **triangle condition** (Definition 4.1.9) in the region `U`, curvature at most `κ`. -/
def TriangleConditionLE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (x y z : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ x y → IsGeodesicSegment γ₂ y z →
    IsGeodesicSegment γ₃ z x → MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U →
    MapsTo γ₃ (Icc 0 1) U → √κ * (dist x y + dist y z + dist z x) < 2 * π →
    ∀ t ∈ Icc (0 : ℝ) 1,
    dist z (γ₁ t) ≤ cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y)

/-- The **triangle condition** (Definition 4.1.9) in the region `U`, curvature at least `κ`. -/
def TriangleConditionGE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (x y z : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ x y → IsGeodesicSegment γ₂ y z →
    IsGeodesicSegment γ₃ z x → MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U →
    MapsTo γ₃ (Icc 0 1) U → √κ * (dist x y + dist y z + dist z x) < 2 * π →
    ∀ t ∈ Icc (0 : ℝ) 1,
    cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) ≤ dist z (γ₁ t)

/-- The **angle condition** (Definition 4.1.15) in the region `U`, curvature at most `κ`: the angles
of a triangle in `U` exist and are at most the comparison angles. -/
def AngleConditionLE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (γ η ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn γ (Icc 0 a) →
    IsShortestOn η (Icc 0 b) → γ 0 = η 0 → IsGeodesicSegment ζ (γ a) (η b) →
    MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U → MapsTo ζ (Icc 0 1) U →
    √κ * (a + dist (γ a) (η b) + b) < 2 * π →
    ∃ θ, HasAngle γ η θ ∧ θ ≤ compAngle κ a b (dist (γ a) (η b))

/-- The **angle condition** (Definition 4.1.15) in the region `U`, curvature at least `κ`: the
angles of a triangle in `U` exist and are at least the comparison angles, and adjacent angles add up
to `π`. -/
def AngleConditionGE (κ : ℝ) (U : Set X) : Prop :=
  (∀ (γ η ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn γ (Icc 0 a) →
    IsShortestOn η (Icc 0 b) → γ 0 = η 0 → IsGeodesicSegment ζ (γ a) (η b) →
    MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U → MapsTo ζ (Icc 0 1) U →
    √κ * (a + dist (γ a) (η b) + b) < 2 * π →
    ∃ θ, HasAngle γ η θ ∧ compAngle κ a b (dist (γ a) (η b)) ≤ θ) ∧
  ∀ (γ η : ℝ → X) (a b c : ℝ), 0 < a → 0 < b → 0 < c → IsShortestOn γ (Icc (-a) b) →
    IsShortestOn η (Icc 0 c) → γ 0 = η 0 → MapsTo γ (Icc (-a) b) U → MapsTo η (Icc 0 c) U →
    upperAngle γ η + upperAngle η (fun t => γ (-t)) = π

/-- The **monotonicity condition** (Definition 4.3.1) in the region `U`, curvature at most `κ`: the
comparison angle `θ(s, t)` for the points `γ s`, `η t` of a hinge in `U` is nondecreasing in both
variables. -/
def MonotonicityConditionLE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (γ η : ℝ → X) (a b : ℝ), IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) → γ 0 = η 0 →
    MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U → √κ * (a + dist (γ a) (η b) + b) < 2 * π →
    ∀ s s' t t' : ℝ, 0 < s → s ≤ s' → s' ≤ a → 0 < t → t ≤ t' → t' ≤ b →
    compAngle κ s t (dist (γ s) (η t)) ≤ compAngle κ s' t' (dist (γ s') (η t'))

/-- The **monotonicity condition** (Definition 4.3.1) in the region `U`, curvature at least `κ`: the
comparison angle `θ(s, t)` for the points `γ s`, `η t` of a hinge in `U` is nonincreasing in both
variables. -/
def MonotonicityConditionGE (κ : ℝ) (U : Set X) : Prop :=
  ∀ (γ η : ℝ → X) (a b : ℝ), IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) → γ 0 = η 0 →
    MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U → √κ * (a + dist (γ a) (η b) + b) < 2 * π →
    ∀ s s' t t' : ℝ, 0 < s → s ≤ s' → s' ≤ a → 0 < t → t ≤ t' → t' ≤ b →
    compAngle κ s' t' (dist (γ s') (η t')) ≤ compAngle κ s t (dist (γ s) (η t))

variable {κ : ℝ} {U : Set X}

/-! ### All conditions from the comparison for points of the region -/

/-- The part of a hinge up to the parameters `s`, `t` has a smaller perimeter. -/
private theorem perimeter_le {γ η : ℝ → X} {a b s t : ℝ} (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (hs : 0 ≤ s) (hsa : s ≤ a) (ht : 0 ≤ t) (htb : t ≤ b)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    √κ * (s + dist (γ s) (η t) + t) < 2 * π := by
  refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
  have h1 := hγ s ⟨hs, hsa⟩ a ⟨hs.trans hsa, le_rfl⟩
  have h2 := hη t ⟨ht, htb⟩ b ⟨ht.trans htb, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsa)] at h1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htb)] at h2
  linarith [dist_triangle (γ s) (γ a) (η t), dist_triangle_right (γ a) (η t) (η b)]

private theorem hinge_facts {γ η : ℝ → X} {a b s s' t t' : ℝ} (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hs : 0 < s) (hss : s ≤ s') (hsa : s' ≤ a)
    (ht : 0 < t) (htt : t ≤ t') (htb : t' ≤ b)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    dist (γ 0) (γ s) = s ∧ dist (γ 0) (γ s') = s' ∧ dist (γ 0) (η t) = t ∧
      dist (γ 0) (η t') = t' ∧ dist (γ 0) (γ s) + dist (γ s) (γ s') = dist (γ 0) (γ s') ∧
      dist (γ 0) (η t) + dist (η t) (η t') = dist (γ 0) (η t') ∧
      √κ * (dist (γ 0) (γ s') + dist (γ s') (η t') + dist (η t') (γ 0)) < 2 * π := by
  have e1 := hγ.dist_zero ⟨hs.le, hss.trans hsa⟩
  have e2 := hγ.dist_zero ⟨hs.le.trans hss, hsa⟩
  have e3 := hη.dist_zero ⟨ht.le, htt.trans htb⟩
  have e4 := hη.dist_zero ⟨ht.le.trans htt, htb⟩
  have e5 := hγ.dist_add_dist_zero ⟨hs.le, hss.trans hsa⟩ ⟨hs.le.trans hss, hsa⟩ hss
  have e6 := hη.dist_add_dist_zero ⟨ht.le, htt.trans htb⟩ ⟨ht.le.trans htt, htb⟩ htt
  rw [← h0] at e3 e4 e6
  refine ⟨e1, e2, e3, e4, e5, e6, ?_⟩
  rw [e2, dist_comm (η t'), e4]
  exact perimeter_le hγ hη (hs.le.trans hss) hsa (ht.le.trans htt) htb hp

private theorem conditionsLE_of_isCATOn (h : IsCATOn κ U) : DistanceConditionLE κ U ∧
    TriangleConditionLE κ U ∧ AngleConditionLE κ U ∧ MonotonicityConditionLE κ U := by
  have h1 : DistanceConditionLE κ U := fun p a b γ hp hγ m hper t ht =>
    h.dist_apply_le (hγ.source ▸ m (left_mem_Icc.2 zero_le_one))
      (hγ.target ▸ m (right_mem_Icc.2 zero_le_one)) hp hper hγ ht
  refine ⟨h1, fun x y z γ₁ γ₂ γ₃ h₁ _ h₃ m₁ _ m₃ hper t ht => h1 z x y γ₁
    (h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) h₁ m₁ hper t ht,
    fun γ η ζ a b ha hb hγ hη h0 _ mγ mη _ hper => h.exists_hasAngle ha hb hγ hη h0 mγ mη hper,
    fun γ η a b hγ hη h0 mγ mη hp s s' t t' hs hss hsa ht htt htb => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hinge_facts hγ hη h0 hs hss hsa ht htt htb hp
  have := h.compAngle_le_compAngle (mγ ⟨le_rfl, by linarith⟩) (mγ ⟨by linarith, hsa⟩)
    (mη ⟨by linarith, htb⟩) (mγ ⟨hs.le, by linarith⟩) e5 e6 e7 (by rwa [e1]) (by rwa [e3])
  rwa [e1, e2, e3, e4] at this

/-- Adjacent angles in a region with the comparison for curvature at least `κ`. -/
private theorem upperAngle_add_eq_pi_of_isCBBOn (h : IsCBBOn κ U) {γ η : ℝ → X} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hγ : IsShortestOn γ (Icc (-a) b))
    (hη : IsShortestOn η (Icc 0 c)) (h0 : γ 0 = η 0) (mγ : MapsTo γ (Icc (-a) b) U)
    (mη : MapsTo η (Icc 0 c) U) : upperAngle γ η + upperAngle η (fun t => γ (-t)) = π := by
  obtain ⟨r₀, hr₀, hper⟩ := exists_ball_perimeter_lt κ (γ 0)
  -- It is sufficient to consider short parts of the paths.
  obtain ⟨r, hr, hra, hrb, hrc, hrr⟩ : ∃ r > 0, r ≤ a ∧ r ≤ b ∧ r ≤ c ∧ r < r₀ :=
    ⟨min (min a b) (min c (r₀ / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)⟩
  have h1 : IsShortestOn γ (Icc 0 r) := hγ.mono (Icc_subset_Icc (by linarith) hrb)
  have h2 : IsShortestOn (fun t => γ (-t)) (Icc 0 r) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have h3 : IsShortestOn η (Icc 0 r) := hη.mono (Icc_subset_Icc_right hrc)
  have h0' : γ (-0) = η 0 := by rw [neg_zero, h0]
  have m1 : MapsTo γ (Icc 0 r) U := mγ.mono_left (Icc_subset_Icc (by linarith) hrb)
  have m2 : MapsTo (fun t => γ (-t)) (Icc 0 r) U := fun u hu =>
    mγ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have m3 : MapsTo η (Icc 0 r) U := mη.mono_left (Icc_subset_Icc_right hrc)
  have d1 {s : ℝ} (hs : s ∈ Icc 0 r) : dist (γ 0) (γ s) = s := h1.dist_zero hs
  have d2 {s : ℝ} (hs : s ∈ Icc 0 r) : dist (γ 0) (γ (-s)) = s := by
    have := h2.dist_zero hs
    simpa only [neg_zero] using this
  have d3 {s : ℝ} (hs : s ∈ Icc 0 r) : dist (γ 0) (η s) = s := by rw [h0]; exact h3.dist_zero hs
  have b1 {s : ℝ} (hs : s ∈ Icc 0 r) : γ s ∈ Metric.ball (γ 0) r₀ := by
    rw [Metric.mem_ball', d1 hs]; exact hs.2.trans_lt hrr
  have b2 {s : ℝ} (hs : s ∈ Icc 0 r) : γ (-s) ∈ Metric.ball (γ 0) r₀ := by
    rw [Metric.mem_ball', d2 hs]; exact hs.2.trans_lt hrr
  have b3 {s : ℝ} (hs : s ∈ Icc 0 r) : η s ∈ Metric.ball (γ 0) r₀ := by
    rw [Metric.mem_ball', d3 hs]; exact hs.2.trans_lt hrr
  have hrI : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
  have b0 := Metric.mem_ball_self (x := γ 0) hr₀
  refine le_antisymm ?_ ?_
  · obtain ⟨θ₁, hθ₁, -⟩ := h.exists_hasAngle hr hr h1 h3 h0 m1 m3 (by
      have := hper _ b0 _ (b1 hrI) _ (b3 hrI)
      rwa [d1 hrI, dist_comm (η r), d3 hrI] at this)
    obtain ⟨θ₂, hθ₂, -⟩ := h.exists_hasAngle hr hr h2 h3 h0' m2 m3 (by
      have := hper _ b0 _ (b2 hrI) _ (b3 hrI)
      rwa [d2 hrI, dist_comm (η r), d3 hrI] at this)
    rw [upperAngle_comm η, hθ₁.upperAngle_eq, hθ₂.upperAngle_eq]
    refine le_of_tendsto (((tendsto_compAngleAt_iff κ hr hr h1 h3 h0).2 hθ₁).add
      ((tendsto_compAngleAt_iff κ hr hr h2 h3 h0').2 hθ₂)) ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hr) (Ioo_mem_nhdsGT hr)] with ⟨s, t⟩ hq
    obtain ⟨hs, ht⟩ := hq
    have hs' := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self ht
    have hbet : dist (γ s) (γ 0) + dist (γ 0) (γ (-s)) = dist (γ s) (γ (-s)) := by
      rw [dist_comm (γ s), d1 hs', d2 hs', hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (-s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_neg_eq_add, abs_of_pos (by linarith [hs.1])]
    have := h.add_le_pi (m1 hs') (m2 hs') (m3 ht') hbet
      (hper _ (b1 hs') _ (b2 hs') _ (b3 ht')) (by rw [dist_comm, d1 hs']; exact hs.1)
      (by rw [d2 hs']; exact hs.1) (by rw [dist_comm, d3 ht']; exact ht.1)
    simp only [compAngleAt, neg_zero]
    rw [compAngle_comm, compAngle_comm _ (dist (γ 0) (γ (-s))), dist_comm (γ s) (η t),
      dist_comm (γ (-s)) (η t), ← h0]
    rwa [dist_comm (γ s) (γ 0), dist_comm (η t) (γ 0)] at this
  · rw [← (hasAngle_pi_of_isShortestOn ha hb hγ).upperAngle_eq]
    exact upperAngle_le_add hr hr hr h1 h3 h2 h0 h0'.symm

private theorem conditionsGE_of_isCBBOn (h : IsCBBOn κ U) : DistanceConditionGE κ U ∧
    TriangleConditionGE κ U ∧ AngleConditionGE κ U ∧ MonotonicityConditionGE κ U := by
  have h1 : DistanceConditionGE κ U := fun p a b γ hp hγ m hper t ht =>
    h.le_dist_apply (hγ.source ▸ m (left_mem_Icc.2 zero_le_one))
      (hγ.target ▸ m (right_mem_Icc.2 zero_le_one)) hp hper hγ ht
  refine ⟨h1, fun x y z γ₁ γ₂ γ₃ h₁ _ h₃ m₁ _ m₃ hper t ht => h1 z x y γ₁
    (h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) h₁ m₁ hper t ht,
    ⟨fun γ η ζ a b ha hb hγ hη h0 _ mγ mη _ hper => h.exists_hasAngle ha hb hγ hη h0 mγ mη hper,
    fun γ η a b c ha hb hc hγ hη h0 mγ mη =>
      upperAngle_add_eq_pi_of_isCBBOn h ha hb hc hγ hη h0 mγ mη⟩,
    fun γ η a b hγ hη h0 mγ mη hp s s' t t' hs hss hsa ht htt htb => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hinge_facts hγ hη h0 hs hss hsa ht htt htb hp
  have := h.compAngle_le_compAngle (mγ ⟨le_rfl, by linarith⟩) (mγ ⟨by linarith, hsa⟩)
    (mη ⟨by linarith, htb⟩) (mγ ⟨hs.le, by linarith⟩) e5 e6 e7 (by rwa [e1]) (by rwa [e3])
  rwa [e1, e2, e3, e4] at this

/-! ### The comparison in a smaller region from one of the conditions -/

/-- Points between two points of a ball lie in the ball with the triple radius. -/
private theorem mem_ball_of_between {x y m q : X} {r : ℝ} (hx : x ∈ Metric.ball q r)
    (hy : y ∈ Metric.ball q r) (h : dist x m + dist m y = dist x y) :
    m ∈ Metric.ball q (3 * r) := by
  rw [Metric.mem_ball] at *
  linarith [dist_triangle m x q, dist_triangle_right x y q, dist_comm m x,
    dist_nonneg (x := m) (y := y)]

private theorem mapsTo_segment {x y q : X} {r : ℝ} {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    (hx : x ∈ Metric.ball q r) (hy : y ∈ Metric.ball q r) :
    MapsTo γ (Icc 0 1) (Metric.ball q (3 * r)) := fun _ ht =>
  mem_ball_of_between hx hy (hγ.dist_add_dist ht)

private theorem mapsTo_shortest {q : X} {r c d : ℝ} {γ : ℝ → X} (hγ : IsShortestOn γ (Icc c d))
    (hx : γ c ∈ Metric.ball q r) (hy : γ d ∈ Metric.ball q r) :
    MapsTo γ (Icc c d) (Metric.ball q (3 * r)) := fun t ht => by
  have h := ht.1.trans ht.2
  refine mem_ball_of_between hx hy ?_
  rw [hγ c ⟨le_rfl, h⟩ t ht, hγ t ht d ⟨h, le_rfl⟩, hγ c ⟨le_rfl, h⟩ d ⟨h, le_rfl⟩,
    abs_sub_comm c t, abs_sub_comm t d, abs_sub_comm c d, abs_of_nonneg (sub_nonneg.2 ht.1),
    abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg (sub_nonneg.2 h)]
  ring

/-- A side with a marked point, and the third vertex, for the angle condition. -/
private theorem exists_hinge [IsGeodesicSpace X] {q x y z m : X} {r : ℝ}
    (hx : x ∈ Metric.ball q r) (hy : y ∈ Metric.ball q r) (hz : z ∈ Metric.ball q r)
    (hm : dist x m + dist m y = dist x y) :
    ∃ σ ζ : ℝ → X, IsShortestOn σ (Icc (-dist x m) (dist m y)) ∧
      IsShortestOn ζ (Icc 0 (dist m z)) ∧ σ 0 = m ∧ σ (-dist x m) = x ∧ σ (dist m y) = y ∧
      ζ 0 = m ∧ ζ (dist m z) = z ∧
      MapsTo σ (Icc (-dist x m) (dist m y)) (Metric.ball q (9 * r)) ∧
      MapsTo ζ (Icc 0 (dist m z)) (Metric.ball q (9 * r)) := by
  have hr : 0 < r := Metric.pos_of_mem_ball hx
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment m z
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through h₁ h₂ hm
  obtain ⟨ζ, z1, z0, zz, hζ⟩ := exists_isShortestOn h₃
  have hm3 := mem_ball_of_between hx hy hm
  have e : 3 * (3 * r) = 9 * r := by ring
  refine ⟨σ, ζ, s1, z1, s0, sx, sy, z0, zz, ?_, hζ _ (e ▸ mapsTo_segment h₃ hm3
    (Metric.ball_subset_ball (by linarith) hz))⟩
  exact (mapsTo_shortest s1 (by rwa [sx]) (by rwa [sy])).mono_right
    (Metric.ball_subset_ball (by linarith))

private theorem perimeter_part {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    √κ * (dist m y + dist y z + dist m z) < 2 * π ∧
      √κ * (dist x m + dist x z + dist m z) < 2 * π :=
  ⟨(mul_le_mul_of_nonneg_left (by linarith [dist_triangle m x z, dist_comm m x, dist_comm x z])
    (sqrt_nonneg κ)).trans_lt hp, (mul_le_mul_of_nonneg_left
    (by linarith [dist_triangle m y z, dist_comm x z]) (sqrt_nonneg κ)).trans_lt hp⟩

private theorem isShortestOn_neg {σ : ℝ → X} {c d : ℝ} (hd : 0 ≤ d)
    (h : IsShortestOn σ (Icc (-c) d)) : IsShortestOn (fun t => σ (-t)) (Icc 0 c) :=
  fun u hu v hv => by
    rw [h _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring

private theorem isCATOn_of_angleConditionLE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (9 * r) ⊆ U) (h : AngleConditionLE κ U) :
    IsCATOn κ (Metric.ball q r) := by
  refine isCATOn_iff_pi_le.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun x hx y hy z hz m hm hp hxm hmy hzm => ?_⟩
  obtain ⟨σ, ζ, s1, z1, s0, sx, sy, z0, zz, mσ, mζ⟩ := exists_hinge hx hy hz hm
  obtain ⟨p1, p2⟩ := perimeter_part hm hp
  have h3 : Metric.ball q (3 * r) ⊆ U :=
    (Metric.ball_subset_ball (by linarith [Metric.pos_of_mem_ball hx])).trans hr
  rw [dist_comm] at hzm
  obtain ⟨α, hα⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨β, hβ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x z
  have g1 : IsShortestOn σ (Icc 0 (dist m y)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have g2 := isShortestOn_neg hmy.le s1
  have g0 : σ (-0) = ζ 0 := by rw [neg_zero, s0, z0]
  have hπ := upperAngle_le_add hmy hzm hxm g1 z1 g2 (s0.trans z0.symm) g0.symm
  rw [(hasAngle_pi_of_isShortestOn hxm hmy s1).upperAngle_eq] at hπ
  obtain ⟨θ₁, a1, k1⟩ := h σ ζ α _ _ hmy hzm g1 z1 (s0.trans z0.symm) (by rwa [sy, zz])
    ((mσ.mono_left (Icc_subset_Icc_left (by linarith))).mono_right hr) (mζ.mono_right hr)
    ((mapsTo_segment hα hy hz).mono_right h3) (by rwa [sy, zz])
  obtain ⟨θ₂, a2, k2⟩ := h (fun t => σ (-t)) ζ β _ _ hxm hzm g2 z1 g0 (by rwa [sx, zz])
    (fun t ht => hr (mσ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (mζ.mono_right hr)
    ((mapsTo_segment hβ hx hz).mono_right h3) (by rwa [sx, zz])
  rw [upperAngle_comm ζ, a1.upperAngle_eq, a2.upperAngle_eq] at hπ
  rw [sy, zz] at k1
  rw [sx, zz] at k2
  rw [compAngle_comm, compAngle_comm _ (dist z m) (dist m y), dist_comm z m, dist_comm z x,
    dist_comm z y]
  linarith

private theorem isCBBOn_of_angleConditionGE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (9 * r) ⊆ U) (h : AngleConditionGE κ U) :
    IsCBBOn κ (Metric.ball q r) := by
  refine isCBBOn_iff_le_pi.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun x hx y hy z hz m hm hp hxm hmy hzm => ?_⟩
  obtain ⟨σ, ζ, s1, z1, s0, sx, sy, z0, zz, mσ, mζ⟩ := exists_hinge hx hy hz hm
  obtain ⟨p1, p2⟩ := perimeter_part hm hp
  have h3 : Metric.ball q (3 * r) ⊆ U :=
    (Metric.ball_subset_ball (by linarith [Metric.pos_of_mem_ball hx])).trans hr
  rw [dist_comm] at hzm
  obtain ⟨α, hα⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨β, hβ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x z
  have g1 : IsShortestOn σ (Icc 0 (dist m y)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have g2 := isShortestOn_neg hmy.le s1
  have g0 : σ (-0) = ζ 0 := by rw [neg_zero, s0, z0]
  have hπ := h.2 σ ζ _ _ _ hxm hmy hzm s1 z1 (s0.trans z0.symm) (mσ.mono_right hr)
    (mζ.mono_right hr)
  obtain ⟨θ₁, a1, k1⟩ := h.1 σ ζ α _ _ hmy hzm g1 z1 (s0.trans z0.symm) (by rwa [sy, zz])
    ((mσ.mono_left (Icc_subset_Icc_left (by linarith))).mono_right hr) (mζ.mono_right hr)
    ((mapsTo_segment hα hy hz).mono_right h3) (by rwa [sy, zz])
  obtain ⟨θ₂, a2, k2⟩ := h.1 (fun t => σ (-t)) ζ β _ _ hxm hzm g2 z1 g0 (by rwa [sx, zz])
    (fun t ht => hr (mσ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (mζ.mono_right hr)
    ((mapsTo_segment hβ hx hz).mono_right h3) (by rwa [sx, zz])
  rw [upperAngle_comm ζ, a1.upperAngle_eq, a2.upperAngle_eq] at hπ
  rw [sy, zz] at k1
  rw [sx, zz] at k2
  rw [compAngle_comm, compAngle_comm _ (dist z m) (dist m y), dist_comm z m, dist_comm z x,
    dist_comm z y]
  linarith

/-- Two sides from `p`, the first one with a marked point, for the monotonicity condition. -/
private theorem exists_sides [IsGeodesicSpace X] {q p a b a' : X} {r : ℝ}
    (hr : Metric.ball q (9 * r) ⊆ U) (hp : p ∈ Metric.ball q r) (ha : a ∈ Metric.ball q r)
    (hb : b ∈ Metric.ball q r) (ha' : dist p a' + dist a' a = dist p a) :
    ∃ γ η : ℝ → X, IsShortestOn γ (Icc 0 (dist p a)) ∧ IsShortestOn η (Icc 0 (dist p b)) ∧
      γ 0 = η 0 ∧ γ (dist p a) = a ∧ η (dist p b) = b ∧ γ (dist p a') = a' ∧
      MapsTo γ (Icc 0 (dist p a)) U ∧ MapsTo η (Icc 0 (dist p b)) U := by
  have h3 : Metric.ball q (3 * r) ⊆ U :=
    (Metric.ball_subset_ball (by linarith [Metric.pos_of_mem_ball hp])).trans hr
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment p a'
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment a' a
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment p b
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through h₁ h₂ ha'
  obtain ⟨ζ, z1, z0, zz, hζ⟩ := exists_isShortestOn h₃
  have hγ : IsShortestOn (fun t => σ (t - dist p a')) (Icc 0 (dist p a)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  have e0 : σ (0 - dist p a') = p := by rw [zero_sub, sx]
  have e1 : σ (dist p a - dist p a') = a := by rw [← ha', add_sub_cancel_left, sy]
  refine ⟨_, ζ, hγ, z1, e0.trans z0.symm, e1, zz, by simp only [sub_self, s0], ?_,
    hζ _ ((mapsTo_segment h₃ hp hb).mono_right h3)⟩
  exact (mapsTo_shortest hγ (by simpa only [e0]) (by simpa only [e1])).mono_right h3

private theorem isCATOn_of_monotonicityConditionLE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (9 * r) ⊆ U) (h : MonotonicityConditionLE κ U) :
    IsCATOn κ (Metric.ball q r) := by
  refine isCATOn_iff_compAngle_le.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun p hp a ha b hb a' ha' hper hpb hpa' => ?_⟩
  obtain ⟨γ, η, hγ, hη, h0, ea, eb, ea', mγ, mη⟩ := exists_sides hr hp ha hb ha'
  have := h γ η _ _ hγ hη h0 mγ mη (by rwa [ea, eb, dist_comm p b]) (dist p a') (dist p a)
    (dist p b) (dist p b) hpa' (by linarith [dist_nonneg (x := a') (y := a)]) le_rfl hpb le_rfl
    le_rfl
  rwa [ea, eb, ea'] at this

private theorem isCBBOn_of_monotonicityConditionGE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (9 * r) ⊆ U) (h : MonotonicityConditionGE κ U) :
    IsCBBOn κ (Metric.ball q r) := by
  refine isCBBOn_iff_le_compAngle.2 ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun p hp a ha b hb a' ha' hper hpb hpa' => ?_⟩
  obtain ⟨γ, η, hγ, hη, h0, ea, eb, ea', mγ, mη⟩ := exists_sides hr hp ha hb ha'
  have := h γ η _ _ hγ hη h0 mγ mη (by rwa [ea, eb, dist_comm p b]) (dist p a') (dist p a)
    (dist p b) (dist p b) hpa' (by linarith [dist_nonneg (x := a') (y := a)]) le_rfl hpb le_rfl
    le_rfl
  rwa [ea, eb, ea'] at this

private theorem isCATOn_of_triangleConditionLE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (3 * r) ⊆ U) (h : TriangleConditionLE κ U) :
    IsCATOn κ (Metric.ball q r) := by
  refine ⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun {x y z m} hx hy hz hm hp => ?_⟩
  obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
  rw [h₁.dist_source_apply ht, h₁.dist_apply_target ht]
  exact h x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ ((mapsTo_segment h₁ hx hy).mono_right hr)
    ((mapsTo_segment h₂ hy hz).mono_right hr) ((mapsTo_segment h₃ hz hx).mono_right hr) hp t ht

private theorem isCBBOn_of_triangleConditionGE [IsGeodesicSpace X] {q : X} {r : ℝ}
    (hr : Metric.ball q (3 * r) ⊆ U) (h : TriangleConditionGE κ U) :
    IsCBBOn κ (Metric.ball q r) := by
  refine ⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun {x y z m} hx hy hz hm hp => ?_⟩
  obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
  rw [h₁.dist_source_apply ht, h₁.dist_apply_target ht]
  exact h x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ ((mapsTo_segment h₁ hx hy).mono_right hr)
    ((mapsTo_segment h₂ hy hz).mono_right hr) ((mapsTo_segment h₃ hz hx).mono_right hr) hp t ht

private theorem exists_radius {q : X} (hU : U ∈ 𝓝 q) : ∃ r > 0, Metric.ball q (9 * r) ⊆ U ∧
    Metric.ball q (3 * r) ⊆ U ∧ Metric.ball q r ⊆ U := by
  obtain ⟨R, hR, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨R / 9, by positivity, ?_, ?_, ?_⟩ <;>
    exact (Metric.ball_subset_ball (by linarith)).trans h

/-- **Remark 4.3.6** (p. 116), upper bounds: let one of the distance, triangle, angle and
monotonicity conditions for curvature at most `κ` hold in a neighbourhood `U` of a point `q`, in a
space with a strictly intrinsic metric. Then all four conditions hold in a neighbourhood `V ⊆ U` of
`q`. -/
theorem remark_4_3_6 [IsGeodesicSpace X] {q : X} (hU : U ∈ 𝓝 q)
    (h : DistanceConditionLE κ U ∨ TriangleConditionLE κ U ∨ AngleConditionLE κ U ∨
      MonotonicityConditionLE κ U) :
    ∃ V ∈ 𝓝 q, V ⊆ U ∧ DistanceConditionLE κ V ∧ TriangleConditionLE κ V ∧ AngleConditionLE κ V ∧
      MonotonicityConditionLE κ V := by
  obtain ⟨r, hr, h9, h3, h1⟩ := exists_radius hU
  refine ⟨_, Metric.ball_mem_nhds q hr, h1, conditionsLE_of_isCATOn ?_⟩
  rcases h with h | h | h | h
  · exact isCATOn_of_triangleConditionLE h3 fun x y z γ₁ γ₂ γ₃ k₁ _ k₃ m₁ _ m₃ hper t ht =>
      h z x y γ₁ (k₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) k₁ m₁ hper t ht
  · exact isCATOn_of_triangleConditionLE h3 h
  · exact isCATOn_of_angleConditionLE h9 h
  · exact isCATOn_of_monotonicityConditionLE h9 h

/-- **Remark 4.3.6** (p. 116), lower bounds: the same statement for curvature at least `κ`. -/
theorem remark_4_3_6_lower [IsGeodesicSpace X] {q : X} (hU : U ∈ 𝓝 q)
    (h : DistanceConditionGE κ U ∨ TriangleConditionGE κ U ∨ AngleConditionGE κ U ∨
      MonotonicityConditionGE κ U) :
    ∃ V ∈ 𝓝 q, V ⊆ U ∧ DistanceConditionGE κ V ∧ TriangleConditionGE κ V ∧ AngleConditionGE κ V ∧
      MonotonicityConditionGE κ V := by
  obtain ⟨r, hr, h9, h3, h1⟩ := exists_radius hU
  refine ⟨_, Metric.ball_mem_nhds q hr, h1, conditionsGE_of_isCBBOn ?_⟩
  rcases h with h | h | h | h
  · exact isCBBOn_of_triangleConditionGE h3 fun x y z γ₁ γ₂ γ₃ k₁ _ k₃ m₁ _ m₃ hper t ht =>
      h z x y γ₁ (k₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) k₁ m₁ hper t ht
  · exact isCBBOn_of_triangleConditionGE h3 h
  · exact isCBBOn_of_angleConditionGE h9 h
  · exact isCBBOn_of_monotonicityConditionGE h9 h

/-- **Theorem 4.3.5** (p. 116), for every curvature bound `κ`: in a space with a strictly intrinsic
metric each of the four conditions near every point is equivalent to `CurvatureLE κ X`, and for the
lower bounds to `CurvatureGE κ X`. -/
theorem theorem_4_3_5 [IsGeodesicSpace X] :
    ((∀ q : X, ∃ U ∈ 𝓝 q, DistanceConditionLE κ U ∨ TriangleConditionLE κ U ∨
      AngleConditionLE κ U ∨ MonotonicityConditionLE κ U) ↔ CurvatureLE κ X) ∧
    ((∀ q : X, ∃ U ∈ 𝓝 q, DistanceConditionGE κ U ∨ TriangleConditionGE κ U ∨
      AngleConditionGE κ U ∨ MonotonicityConditionGE κ U) ↔ CurvatureGE κ X) := by
  refine ⟨⟨fun H => curvatureLE_iff_forall_segments.2 fun q => ?_, fun H q => ?_⟩,
    ⟨fun H => curvatureGE_iff_forall_segments.2 fun q => ?_, fun H q => ?_⟩⟩
  · obtain ⟨U, hU, h⟩ := H q
    obtain ⟨V, hV, -, -, h, -⟩ := remark_4_3_6 hU h
    exact ⟨V, hV, h⟩
  · obtain ⟨U, hU, h⟩ := H.exists_isCATOn q
    exact ⟨U, hU, .inl (conditionsLE_of_isCATOn h).1⟩
  · obtain ⟨U, hU, h⟩ := H q
    obtain ⟨V, hV, -, -, h, -⟩ := remark_4_3_6_lower hU h
    exact ⟨V, hV, h⟩
  · obtain ⟨U, hU, h⟩ := H.exists_isCBBOn q
    exact ⟨U, hU, .inl (conditionsGE_of_isCBBOn h).1⟩

end MetricGeometry
