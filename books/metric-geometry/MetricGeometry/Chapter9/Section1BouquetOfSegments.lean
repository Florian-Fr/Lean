module

public import TopComb.CurvatureOfGluings.Overview
public import TopComb.MetricGluing.Bouquet
public import TopComb.NormalBalls.Overview
public import TopComb.TangentCones.Overview

/-!
# Chapter 9, Section 1: the bouquet of the segments `[0, 1 / i]`

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Examples 9.1.32 (p. 318) and 9.1.36
(p. 319).

The segments are numbered by `n = 0, 1, 2, …`, and the segment with the number `n` has length
`1 / (n + 1)`. The space is the metric bouquet `SegmentBouquet`, the common point `0` is
`SegmentBouquet.origin`, and `SegmentBouquet.pt n t` is the point `t` of the segment with the
number `n`. Extendible geodesics are those of Definition 9.1.24, and the space of directions
`SpaceOfDirections p` is that of Section 9.1.8.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.CurvatureOfGluings
  TopComb.MetricGluing TopComb.NormalBalls TopComb.MetricAngles
open scoped Topology NNReal

namespace MetricGeometry

/-- The length `1 / (n + 1)` of the segment with the number `n`. -/
noncomputable def segmentLength (n : ℕ) : ℝ≥0 := 1 / (n + 1)

theorem segmentLength_pos (n : ℕ) : 0 < (segmentLength n : ℝ) := by
  rw [segmentLength]; positivity

/-- **The space of Example 9.1.32**: the segments `[0, 1 / (n + 1)]`, `n = 0, 1, 2, …`, glued at the
point `0`. -/
abbrev SegmentBouquet : Type := MetricBouquet (leftEnd segmentLength)

namespace SegmentBouquet

/-- The point `t` of the segment with the number `n`; numbers outside of the segment are replaced
by the nearest end. -/
noncomputable def pt (n : ℕ) (t : ℝ) : SegmentBouquet :=
  MetricBouquet.mk _ n (projIcc 0 (segmentLength n : ℝ) (segmentLength_pos n).le t)

/-- The common point `0` of all segments. -/
noncomputable def origin : SegmentBouquet := pt 0 0

/-- The end `1 / (n + 1)` of the segment with the number `n`. -/
noncomputable def tip (n : ℕ) : SegmentBouquet := pt n (segmentLength n)

variable {m n : ℕ} {s t : ℝ}

theorem exists_pt (p : SegmentBouquet) : ∃ n, ∃ t ∈ Icc (0 : ℝ) (segmentLength n), pt n t = p := by
  obtain ⟨n, t, rfl⟩ := MetricBouquet.exists_mk p
  exact ⟨n, t, t.2, by rw [pt, projIcc_val]⟩

theorem pt_zero (n : ℕ) : pt n 0 = origin := by
  have h (k : ℕ) : pt k 0 = MetricBouquet.mk (leftEnd segmentLength) k (leftEnd _ k) := by
    rw [pt, projIcc_left]; rfl
  rw [origin, h, h]
  exact MetricBouquet.mk_base n 0

/-- The distance of points of the same segment. -/
theorem dist_pt (hs : s ∈ Icc (0 : ℝ) (segmentLength n)) (ht : t ∈ Icc (0 : ℝ) (segmentLength n)) :
    dist (pt n s) (pt n t) = |s - t| := by
  rw [pt, pt, MetricBouquet.dist_mk, projIcc_of_mem _ hs, projIcc_of_mem _ ht, Subtype.dist_eq,
    Real.dist_eq]

/-- The distance of points of different segments. -/
theorem dist_pt_of_ne (h : m ≠ n) (hs : s ∈ Icc (0 : ℝ) (segmentLength m))
    (ht : t ∈ Icc (0 : ℝ) (segmentLength n)) : dist (pt m s) (pt n t) = s + t := by
  rw [pt, pt, MetricBouquet.dist_mk_of_ne h, projIcc_of_mem _ hs, projIcc_of_mem _ ht,
    Subtype.dist_eq, Subtype.dist_eq, leftEnd, leftEnd, dist_zero_right, dist_zero_left,
    Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]

theorem dist_origin (ht : t ∈ Icc (0 : ℝ) (segmentLength n)) : dist origin (pt n t) = t := by
  rw [← pt_zero n, dist_pt ⟨le_rfl, (segmentLength_pos n).le⟩ ht, zero_sub, abs_neg,
    abs_of_nonneg ht.1]

theorem pt_eq_pt (h : m ≠ n) (hs : s ∈ Icc (0 : ℝ) (segmentLength m))
    (ht : t ∈ Icc (0 : ℝ) (segmentLength n)) (h' : pt m s = pt n t) : s = 0 ∧ t = 0 := by
  have := dist_pt_of_ne h hs ht
  rw [h', dist_self] at this
  constructor <;> linarith [hs.1, ht.1]

theorem isShortestOn_pt (n : ℕ) : IsShortestOn (pt n) (Icc 0 (segmentLength n)) :=
  fun _ hs _ ht => dist_pt hs ht

instance : IsCATSpace 0 SegmentBouquet :=
  have (n : ℕ) : IsCATSpace 0 (Icc (0 : ℝ) (segmentLength n)) := isCATSpace_Icc 0 0 _
  isCATSpace_metricBouquet _

instance : IsGeodesicSpace SegmentBouquet := IsCATSpace.isGeodesicSpace (κ := 0) le_rfl

instance : CompactSpace SegmentBouquet := by
  refine Bouquet.compactSpace_iff.2 ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Between two points different from the end of a segment there is never this end. -/
theorem eq_tip_of_between {x y : SegmentBouquet} (h : dist x (tip n) + dist (tip n) y = dist x y) :
    x = tip n ∨ y = tip n := by
  obtain ⟨i, s, hs, rfl⟩ := exists_pt x
  obtain ⟨j, t, ht, rfl⟩ := exists_pt y
  have hn : (segmentLength n : ℝ) ∈ Icc (0 : ℝ) (segmentLength n) :=
    ⟨(segmentLength_pos n).le, le_rfl⟩
  have h0 := segmentLength_pos n
  rw [tip] at h ⊢
  by_cases hi : i = n <;> by_cases hj : j = n
  · subst hi; subst hj
    rw [dist_pt hs hn, dist_pt hn ht, dist_pt hs ht, abs_sub_comm, abs_of_nonneg
      (sub_nonneg.2 hs.2), abs_of_nonneg (sub_nonneg.2 ht.2)] at h
    rcases abs_cases (s - t) with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; congr 1; linarith [hs.2]
    · right; congr 1; linarith [ht.2]
  · subst hi
    rw [dist_pt hs hn, dist_pt_of_ne (Ne.symm hj) hn ht, dist_pt_of_ne (Ne.symm hj) hs ht,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h
    left; congr 1; linarith
  · subst hj
    rw [dist_pt_of_ne hi hs hn, dist_pt hn ht, dist_pt_of_ne hi hs ht,
      abs_of_nonneg (sub_nonneg.2 ht.2)] at h
    right; congr 1; linarith
  · rw [dist_pt_of_ne hi hs hn, dist_pt_of_ne (Ne.symm hj) hn ht] at h
    have := dist_triangle_left (pt i s) (pt j t) origin
    rw [dist_origin hs, dist_origin ht] at this
    linarith

/-- If `p` is not the end of a segment, then shortest paths from `x` to `p` can be prolonged. -/
theorem exists_between {x p : SegmentBouquet} (hx : x ≠ p) (hp : ∀ n, p ≠ tip n) :
    ∃ y ≠ p, dist x p + dist p y = dist x y := by
  obtain ⟨i, s, hs, rfl⟩ := exists_pt x
  obtain ⟨j, t, ht, rfl⟩ := exists_pt p
  have hj := segmentLength_pos j
  have ht' : t < segmentLength j := ht.2.lt_of_ne fun h => hp j (by rw [h, tip])
  have h0 (k : ℕ) : (0 : ℝ) ∈ Icc (0 : ℝ) (segmentLength k) := ⟨le_rfl, (segmentLength_pos k).le⟩
  have hl (k : ℕ) : (segmentLength k : ℝ) ∈ Icc (0 : ℝ) (segmentLength k) :=
    ⟨(segmentLength_pos k).le, le_rfl⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [pt_zero] at hx ⊢
    have hi : i ≠ i + 1 := by omega
    have h1 := segmentLength_pos (i + 1)
    refine ⟨tip (i + 1), fun h => ?_, ?_⟩
    · have := dist_origin (hl (i + 1))
      rw [← tip, h, dist_self] at this
      linarith
    · rw [tip, dist_comm, dist_origin hs, dist_origin (hl _), dist_pt_of_ne hi hs (hl _)]
  by_cases hij : i = j
  · subst hij
    rcases lt_trichotomy s t with h | rfl | h
    · refine ⟨tip i, (hp i).symm, ?_⟩
      rw [tip, dist_pt hs ht, dist_pt ht (hl i), dist_pt hs (hl i), abs_sub_comm,
        abs_of_pos (by linarith), abs_sub_comm, abs_of_pos (by linarith), abs_sub_comm,
        abs_of_pos (by linarith)]
      ring
    · exact absurd rfl hx
    · refine ⟨pt i 0, fun h1 => ?_, ?_⟩
      · have := dist_pt (h0 i) ht
        rw [h1, dist_self, zero_sub, abs_neg, abs_of_pos ht0] at this
        linarith
      · rw [dist_pt hs ht, dist_pt ht (h0 i), dist_pt hs (h0 i), abs_of_pos (by linarith),
          abs_of_pos (by linarith), abs_of_pos (by linarith)]
        ring
  · refine ⟨tip j, (hp j).symm, ?_⟩
    rw [tip, dist_pt_of_ne hij hs ht, dist_pt ht (hl j), dist_pt_of_ne hij hs (hl j), abs_sub_comm,
      abs_of_pos (by linarith)]
    ring

/-- Geodesics are shortest paths. -/
theorem isShortestOn_of_isLocalGeodesicOn {γ : ℝ → SegmentBouquet} {a : ℝ} (ha : 0 ≤ a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) : IsShortestOn γ (Icc 0 a) :=
  IsCATSpace.isShortestOn_of_isLocalGeodesicOn (κ := 0) ha (by simp [pi_pos]) hγ

/-- **No geodesic is extendible beyond the end of a segment.** -/
theorem not_isExtendibleBeyond {γ : ℝ → SegmentBouquet} {a : ℝ} (ha : 0 < a) (h : γ a = tip n) :
    ¬ IsExtendibleBeyond γ a := by
  rintro ⟨b, hb, σ, hσ, hE⟩
  have h1 := isShortestOn_of_isLocalGeodesicOn (ha.trans hb).le hσ
  have e0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, (ha.trans hb).le⟩
  have ea : a ∈ Icc 0 b := ⟨ha.le, hb.le⟩
  have eb : b ∈ Icc 0 b := ⟨(ha.trans hb).le, le_rfl⟩
  have d1 := h1 0 e0 a ea
  have d2 := h1 a ea b eb
  have d3 := h1 0 e0 b eb
  rw [zero_sub, abs_neg, abs_of_pos ha] at d1
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hb)] at d2
  rw [zero_sub, abs_neg, abs_of_pos (ha.trans hb)] at d3
  rw [hE (right_mem_Icc.2 ha.le), h] at d1 d2
  rcases eq_tip_of_between (n := n) (x := σ 0) (y := σ b) (by rw [d1, d2, d3]; ring) with h2 | h2
  · rw [h2, dist_self] at d1
    linarith
  · rw [h2, dist_self] at d2
    linarith

/-- **Every geodesic that ends at a point different from the ends of the segments is extendible.**
-/
theorem isExtendibleBeyond {γ : ℝ → SegmentBouquet} {a : ℝ} (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (h : ∀ n, γ a ≠ tip n) : IsExtendibleBeyond γ a := by
  have h1 := isShortestOn_of_isLocalGeodesicOn ha.le hγ
  have d1 := h1 0 ⟨le_rfl, ha.le⟩ a ⟨ha.le, le_rfl⟩
  rw [zero_sub, abs_neg, abs_of_pos ha] at d1
  obtain ⟨y, hy, hd⟩ := exists_between (x := γ 0) (p := γ a)
    (fun h => by rw [h, dist_self] at d1; linarith) h
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ a) y
  have hd0 : 0 < dist (γ a) y := dist_pos.2 hy.symm
  have h2 := IsShortestOn.append ha.le hd0.le h1 hσ.isShortestOn (by simp [hσ.source])
    (by rw [div_self hd0.ne', hσ.target, ← hd, d1])
  exact ⟨a + dist (γ a) y, by linarith, _, h2.isLocalGeodesicOn, fun t ht => ite_eq_left ht.2⟩

/-- Shortest paths from the origin run in one of the segments. -/
theorem exists_eqOn_pt {γ : ℝ → SegmentBouquet} {a : ℝ} (ha : 0 < a) (h0 : γ 0 = origin)
    (hγ : IsShortestOn γ (Icc 0 a)) : ∃ n, a ≤ segmentLength n ∧ EqOn γ (pt n) (Icc 0 a) := by
  obtain ⟨n, s, hs, hn⟩ := exists_pt (γ a)
  have hd {t : ℝ} (ht : t ∈ Icc 0 a) : dist origin (γ t) = t := by
    rw [← h0, hγ 0 ⟨le_rfl, ha.le⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hsa : s = a := by
    have := hd ⟨ha.le, le_rfl⟩
    rwa [← hn, dist_origin hs] at this
  subst hsa
  refine ⟨n, hs.2, fun t ht => ?_⟩
  obtain ⟨k, u, hu, hk⟩ := exists_pt (γ t)
  have hut : u = t := by
    have := hd ht
    rwa [← hk, dist_origin hu] at this
  subst hut
  rw [← hk]
  by_cases hkn : k = n
  · rw [hkn]
  have h1 := hγ u ht s ⟨ha.le, le_rfl⟩
  rw [← hk, ← hn, dist_pt_of_ne hkn hu hs, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h1
  obtain rfl : u = 0 := by linarith
  rw [pt_zero, pt_zero]

/-- The segment with the number `n` as a shortest path from the origin. -/
noncomputable def segment (n : ℕ) : ShortestFrom origin :=
  ⟨pt n, pt_zero n, _, segmentLength_pos n, isShortestOn_pt n⟩

/-- Different segments form the angle `π` at the origin. -/
theorem hasAngle_segment (h : m ≠ n) : HasAngle (pt m) (pt n) π := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (segmentLength_pos m))
    (Ioo_mem_nhdsGT (segmentLength_pos n))] with q hq
  have h1 := Ioo_subset_Icc_self hq.1
  have h2 := Ioo_subset_Icc_self hq.2
  simp only [compAngleAt, pt_zero, dist_origin h1, dist_origin h2, dist_pt_of_ne h h1 h2]
  exact ((compAngle_eq_pi_iff (.of_nonpos le_rfl (by linarith [hq.1.1, hq.2.1])
    (by linarith [hq.1.1, hq.2.1]) le_rfl) hq.1.1 hq.2.1).2 rfl).symm

theorem dist_direction_segment (h : m ≠ n) :
    dist (direction (segment m)) (direction (segment n)) = π := by
  rw [dist_direction]
  exact (hasAngle_segment h).upperAngle_eq

theorem injective_direction_segment :
    Function.Injective fun n => direction (segment n) := fun m n h => by
  by_contra hmn
  have := dist_direction_segment hmn
  rw [show direction (segment m) = _ from h, dist_self] at this
  exact pi_pos.ne this

/-- The directions of the segments are all points of the space of directions at the origin. -/
theorem surjective_direction_segment :
    Function.Surjective fun n => direction (segment n) := by
  have hc : IsClosed (range fun n => direction (segment n)) := by
    refine Metric.isClosed_of_pairwise_le_dist pi_pos ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    exact (dist_direction_segment fun h' => h (by rw [h'])).ge
  rw [← range_eq_univ, ← hc.closure_eq]
  refine Dense.closure_eq (Dense.mono ?_ (denseRange_direction (p := origin)))
  rintro _ ⟨γ, rfl⟩
  obtain ⟨a, ha, h⟩ := γ.exists_isShortestOn
  obtain ⟨n, -, hE⟩ := exists_eqOn_pt ha γ.source h
  have hE' : γ.toFun =ᶠ[𝓝[>] 0] pt n := by
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht using hE (Ioo_subset_Icc_self ht)
  refine ⟨n, direction_eq_iff.2 ?_⟩
  exact (hasAngle_congr (hE (left_mem_Icc.2 ha.le)) hE' rfl .rfl).1 (hasAngle_zero_self ha h)

end SegmentBouquet

open SegmentBouquet

/-- **Example 9.1.32** (p. 318): the bouquet of the segments `[0, 1 / i]`, `i = 1, 2, …`, is a
compact space of nonpositive curvature. The comparison holds for all triangles, and any two points
are joined by a shortest path. -/
theorem example_9_1_32 : CompactSpace SegmentBouquet ∧ CurvatureLE 0 SegmentBouquet ∧
    IsCATSpace 0 SegmentBouquet ∧ IsGeodesicSpace SegmentBouquet :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Example 9.1.32** (p. 318): the ends of the segments different from `0` are exactly the points
`p` such that there is a geodesic that ends at `p` and is not extendible beyond `p`. At these points
no geodesic is extendible (`SegmentBouquet.not_isExtendibleBeyond`). -/
theorem example_9_1_32_ends (p : SegmentBouquet) :
    (∃ (γ : ℝ → SegmentBouquet) (a : ℝ), 0 < a ∧ IsLocalGeodesicOn γ (Icc 0 a) ∧ γ a = p ∧
      ¬ IsExtendibleBeyond γ a) ↔ ∃ n, p = tip n := by
  constructor
  · rintro ⟨γ, a, ha, hγ, rfl, h⟩
    by_contra! hp
    exact h (isExtendibleBeyond ha hγ hp)
  · rintro ⟨n, rfl⟩
    exact ⟨pt n, _, segmentLength_pos n, (isShortestOn_pt n).isLocalGeodesicOn, rfl,
      not_isExtendibleBeyond (segmentLength_pos n) rfl⟩

/-- **Example 9.1.32** (p. 318): every geodesic that comes to `0` is extendible beyond `0`. -/
theorem example_9_1_32_origin {γ : ℝ → SegmentBouquet} {a : ℝ} (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (h : γ a = origin) : IsExtendibleBeyond γ a := by
  refine isExtendibleBeyond ha hγ fun n hn => ?_
  have := dist_origin (n := n) (t := segmentLength n) ⟨(segmentLength_pos n).le, le_rfl⟩
  rw [← tip, ← hn, h, dist_self] at this
  exact (segmentLength_pos n).ne this

/-- **Example 9.1.32** (p. 318): the point `0` has no round neighbourhood as in Corollary 9.1.30.
For every `r > 0` there is a geodesic from `0` such that all its extensions end at a distance less
than `r` from `0`. -/
theorem example_9_1_32_short_geodesics {r : ℝ} (hr : 0 < r) :
    ∃ (γ : ℝ → SegmentBouquet) (a : ℝ), 0 < a ∧ IsLocalGeodesicOn γ (Icc 0 a) ∧ γ 0 = origin ∧
      ∀ (σ : ℝ → SegmentBouquet) (b : ℝ), a ≤ b → IsLocalGeodesicOn σ (Icc 0 b) →
        EqOn σ γ (Icc 0 a) → dist origin (σ b) < r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hn : (segmentLength n : ℝ) < r := by simpa [segmentLength] using hn
  have h0 := segmentLength_pos n
  refine ⟨pt n, segmentLength n, h0, (isShortestOn_pt n).isLocalGeodesicOn, pt_zero n,
    fun σ b hb hσ hE => ?_⟩
  rcases hb.eq_or_lt with rfl | hb
  · rwa [hE ⟨h0.le, le_rfl⟩, dist_origin ⟨h0.le, le_rfl⟩]
  · exact absurd ⟨b, hb, σ, hσ, hE⟩ (not_isExtendibleBeyond h0 rfl)

/-- **Example 9.1.32** (p. 318): the conclusion of Corollary 9.1.30 does not hold for the
point `0`. -/
theorem example_9_1_32_not_corollary_9_1_30 :
    ¬ ∃ r > 0, ∀ (γ : ℝ → SegmentBouquet) (a : ℝ), 0 < a → IsLocalGeodesicOn γ (Icc 0 a) →
      γ 0 = origin → ∃ σ : ℝ → SegmentBouquet, IsLocalGeodesicOn σ univ ∧ EqOn σ γ (Icc 0 a) ∧
        IsShortestOn σ (Icc 0 r) ∧ dist origin (σ r) = r := by
  rintro ⟨r, hr, h⟩
  obtain ⟨γ, a, ha, hγ, h0, h1⟩ := example_9_1_32_short_geodesics hr
  obtain ⟨σ, hσ, hE, -, hd⟩ := h γ a ha hγ h0
  rcases le_total a r with har | har
  · exact (h1 σ r har (hσ.mono (subset_univ _)) hE).ne hd
  · have h2 := h1 γ a le_rfl hγ fun _ _ => rfl
    have h3 := isShortestOn_of_isLocalGeodesicOn ha.le hγ 0 ⟨le_rfl, ha.le⟩ a ⟨ha.le, le_rfl⟩
    rw [h0, zero_sub, abs_neg, abs_of_pos ha] at h3
    linarith

/-- **Example 9.1.36** (p. 319): the space of directions of the bouquet of the segments `[0, 1 / i]`
at the point `0` consists of the directions of the segments, which are pairwise different, and the
distance of any two of them is `π`. -/
theorem example_9_1_36 : ∃ e : ℕ ≃ SpaceOfDirections origin,
    (∀ n, e n = direction (segment n)) ∧ ∀ ⦃m n⦄, m ≠ n → dist (e m) (e n) = π :=
  ⟨Equiv.ofBijective _ ⟨injective_direction_segment, surjective_direction_segment⟩, fun _ => rfl,
    fun _ _ h => dist_direction_segment h⟩

/-- **Example 9.1.36** (p. 319): the space of directions at `0` is countable, infinite and discrete.
So it is not compact, although the space itself is compact. -/
theorem example_9_1_36_not_compact :
    Countable (SpaceOfDirections origin) ∧ Infinite (SpaceOfDirections origin) ∧
      DiscreteTopology (SpaceOfDirections origin) ∧ ¬ CompactSpace (SpaceOfDirections origin) := by
  obtain ⟨e, -, hd⟩ := example_9_1_36
  have h1 : Infinite (SpaceOfDirections origin) := e.infinite_iff.1 inferInstance
  have h2 : DiscreteTopology (SpaceOfDirections origin) := by
    refine DiscreteTopology.of_forall_le_dist pi_pos fun x y hxy => ?_
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
    exact (hd fun h => hxy (e.symm.injective h)).ge
  exact ⟨e.symm.injective.countable, h1, h2, fun _ =>
    h1.not_finite finite_of_compact_of_discrete⟩

end MetricGeometry
