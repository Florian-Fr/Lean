module

public import TopComb.ModelSpaces.Subspaces
public import TopComb.LengthSpaces.ModelSpaces
public import TopComb.LengthSpaces.UpperBounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The plane without a sequence of discs

An open subset of a space of curvature at most `κ` has curvature at most `κ` for its length metric
(`curvatureLE_of_isOpen`). This file shows that the word "open" is necessary (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Example 9.1.4): remove from the plane the closed
discs with the centres `(1 / k, 0)` and the radii `1 / (k + 1) ^ 2`, `k = 1, 2, …`. The rest
contains the origin, and the origin is not an interior point.

* `segment_subset_of_isGeodesicSegment`: let `A` be a subset of a Euclidean space, and let `p ∈ A`
  be a point such that all other points of `A` are interior points. If `p` and `q` are joined by a
  shortest path for the length metric of `A`, then the segment `[p, q]` is contained in `A`.
* `removedDiscs`: the plane without the discs. `intrinsicEDist_removedDiscs_ne_top`: the distances
  for the length metric are finite, and `exists_metricSpace_removedDiscs` gives the metric space.
* `not_curvatureLE_removedDiscs`: **the length metric of this set does not have curvature at most
  `κ` for any `κ`.** Arbitrarily near the origin `0` there is a point `q` of the set such that the
  segment `[0, q]` meets one of the discs. Then there is no shortest path from `0` to `q`.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCoverings
open scoped ENNReal Topology

namespace TopComb.ModelSpaces

/-! ### Shortest paths in subsets of Euclidean spaces -/

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set E}

/-- Two points of `A` whose segment is contained in `A` have the same distance for the length metric
of `A`. -/
theorem intrinsicEDist_le_of_segment_subset {x y : A} (h : segment ℝ (x : E) y ⊆ A) :
    intrinsicEDist x y ≤ edist (x : E) y := by
  have hm (t : ℝ) : AffineMap.lineMap (x : E) y (projIcc 0 1 zero_le_one t : ℝ) ∈ A :=
    h (segment_eq_image_lineMap ℝ (x : E) y ▸ mem_image_of_mem _ (projIcc 0 1 zero_le_one t).2)
  let γ (t : ℝ) : A := ⟨_, hm t⟩
  have hLip : LipschitzWith (nndist (x : E) y) γ := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Subtype.dist_eq, dist_lineMap_lineMap, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
    have h := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Subtype.dist_eq] at h
  have h1 := intrinsicEDist_le_eVariationOn_Icc zero_le_one hLip.continuous.continuousOn
  have h2 := (hLip.lipschitzOnWith (s := Icc 0 1)).comp_eVariationOn_le (g := id)
    (s := Icc 0 1) fun _ ht => ht
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h2
  have e0 : γ 0 = x := Subtype.ext (by simp [γ])
  have e1 : γ 1 = y := Subtype.ext (by simp [γ])
  rw [e0, e1] at h1
  exact h1.trans (h2.trans_eq (edist_nndist _ _).symm)

/-- **Shortest paths from a boundary point.** Let all points of `A` different from `p` be interior
points of `A`. If `γ` is a shortest path from `p` to `q` for the length metric of `A`, then the
segment from `p` to `q` is contained in `A`. -/
theorem segment_subset_of_isGeodesicSegment {Y : Type*} [MetricSpace Y] {e : Y ≃ A}
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) {p q : Y}
    (hA : ∀ y, y ≠ p → A ∈ 𝓝 (e y : E)) {γ : ℝ → Y} (hγ : IsGeodesicSegment γ p q) :
    segment ℝ (e p : E) (e q) ⊆ A := by
  have hle (a b : Y) : dist (e a : E) (e b) ≤ dist a b := by
    have : edist (e a : E) (e b) ≤ edist a b := by
      rw [he]; exact edist_le_intrinsicEDist (e a) (e b)
    rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
  obtain ⟨g, hg, g0, g1⟩ : ∃ g : ℝ → Y, IsShortestOn g (Icc 0 (dist p q)) ∧ g 0 = p ∧
      g (dist p q) = q := by
    refine ⟨_, hγ.isShortestOn, by simp [hγ.source], ?_⟩
    rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h2 | h2
    · simp only [← h2, div_zero, hγ.source]
      exact dist_eq_zero.1 h2.symm
    · simp only [div_self h2.ne', hγ.target]
  generalize hl : dist p q = l at *
  have hl0 : 0 ≤ l := hl ▸ dist_nonneg
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl0⟩
  have h1 : l ∈ Icc 0 l := ⟨hl0, le_rfl⟩
  let σ (t : ℝ) : E := e (g t)
  have hσ {s t : ℝ} (hs : s ∈ Icc 0 l) (ht : t ∈ Icc 0 l) : dist (σ s) (σ t) ≤ |s - t| :=
    (hle _ _).trans_eq (hg s hs t ht)
  -- The path is a geodesic of the Euclidean space after the parameter `0`.
  have hloc {t : ℝ} (ht : t ∈ Ioc 0 l) : ∃ ε > 0, ∀ s ∈ Icc 0 l, ∀ u ∈ Icc 0 l, |s - t| < ε →
      |u - t| < ε → dist (σ s) (σ u) = |s - u| := by
    have ht' : t ∈ Icc 0 l := ⟨ht.1.le, ht.2⟩
    have hne : g t ≠ p := by
      rw [← g0, ← dist_pos, hg t ht' 0 h0, sub_zero]
      exact abs_pos.2 ht.1.ne'
    obtain ⟨U, hU, -, hiso⟩ := isLocalIsometryAt_coe he (hA _ hne)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε, hε, fun s hs u hu hs' hu' => ?_⟩
    have := hiso (g s) (hεU (by rwa [Metric.mem_ball, hg s hs t ht'])) (g u)
      (hεU (by rwa [Metric.mem_ball, hg u hu t ht']))
    rw [edist_dist, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg,
      hg s hs u hu] at this
    exact this
  have hlong {a : ℝ} (ha : a ∈ Ioo 0 l) : dist (σ a) (σ l) = l - a := by
    have hgeo : IsLocalGeodesicOn (fun s => σ (a + s)) (Icc 0 (l - a)) := by
      intro t ht
      obtain ⟨ε, hε, h⟩ := hloc (t := a + t) ⟨by linarith [ha.1, ht.1], by linarith [ht.2]⟩
      refine ⟨ε, hε, fun s hs u hu => ?_⟩
      have h2 {s : ℝ} (hs : s ∈ Icc 0 (l - a) ∩ Metric.ball t ε) :
          a + s ∈ Icc 0 l ∧ |a + s - (a + t)| < ε := by
        refine ⟨⟨by linarith [ha.1, hs.1.1], by linarith [hs.1.2]⟩, ?_⟩
        have := hs.2
        rwa [Metric.mem_ball, Real.dist_eq, ← add_sub_add_left_eq_sub s t a] at this
      have := h _ (h2 hs).1 _ (h2 hu).1 (h2 hs).2 (h2 hu).2
      rwa [add_sub_add_left_eq_sub] at this
    have := IsCATSpace.isShortestOn_of_isLocalGeodesicOn (κ := 0) (by linarith [ha.2])
      (by rw [sqrt_zero, zero_mul]; exact pi_pos) hgeo 0 ⟨le_rfl, by linarith [ha.2]⟩ (l - a)
      ⟨by linarith [ha.2], le_rfl⟩
    simp only [add_zero, add_sub_cancel, zero_sub, abs_neg] at this
    rwa [abs_of_pos (by linarith [ha.2])] at this
  have hd : l ≤ dist (σ 0) (σ l) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases hl0.eq_or_lt with h2 | h2
    · rw [← h2]; positivity
    obtain ⟨a, ha0, ha⟩ := exists_between (lt_min h2 (half_pos hε))
    have ha1 := ha.trans_le (min_le_left _ _)
    have ha2 := ha.trans_le (min_le_right _ _)
    have h3 := hlong ⟨ha0, ha1⟩
    have h4 := hσ h0 (t := a) ⟨ha0.le, ha1.le⟩
    rw [zero_sub, abs_neg, abs_of_pos ha0] at h4
    have h5 := dist_triangle (σ a) (σ 0) (σ l)
    rw [dist_comm (σ a) (σ 0)] at h5
    linarith
  have e0 : σ 0 = e p := by simp only [σ, g0]
  have e1 : σ l = e q := by simp only [σ, g1]
  rw [← e0, ← e1, segment_eq_image_lineMap]
  rintro _ ⟨c, hc, rfl⟩
  have hcl : c * l ∈ Icc 0 l := ⟨mul_nonneg hc.1 hl0, mul_le_of_le_one_left hl0 hc.2⟩
  have h2 := hσ h0 hcl
  have h3 := hσ hcl h1
  rw [zero_sub, abs_neg, abs_of_nonneg hcl.1] at h2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hcl.2)] at h3
  have h4 := dist_triangle (σ 0) (σ (c * l)) (σ l)
  have h5 := hσ h0 h1
  rw [zero_sub, abs_neg, abs_of_nonneg hl0] at h5
  have h6 : dist (σ 0) (σ l) = l := le_antisymm h5 hd
  have h7 : σ (c * l) = AffineMap.lineMap (σ 0) (σ l) c :=
    eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by rw [h6]; linarith) (by rw [h6]; linarith)
  rw [← h7]
  exact (e (g (c * l))).2

end Euclidean

/-! ### The plane without the discs -/

/-- The plane without the closed discs with the centres `1 / (k + 1)` and the radii
`1 / (k + 2) ^ 2`, `k = 0, 1, …`. -/
def removedDiscs : Set ℂ :=
  {z | ∀ k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 < ‖z - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖}

theorem mem_removedDiscs {z : ℂ} : z ∈ removedDiscs ↔
    ∀ k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 < ‖z - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖ := Iff.rfl

private theorem radius_lt_center (k : ℕ) : 1 / ((k : ℝ) + 2) ^ 2 < 1 / ((k : ℝ) + 1) := by
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

private theorem radius_anti {j k : ℕ} (h : j ≤ k) :
    1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((j : ℝ) + 2) ^ 2 := by
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  gcongr

/-- A disc does not contain the centres of the next ones. -/
private theorem radius_lt_sub {j k : ℕ} (h : j < k) :
    1 / ((j : ℝ) + 2) ^ 2 < 1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
  have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) = 1 / (((j : ℝ) + 1) * (j + 2)) := by
    field_simp; ring
  have h4 : 1 / ((j : ℝ) + 2) ^ 2 < 1 / (((j : ℝ) + 1) * (j + 2)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

private theorem sub_re_le (z : ℂ) (c : ℝ) : c - z.re ≤ ‖z - c‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm (z - c))
  rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
  exact le_abs_self _

private theorem abs_im_le (z : ℂ) (c : ℝ) : |z.im| ≤ ‖z - c‖ := by
  simpa using Complex.abs_im_le_norm (z - c)

private theorem mem_of_re_nonpos {z : ℂ} (h : z.re ≤ 0) : z ∈ removedDiscs := fun k =>
  (radius_lt_center k).trans_le (le_trans (by linarith) (sub_re_le z _))

private theorem mem_of_re_le (k : ℕ) {z : ℂ} (hx : z.re ≤ 1 / ((k : ℝ) + 1))
    (hy : 1 / ((k : ℝ) + 2) ^ 2 < |z.im|) : z ∈ removedDiscs := fun j => by
  rcases lt_or_ge j k with h | h
  · exact (radius_lt_sub h).trans_le (le_trans (by linarith) (sub_re_le z _))
  · exact (radius_anti h).trans_lt (hy.trans_le (abs_im_le z _))

/-- The origin belongs to the set. -/
theorem zero_mem_removedDiscs : (0 : ℂ) ∈ removedDiscs := mem_of_re_nonpos le_rfl

private theorem mem_of_im_ge {z : ℂ} (hy : 1 ≤ |z.im|) : z ∈ removedDiscs := fun k => by
  refine lt_of_lt_of_le ?_ (hy.trans (abs_im_le z _))
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [div_lt_one (by positivity)]
  nlinarith

/-- All points of the set except for the origin are interior points. -/
theorem removedDiscs_mem_nhds {z : ℂ} (hz : z ∈ removedDiscs) (h0 : z ≠ 0) :
    removedDiscs ∈ 𝓝 z := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ‖z‖)
  have hfin : ∀ᶠ w in 𝓝 z, ∀ k ∈ Finset.range K,
      1 / ((k : ℝ) + 2) ^ 2 < ‖w - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖ := by
    rw [Filter.eventually_all_finset]
    exact fun k _ =>
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt (hz k)
  filter_upwards [hfin, Metric.ball_mem_nhds z (half_pos hz0)] with w hw hw' k
  by_cases hk : k < K
  · exact hw k (Finset.mem_range.2 hk)
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw'
  have h1 : 1 / ((k : ℝ) + 1) ≤ ‖z‖ / 4 := by
    rw [div_lt_iff₀ hz0] at hK
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 := norm_sub_norm_le z w
  have h3 := norm_sub_norm_le w ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  linarith [radius_lt_center k]

/-! ### The distances are finite -/

private theorem im_of_mem_segment {x y z : ℂ} (h : z ∈ segment ℝ x y) :
    ∃ c ∈ Icc (0 : ℝ) 1, z.re = x.re + c * (y.re - x.re) ∧ z.im = x.im + c * (y.im - x.im) := by
  rw [segment_eq_image'] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by simp, by simp⟩

private theorem edist_ne_top_of_segment {x y : removedDiscs}
    (h : segment ℝ (x : ℂ) y ⊆ removedDiscs) : intrinsicEDist x y ≠ ∞ :=
  ne_top_of_le_ne_top (edist_ne_top _ _) (intrinsicEDist_le_of_segment_subset h)

/-- **The length metric of the plane without the discs has finite distances.** -/
theorem intrinsicEDist_removedDiscs_ne_top (x y : removedDiscs) : intrinsicEDist x y ≠ ∞ := by
  -- Every point is joined with the point `-1`.
  let o : removedDiscs := ⟨-1, mem_of_re_nonpos (by simp)⟩
  suffices H : ∀ z : removedDiscs, intrinsicEDist z o ≠ ∞ by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨H x, ?_⟩) (intrinsicEDist_triangle x o y)
    rw [intrinsicEDist_comm]
    exact H y
  intro z
  -- The sign of the imaginary part.
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s * (z : ℂ).im := by
    rcases le_total 0 (z : ℂ).im with h | h
    · exact ⟨1, abs_one, by rwa [one_mul]⟩
    · exact ⟨-1, by simp, by linarith⟩
  have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  let u : removedDiscs := ⟨⟨(z : ℂ).re, s⟩, mem_of_im_ge hs.ge⟩
  let w : removedDiscs := ⟨⟨-1, s⟩, mem_of_im_ge hs.ge⟩
  have h1 : intrinsicEDist z u ≠ ∞ := by
    refine edist_ne_top_of_segment fun v hv => ?_
    obtain ⟨c, hc, hre, him⟩ := im_of_mem_segment hv
    change v.re = (z : ℂ).re + c * ((z : ℂ).re - (z : ℂ).re) at hre
    change v.im = (z : ℂ).im + c * (s - (z : ℂ).im) at him
    have h2 : s * v.im = (1 - c) * (s * (z : ℂ).im) + c := by
      rw [him]; linear_combination c * hs2
    have h3 : |v.im| = s * v.im := by
      rw [← one_mul |v.im|, ← hs, ← abs_mul, abs_of_nonneg]
      rw [h2]; exact add_nonneg (mul_nonneg (sub_nonneg.2 hc.2) hsz) hc.1
    have h4 : |(z : ℂ).im| = s * (z : ℂ).im := by
      rw [← one_mul |(z : ℂ).im|, ← hs, ← abs_mul, abs_of_nonneg hsz]
    rcases le_total 1 |(z : ℂ).im| with h5 | h5
    · refine mem_of_im_ge ?_
      rw [h3, h2, ← h4]
      nlinarith [hc.1, hc.2]
    · intro k
      refine (z.2 k).trans_le ?_
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      refine sqrt_le_sqrt ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have h6 : |(z : ℂ).im| ≤ |v.im| := by
        rw [h3, h2, ← h4]; nlinarith [hc.1, hc.2]
      rw [hre, sub_self, mul_zero, add_zero]
      linarith [sq_le_sq.2 h6]
  have h2 : intrinsicEDist u w ≠ ∞ := by
    refine edist_ne_top_of_segment fun v hv => ?_
    obtain ⟨c, -, -, him⟩ := im_of_mem_segment hv
    change v.im = s + c * (s - s) at him
    rw [sub_self, mul_zero, add_zero] at him
    exact mem_of_im_ge (by rw [him, hs])
  have h3 : intrinsicEDist w o ≠ ∞ := by
    refine edist_ne_top_of_segment fun v hv => ?_
    obtain ⟨c, -, hre, -⟩ := im_of_mem_segment hv
    refine mem_of_re_nonpos ?_
    change v.re = -1 + c * ((-1 : ℂ).re - (-1)) at hre
    rw [hre]
    simp
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨h2, h3⟩) (intrinsicEDist_triangle u w o)⟩)
    (intrinsicEDist_triangle z u o)

/-- The length metric of the plane without the discs is a metric. -/
theorem exists_metricSpace_removedDiscs : ∃ (Y : Type) (_ : MetricSpace Y) (e : Y ≃ removedDiscs),
    ∀ y y', edist y y' = intrinsicEDist (e y) (e y') :=
  ⟨removedDiscs, @EMetricSpace.toMetricSpace _ intrinsicEMetricSpace fun x y => by
    rw [intrinsicEMetricSpace_edist]; exact intrinsicEDist_removedDiscs_ne_top x y,
    Equiv.refl _, fun x y => intrinsicEMetricSpace_edist x y⟩

/-! ### There are points without a shortest path -/

/-- Near the origin there is a point `q` of the set that is near the origin for the length metric,
and the segment from the origin to `q` meets a disc. -/
private theorem exists_point (k : ℕ) : ∃ q : removedDiscs,
    intrinsicEDist ⟨0, zero_mem_removedDiscs⟩ q ≤ ENNReal.ofReal (3 / ((k : ℝ) + 1)) ∧
      ¬segment ℝ (0 : ℂ) q ⊆ removedDiscs := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hrc := radius_lt_center k
  have hr : 0 < 1 / ((k : ℝ) + 2) ^ 2 := by positivity
  have hcont (z : ℂ) (h : 1 / ((k : ℝ) + 2) ^ 2 < |z.im|) (h' : z.re ≤ 1 / ((k : ℝ) + 1)) :
    z ∈ removedDiscs := mem_of_re_le k h' h
  have hdisc (z : ℂ) (h : ‖z - ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖ ≤ 1 / ((k : ℝ) + 2) ^ 2) :
    z ∉ removedDiscs := fun hz => (hz k).not_ge h
  rw [show 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) by ring]
  generalize 1 / ((k : ℝ) + 2) ^ 2 = r at *
  generalize 1 / ((k : ℝ) + 1) = c at *
  have hc : 0 < c := hr.trans hrc
  -- The height of the point `q` above the centre `c`.
  obtain ⟨h, hh0, hh⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = r ^ 2 * (1 + r ^ 2 / c ^ 2) :=
    ⟨√(r ^ 2 * (1 + r ^ 2 / c ^ 2)), sqrt_pos.2 (by positivity), sq_sqrt (by positivity)⟩
  have hx : 0 < r ^ 2 / c ^ 2 := by positivity
  have hx1 : r ^ 2 / c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hrh : r < h := by nlinarith [mul_pos (pow_pos hr 2) hx]
  have hh2 : h < 2 * c := by nlinarith [mul_lt_mul_of_pos_left hx1 (pow_pos hr 2)]
  let q : removedDiscs := ⟨⟨c, h⟩, hcont _ (by rwa [abs_of_pos hh0]) le_rfl⟩
  let w : removedDiscs := ⟨⟨0, h⟩, mem_of_re_nonpos le_rfl⟩
  refine ⟨q, ?_, fun hsub => ?_⟩
  · have h1 : intrinsicEDist ⟨0, zero_mem_removedDiscs⟩ w ≤ ENNReal.ofReal h := by
      refine (intrinsicEDist_le_of_segment_subset fun v hv => ?_).trans_eq ?_
      · obtain ⟨t, -, hre, -⟩ := im_of_mem_segment hv
        refine mem_of_re_nonpos ?_
        change v.re = 0 + t * (0 - 0) at hre
        rw [hre]; simp
      · rw [edist_dist, dist_eq_norm, zero_sub, norm_neg, Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        change √(0 ^ 2 + h ^ 2) = h
        rw [zero_pow two_ne_zero, zero_add, sqrt_sq hh0.le]
    have h2 : intrinsicEDist w q ≤ ENNReal.ofReal c := by
      refine (intrinsicEDist_le_of_segment_subset fun v hv => ?_).trans_eq ?_
      · obtain ⟨t, ht, hre, him⟩ := im_of_mem_segment hv
        change v.re = 0 + t * (c - 0) at hre
        change v.im = h + t * (h - h) at him
        refine hcont v ?_ ?_
        · rw [him, sub_self, mul_zero, add_zero, abs_of_pos hh0]; exact hrh
        · rw [hre]; nlinarith [ht.2]
      · rw [edist_dist, dist_comm, dist_eq_norm, Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        change √((c - 0) ^ 2 + (h - h) ^ 2) = c
        rw [sub_zero, sub_self, zero_pow two_ne_zero, add_zero, sqrt_sq hc.le]
    refine (intrinsicEDist_triangle _ w _).trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add hh0.le hc.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · -- The foot of the perpendicular from the centre to the line through `0` and `q`.
    have hD : 0 < c ^ 2 + h ^ 2 := by positivity
    have hs : (⟨c ^ 2 / (c ^ 2 + h ^ 2) * c, c ^ 2 / (c ^ 2 + h ^ 2) * h⟩ : ℂ) ∈
        segment ℝ (0 : ℂ) q := by
      rw [segment_eq_image']
      refine ⟨c ^ 2 / (c ^ 2 + h ^ 2), ⟨by positivity, (div_le_one hD).2 (by nlinarith)⟩, ?_⟩
      generalize c ^ 2 / (c ^ 2 + h ^ 2) = T
      apply Complex.ext <;> simp [q]
    refine hdisc _ ?_ (hsub hs)
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    refine sqrt_le_iff.2 ⟨hr.le, ?_⟩
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have e1 : (c ^ 2 / (c ^ 2 + h ^ 2) * c - c) ^ 2 + (c ^ 2 / (c ^ 2 + h ^ 2) * h) ^ 2 =
        c ^ 2 * h ^ 2 / (c ^ 2 + h ^ 2) := by
      field_simp
      ring
    have e2 : c ^ 2 * h ^ 2 = r ^ 2 * (c ^ 2 + r ^ 2) := by
      rw [hh]; field_simp
    rw [e1, div_le_iff₀ hD, e2]
    have : r ^ 2 ≤ h ^ 2 := by nlinarith
    gcongr

/-- **The plane without the discs does not have curvature at most `κ`** for its length metric, for
any `κ`. -/
theorem not_curvatureLE_removedDiscs {Y : Type*} [MetricSpace Y] (e : Y ≃ removedDiscs)
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) (κ : ℝ) : ¬CurvatureLE κ Y := by
  intro hY
  let o : Y := e.symm ⟨0, zero_mem_removedDiscs⟩
  have ho : e o = ⟨0, zero_mem_removedDiscs⟩ := e.apply_symm_apply _
  obtain ⟨U, hU, hc⟩ := hY.exists_isCATOn o
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hδ : 0 < min r (π / (√κ + 1)) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / min r (π / (√κ + 1)))
  obtain ⟨q, hq, hseg⟩ := exists_point k
  have hd : dist o (e.symm q) < min r (π / (√κ + 1)) := by
    have h1 : edist o (e.symm q) ≤ ENNReal.ofReal (3 / ((k : ℝ) + 1)) := by
      rw [he, ho, e.apply_symm_apply]; exact hq
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hk
    linarith
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  obtain ⟨γ, hγ⟩ := hc.exists_isGeodesicSegment (hrU (Metric.mem_ball_self hr))
    (hrU (Metric.mem_ball'.2 hd1)) (by
      rw [lt_div_iff₀ (by positivity)] at hd2
      linarith [dist_nonneg (x := o) (y := e.symm q)])
  refine hseg ?_
  have := segment_subset_of_isGeodesicSegment he (fun y hy => removedDiscs_mem_nhds (e y).2
    fun h => hy (by rw [← e.symm_apply_apply y]; exact congrArg e.symm (Subtype.ext h))) hγ
  rwa [ho, e.apply_symm_apply] at this

end TopComb.ModelSpaces
