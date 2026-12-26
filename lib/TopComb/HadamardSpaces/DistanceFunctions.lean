module

public import TopComb.HadamardSpaces.ConvexFunctions
public import TopComb.LengthSpaces.ConvexRegions
public import TopComb.NormalBalls.Basic
import Mathlib.Tactic.Ring

/-!
# Convex distance functions in spaces of nonpositive curvature

Let `X` be a CAT(0) space (`TauCeti.IsCATZeroSpace`), except where another space is named. Neither
completeness nor local compactness is needed here.

* `dist_eq_of_isConstSpeedGeodesicOn`: every local geodesic is a shortest path.
* `isConvexRegion_of_isNormalRegion`: normal balls of nonpositive curvature are convex regions.
* `convexOn_dist_of_isConstSpeedGeodesicOn`: the distance between two geodesics of constant speed is
  a convex function of the parameter; `convexOn_dist_of_isConvexRegion` is the version for geodesics
  in a convex region of an arbitrary space.
* `isGeodConvexFun_dist`, `isGeodConvexFun_infDist`, `isGeodConvexFun_displacement`: the distance
  from a point, the distance from a convex set and the displacement function of an isometry are
  convex.
* `isGeodConvexFun_dist_sq`, `isCATZeroSpace_iff_dist_sq`: the square of the distance from a point
  is `2`-convex, and this property characterizes the CAT(0) spaces among the geodesic spaces.
* `isGeodConvex_isMinOn_displacement`: the set of the points with minimal displacement is convex.

Compare Section 9.2.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.NormalBalls
open scoped Topology

namespace TopComb.HadamardSpaces

/-! ### Geodesics in a convex region -/

/-- **The distance between two geodesics in a convex region is convex**, for geodesics of constant
speed that are parametrized on the same interval. -/
theorem convexOn_dist_of_isConvexRegion {X : Type*} [MetricSpace X] {U : Set X}
    (hU : IsConvexRegion U) {a b : ℝ} {α β : ℝ → X} {s : Set ℝ} (hs : s.OrdConnected)
    (hα : IsConstSpeedGeodesicOn a α s) (hβ : IsConstSpeedGeodesicOn b β s) (hαU : MapsTo α s U)
    (hβU : MapsTo β s U) : ConvexOn ℝ s fun t => dist (α t) (β t) := by
  refine convexOn_of_locally hs fun t ht => ?_
  obtain ⟨ε, hε, h1⟩ := hα t ht
  obtain ⟨η, hη, h2⟩ := hβ t ht
  have hm : 0 < min ε η := lt_min hε hη
  have hsub1 : s ∩ Ioo (t - min ε η) (t + min ε η) ⊆ s ∩ Ioo (t - ε) (t + ε) :=
    inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith [min_le_left ε η])
      (by linarith [min_le_left ε η]))
  have hsub2 : s ∩ Ioo (t - min ε η) (t + min ε η) ⊆ s ∩ Ioo (t - η) (t + η) :=
    inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith [min_le_right ε η])
      (by linarith [min_le_right ε η]))
  refine ⟨min ε η, hm, convexOn_of_forall_lt (hs.inter ordConnected_Ioo)
    fun u hu v hv _ r hr => ?_⟩
  exact hU.dist_le _ (hαU hu.1) _ (hαU hv.1) _ (hβU hu.1) _ (hβU hv.1) _ _
    (isGeodesicSegment_of_dist_eq (hs.inter ordConnected_Ioo) h1 (hsub1 hu) (hsub1 hv))
    (isGeodesicSegment_of_dist_eq (hs.inter ordConnected_Ioo) h2 (hsub2 hu) (hsub2 hv)) r hr

variable {X : Type*} [MetricSpace X]

/-- **Normal regions of nonpositive curvature are convex regions**: the distance between two
geodesic segments in such a region is convex. -/
theorem isConvexRegion_of_isNormalRegion {U : Set X} (hU : IsNormalRegion 0 U) :
    IsConvexRegion U where
  exists_isGeodesicSegment _ hx _ hy := hU.exists_isGeodesicSegment hx hy
  mem_of_between _ hx _ hy _ hm := hU.isGeodConvex hx hy hm
  dist_le a ha b hb a' ha' b' hb' σ τ hσ hτ t ht := by
    have : IsCATZeroSpace U := isCATSpace_zero_iff.1 hU.isCATSpace
    obtain ⟨σ', hσ', e⟩ := exists_isGeodesicSegment_subtype hU.isGeodConvex
      (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hσ
    obtain ⟨τ', hτ', e'⟩ := exists_isGeodesicSegment_subtype hU.isGeodConvex
      (x := ⟨a', ha'⟩) (y := ⟨b', hb'⟩) hτ
    rw [← e t ht, ← e' t ht]
    exact dist_apply_apply_le hσ' hτ' ht

/-- A CAT(0) space is a convex region of itself. -/
theorem isConvexRegion_univ [IsCATZeroSpace X] : IsConvexRegion (univ : Set X) where
  exists_isGeodesicSegment x _ y _ := IsGeodesicSpace.exists_isGeodesicSegment x y
  mem_of_between _ _ _ _ _ _ := mem_univ _
  dist_le _ _ _ _ _ _ _ _ _ _ hσ hτ _ ht := dist_apply_apply_le hσ hτ ht

/-- **The distance between two geodesics in a CAT(0) space is convex** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 9.2.13): for geodesics `α` and `β` of
constant speed on the same interval, `t ↦ d(α t, β t)` is a convex function. -/
theorem convexOn_dist_of_isConstSpeedGeodesicOn [IsCATZeroSpace X] {a b : ℝ} {α β : ℝ → X}
    {s : Set ℝ} (hs : s.OrdConnected) (hα : IsConstSpeedGeodesicOn a α s)
    (hβ : IsConstSpeedGeodesicOn b β s) : ConvexOn ℝ s fun t => dist (α t) (β t) :=
  convexOn_dist_of_isConvexRegion isConvexRegion_univ hs hα hβ (mapsTo_univ _ _) (mapsTo_univ _ _)

/-- **Geodesics in a CAT(0) space are shortest paths**: for a geodesic of constant speed `c` on an
interval, `d(γ u, γ v) = c |u - v|` for all parameters `u` and `v`. -/
theorem dist_eq_of_isConstSpeedGeodesicOn [IsCATZeroSpace X] {c : ℝ} {γ : ℝ → X} {s : Set ℝ}
    (hs : s.OrdConnected) (hγ : IsConstSpeedGeodesicOn c γ s) :
    ∀ u ∈ s, ∀ v ∈ s, dist (γ u) (γ v) = c * |u - v| := by
  have main : ∀ u ∈ s, ∀ v ∈ s, u < v → dist (γ u) (γ v) = c * (v - u) := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ s := hs.out hu hv
    have h1 := convexOn_dist_of_isConstSpeedGeodesicOn hs (isConstSpeedGeodesicOn_const (γ u) s) hγ
    refine le_antisymm ?_ ?_
    · -- the upper bound holds up to `v` because the local distances add up
      have h2 : ∀ t ∈ Icc u v, ∃ ε > 0, ∀ w ∈ Icc u v, |w - t| < ε →
          dist (γ w) (γ t) = c * |w - t| := by
        intro t ht
        obtain ⟨ε, hε, h⟩ := hγ t (hsub ht)
        refine ⟨ε, hε, fun w hw hwt => h w ⟨hsub hw, ?_, ?_⟩ t ⟨hsub ht, ?_, ?_⟩⟩ <;>
          linarith [(abs_lt.1 hwt).1, (abs_lt.1 hwt).2]
      have hcont : ContinuousOn γ (Icc u v) := fun t ht => by
        obtain ⟨ε, hε, h⟩ := h2 t ht
        have h3 : Tendsto (fun w => c * |w - t|) (𝓝[Icc u v] t) (𝓝 0) := by
          have : Continuous fun w => c * |w - t| := by fun_prop
          simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
        refine tendsto_iff_dist_tendsto_zero.2 (h3.congr' ?_)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)] with w hw hwt
        exact (h w hw hwt).symm
      have hclosed : IsClosed ({t | dist (γ u) (γ t) ≤ c * (t - u)} ∩ Icc u v) := by
        rw [inter_comm]
        have h3 : ContinuousOn (fun t => dist (γ u) (γ t)) (Icc u v) :=
          (continuous_const.dist continuous_id).comp_continuousOn hcont
        have h4 : ContinuousOn (fun t => c * (t - u)) (Icc u v) := by fun_prop
        exact isClosed_Icc.isClosed_le h3 h4
      refine hclosed.Icc_subset_of_forall_mem_nhdsWithin (a := u) (b := v) (by simp) ?_
        ⟨huv.le, le_rfl⟩
      rintro t ⟨ht : dist (γ u) (γ t) ≤ c * (t - u), ht'⟩
      obtain ⟨ε, hε, h⟩ := h2 t ⟨ht'.1, ht'.2.le⟩
      filter_upwards [Ioo_mem_nhdsGT (lt_min ht'.2 (lt_add_of_pos_right t hε))] with w hw
      have hwv := hw.2.trans_le (min_le_left _ _)
      have hwε := hw.2.trans_le (min_le_right _ _)
      have := h w ⟨ht'.1.trans hw.1.le, hwv.le⟩
        (by rw [abs_of_pos (sub_pos.2 hw.1)]; linarith)
      rw [abs_of_pos (sub_pos.2 hw.1), dist_comm] at this
      have h4 := dist_triangle (γ u) (γ t) (γ w)
      change dist (γ u) (γ w) ≤ c * (w - u)
      linarith
    · -- the lower bound: the convex function `t ↦ d(γ u, γ t)` has slope `c` at `u`
      obtain ⟨ε, hε, h⟩ := hγ u hu
      set r := min (1 / 2) (ε / 2 / (v - u)) with hr
      have hvu : 0 < v - u := sub_pos.2 huv
      have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
      have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hr2 : r * (v - u) ≤ ε / 2 := (le_div_iff₀ hvu).1 (min_le_right _ _)
      have hw : u + r * (v - u) ∈ Icc u v := by
        constructor <;> nlinarith
      have h3 := h1.apply_add_mul_le hu hv ⟨hr0.le, hr1⟩
      rw [h u ⟨hu, by linarith, by linarith⟩ _ ⟨hsub hw, by nlinarith, by linarith⟩, dist_self,
        mul_zero, zero_add, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)] at h3
      exact le_of_mul_le_mul_left (by linarith) hr0
  intro u hu v hv
  rcases lt_trichotomy u v with h | rfl | h
  · rw [main u hu v hv h, abs_sub_comm, abs_of_pos (sub_pos.2 h)]
  · simp
  · rw [dist_comm, main v hv u hu h, abs_of_pos (sub_pos.2 h)]

variable [IsCATZeroSpace X]

/-! ### Convex functions -/

/-- **The distance from a point is a convex function** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Corollary 9.2.14). -/
theorem isGeodConvexFun_dist (p : X) : IsGeodConvexFun 0 (dist p) :=
  isGeodConvexFun_zero_iff.2 fun _ _ _ hγ _ ht => by
    simpa only [dist_self, mul_zero, add_zero] using
      dist_apply_apply_le (isGeodesicSegment_const p) hγ ht

/-- **The distance from a convex set is a convex function** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 9.2.15). The set need not be closed, and the space need
not be locally compact. For the empty set `infDist` is zero. -/
theorem isGeodConvexFun_infDist {C : Set X} (hC : IsGeodConvex C) :
    IsGeodConvexFun 0 fun x => infDist x C :=
  isGeodConvexFun_zero_iff.2 fun x y γ hγ t ht => by
    simpa only [zero_add, sub_zero, mul_one, hγ.source, hγ.target] using
      (convexOn_infDist_apply hγ hC).apply_add_mul_le (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) ht

/-- **The displacement function of an isometry is convex** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 9.2.16). The isometry need not be surjective. -/
theorem isGeodConvexFun_displacement {i : X → X} (hi : Isometry i) :
    IsGeodConvexFun 0 fun x => dist x (i x) :=
  isGeodConvexFun_zero_iff.2 fun _ _ _ hγ _ ht => dist_apply_apply_le hγ (hγ.comp_isometry hi) ht

/-- **The square of the distance from a point is `2`-convex** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Theorem 9.2.19). -/
theorem isGeodConvexFun_dist_sq (p : X) : IsGeodConvexFun 2 fun x => dist p x ^ 2 :=
  isGeodConvexFun_iff.2 fun _ _ _ hγ _ ht => by linarith [hγ.dist_sq_le p ht]

/-- Closed neighbourhoods of a convex set are convex. -/
theorem isGeodConvex_infDist_le {C : Set X} (hC : IsGeodConvex C) (r : ℝ) :
    IsGeodConvex {x | infDist x C ≤ r} := (isGeodConvexFun_infDist hC).isGeodConvex_le r

/-- The points that an isometry moves by at most `r` form a convex set. -/
theorem isGeodConvex_displacement_le {i : X → X} (hi : Isometry i) (r : ℝ) :
    IsGeodConvex {x | dist x (i x) ≤ r} := (isGeodConvexFun_displacement hi).isGeodConvex_le r

/-- **The set of the points with minimal displacement is convex.** -/
theorem isGeodConvex_isMinOn_displacement {i : X → X} (hi : Isometry i) :
    IsGeodConvex {x | IsMinOn (fun x => dist x (i x)) univ x} :=
  (isGeodConvexFun_displacement hi).isGeodConvex_isMinOn

omit [IsCATZeroSpace X] in
/-- The set of the points with minimal displacement is closed. -/
theorem isClosed_isMinOn_displacement {i : X → X} (hi : Isometry i) :
    IsClosed {x | IsMinOn (fun x => dist x (i x)) univ x} := by
  have : {x | IsMinOn (fun x => dist x (i x)) univ x} =
      ⋂ y, {x | dist x (i x) ≤ dist y (i y)} := by
    ext x
    simp only [mem_iInter]
    exact ⟨fun h y => h (mem_univ y), fun h y _ => h y⟩
  rw [this]
  exact isClosed_iInter fun y =>
    isClosed_le (continuous_id.dist hi.continuous) continuous_const

omit [IsCATZeroSpace X] in
/-- An isometry `g` that commutes with `i` maps the points with minimal displacement by `i` to such
points. -/
theorem isMinOn_displacement_of_commute {i g : X → X} (hg : Isometry g)
    (h : ∀ x, g (i x) = i (g x)) {x : X} (hx : IsMinOn (fun x => dist x (i x)) univ x) :
    IsMinOn (fun x => dist x (i x)) univ (g x) := fun y hy => by
  change dist (g x) (i (g x)) ≤ dist y (i y)
  rw [← h, hg.dist_eq]
  exact hx hy

omit [IsCATZeroSpace X] in
/-- **CAT(0) spaces are the geodesic spaces in which the squares of the distances from points are
`2`-convex** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 9.2.19). -/
theorem isCATZeroSpace_iff_dist_sq [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔ ∀ p : X, IsGeodConvexFun 2 fun x => dist p x ^ 2 := by
  refine ⟨fun _ => isGeodConvexFun_dist_sq, fun h =>
    { toIsGeodesicSpace := ‹_›, dist_sq_le_of_dist_eq_half := fun h1 h2 z => ?_ }⟩
  linarith [(h z).le_of_midpoint h1 h2]

end TopComb.HadamardSpaces
