module

public import TopComb.AlexandrovLimits.PointedCompactness
public import TopComb.ModelSpaces.Products
public import Mathlib.Analysis.Normed.Group.AddCircle
import TopComb.ConeCurvature.CirclesAndSegments
import TopComb.Globalization.Overview
import TopComb.MetricConvergence.Overview
import TopComb.MetricCoverings.Examples
import TopComb.MetricCoverings.LocalProperties

/-!
# Collapsing sequences

The dimension of Alexandrov spaces can become smaller in a limit (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Remark 10.7.6). If `Y` is bounded, then the products `X × cY`
converge to `X` for `c → 0`, and all of them have curvature at least `0` if `X` and `Y` do. For
circles this gives thin flat tori, which have curvature at least `0` and at most `0`, have dimension
`2` and converge to a circle.

## Main results

* `isAlexandrov_and_tendsto_scaledSpace`: the spaces `cX` have curvature at least `0`, the dimension
  of `X`, and converge to a point for `c → 0`.
* `tendsto_prod_scaledSpace`: `X × cY → X` for `c → 0`.
* `CollapsingTorus a c`: the flat torus `S × cS` for the circle `S` of length `a`;
  `CollapsingTorus.isAlexandrov`, `CollapsingTorus.curvatureLE`, `CollapsingTorus.dimH_eq`,
  `CollapsingTorus.tendsto`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.ModelSpaces Module
open scoped Topology ENNReal NNReal

namespace TopComb.AlexandrovLimits

/-! ### Shrinking spaces -/

/-- **Shrinking spaces collapse to a point** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 10.7.6): for a bounded Alexandrov space `X` of curvature at least `0` the
spaces `cX`, `c ≠ 0`, are Alexandrov spaces of curvature at least `0` with the dimension of `X`, and
they converge to a point for `c → 0`. -/
theorem isAlexandrov_and_tendsto_scaledSpace (X : Type*) [MetricSpace X] [Nonempty X]
    [BoundedSpace X] [H : IsAlexandrov 0 X] :
    (∀ (c : ℝ) [NeZero c], IsAlexandrov 0 (ScaledSpace c X) ∧
      dimH (univ : Set (ScaledSpace c X)) = dimH (univ : Set X)) ∧
      Tendsto (fun c : ℝ => correspondenceEGHDist (ScaledSpace c X) PUnit) (𝓝 0) (𝓝 0) :=
  ⟨fun c _ => ⟨by simpa using H.scaledSpace c, dimH_scaledSpace X c⟩,
    tendsto_scaledSpace_nhds_zero X⟩

/-- **Products with a shrinking factor**: if `Y` is bounded and nonempty, then `X × cY` converges to
`X` for `c → 0`. -/
theorem tendsto_prod_scaledSpace (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [BoundedSpace Y] [Nonempty Y] :
    Tendsto (fun c : ℝ => correspondenceEGHDist (WithLp 2 (X × ScaledSpace c Y)) X) (𝓝 0)
      (𝓝 0) := by
  refine tendsto_correspondenceEGHDist_iff.2 fun ε hε => ?_
  have h : Tendsto (fun c : ℝ => |c| * diam (univ : Set Y)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun c : ℝ => |c| * diam (univ : Set Y) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h.eventually_le_const hε] with c hc
  refine ⟨fun z => z.fst, Function.Surjective.isApproxIsometry (fun x =>
    ⟨WithLp.toLp 2 (x, toScaled c (Classical.arbitrary Y)), rfl⟩) hε.le fun z w => ?_⟩
  have h1 : dist z.snd w.snd ≤ ε := by
    rw [dist_scaledSpace]
    exact (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (Bornology.IsBounded.all univ)
      (mem_univ _) (mem_univ _)) (abs_nonneg c)).trans hc
  have h2 : dist z.fst w.fst ≤ dist z w := by
    rw [dist_prod_eq]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist z.snd w.snd)])
  have h3 : dist z w ≤ dist z.fst w.fst + dist z.snd w.snd := by
    rw [dist_prod_eq]
    exact sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [mul_nonneg (dist_nonneg (x := z.fst) (y := w.fst))
        (dist_nonneg (x := z.snd) (y := w.snd))]⟩
  rw [abs_le]
  constructor <;> linarith

/-! ### Dimension of quotients of normed spaces -/

/-- If a map of a finite-dimensional normed space `E` onto `Z` does not increase distances and
preserves the distances in a set with interior points, then `Z` has the dimension of `E`. -/
theorem dimH_univ_eq_finrank_of_isometryOn {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace Z] {f : E → Z} (hf : LipschitzWith 1 f)
    (hs : Function.Surjective f) {U : Set E} (hU : (interior U).Nonempty)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y) :
    dimH (univ : Set Z) = finrank ℝ E := by
  refine le_antisymm ?_ ?_
  · rw [← hs.range_eq, ← image_univ, ← dimH_univ_eq_finrank E]
    exact hf.dimH_image_le _
  · have h1 : Isometry fun x : U => f x := Isometry.of_dist_eq fun x y => h x x.2 y y.2
    have h2 := h1.dimH_image univ
    have h3 := (isometry_subtype_coe (s := U)).dimH_image univ
    rw [image_univ, Subtype.range_coe, dimH_of_nonempty_interior hU] at h3
    rw [h3, ← h2]
    exact dimH_mono (subset_univ _)

/-! ### Curvature of circles and of scaled spaces -/

/-- If `X` has curvature at most `0`, then so has `cX`. -/
theorem curvatureLE_zero_scaledSpace {X : Type*} [PseudoMetricSpace X] [h : CurvatureLE 0 X] {c : ℝ}
    (hc : c ≠ 0) : CurvatureLE 0 (ScaledSpace c X) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, h1⟩ := h.exists_isCATOn ((toScaled c).symm x)
  refine ⟨toScaled c '' U, ?_, ?_⟩
  · have := (scaledHomeomorph (X := X) hc).isOpenMap.image_mem_nhds hU
    simpa using this
  · have := h1.image (abs_pos.2 hc) (dist_toScaled c) (toScaled c).surjective
    rwa [zero_div] at this

section Circle

variable (a : ℝ) [ha : Fact (0 < a)]

/-- A circle has curvature at most `0`, since it is locally isometric to the line. -/
theorem curvatureLE_zero_addCircle : CurvatureLE 0 (AddCircle a) :=
  ((MetricCoverings.isLocalIsometry_addCircle_mk a).curvatureLE_iff
    QuotientAddGroup.mk_surjective 0).1 inferInstance

/-- A circle is an Alexandrov space of curvature at least `0`. -/
theorem isAlexandrov_zero_addCircle : IsAlexandrov 0 (AddCircle a) := by
  have := Globalization.isGeodesicSpace_addCircle ha.out
  have := Globalization.curvatureGE_addCircle ha.out 0
  exact Globalization.isAlexandrov_of_curvatureGE_of_nonpos le_rfl

omit ha in
private theorem lipschitzWith_addCircle_mk : LipschitzWith 1 ((↑) : ℝ → AddCircle a) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

/-- A circle has dimension `1`. -/
theorem dimH_univ_addCircle : dimH (univ : Set (AddCircle a)) = 1 := by
  have h0 := ha.out
  have h := dimH_univ_eq_finrank_of_isometryOn (lipschitzWith_addCircle_mk a)
    QuotientAddGroup.mk_surjective (U := Icc 0 (a / 2))
    (by rw [interior_Icc]; exact nonempty_Ioo.2 (by positivity)) fun s hs t ht => by
      rw [ConeCurvature.dist_addCircle_of_le h0, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  simpa using h

end Circle

/-! ### Thin flat tori -/

/-- The **flat torus** `S × cS`, where `S` is the circle of length `a`. -/
abbrev CollapsingTorus (a c : ℝ) : Type := WithLp 2 (AddCircle a × ScaledSpace c (AddCircle a))

namespace CollapsingTorus

variable (a : ℝ) [ha : Fact (0 < a)] (c : ℝ) [hc : NeZero c]

omit hc in
/-- The thin tori are compact. -/
instance : CompactSpace (CollapsingTorus a c) :=
  (WithLp.equiv 2 (AddCircle a × ScaledSpace c (AddCircle a))).symm.surjective.compactSpace
    (WithLp.prod_continuous_toLp 2 _ _)

/-- The thin tori are Alexandrov spaces of curvature at least `0`. -/
theorem isAlexandrov : IsAlexandrov 0 (CollapsingTorus a c) := by
  have h1 := isAlexandrov_zero_addCircle a
  have h2 : IsAlexandrov 0 (ScaledSpace c (AddCircle a)) := by simpa using h1.scaledSpace c
  exact isAlexandrov_prod _ _ le_rfl

/-- The thin tori have curvature at most `0`. -/
theorem curvatureLE : CurvatureLE 0 (CollapsingTorus a c) := by
  have := curvatureLE_zero_addCircle a
  have := curvatureLE_zero_scaledSpace (X := AddCircle a) hc.out
  exact curvatureLE_prod _ _ le_rfl

/-- The thin tori have dimension `2`. -/
theorem dimH_eq : dimH (univ : Set (CollapsingTorus a c)) = 2 := by
  have h0 := ha.out
  have hc0 : 0 < |c| := abs_pos.2 hc.out
  let f (x : WithLp 2 (ℝ × ℝ)) : CollapsingTorus a c :=
    WithLp.toLp 2 ((x.fst : AddCircle a), toScaled c ((x.snd / c : ℝ) : AddCircle a))
  have hd (x y : WithLp 2 (ℝ × ℝ)) : dist (f x) (f y) =
      √(dist (x.fst : AddCircle a) y.fst ^ 2 +
        (|c| * dist ((x.snd / c : ℝ) : AddCircle a) ((y.snd / c : ℝ) : AddCircle a)) ^ 2) := by
    rw [dist_prod_eq, ← dist_toScaled]; rfl
  have hq (s t : ℝ) : |c| * |s / c - t / c| = |s - t| := by
    rw [← sub_div, abs_div, mul_div_cancel₀ _ hc0.ne']
  have hle (s t : ℝ) : dist (s : AddCircle a) t ≤ |s - t| := by
    have := (lipschitzWith_addCircle_mk a).dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
  have hL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, hd, dist_prod_eq, Real.dist_eq, Real.dist_eq]
    have h1 := hle x.fst y.fst
    have h2 := mul_le_mul_of_nonneg_left (hle (x.snd / c) (y.snd / c)) hc0.le
    rw [hq] at h2
    gcongr
  have hs : Function.Surjective f := fun z => by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective z.fst
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ((toScaled c).symm z.snd)
    refine ⟨WithLp.toLp 2 (s, t * c), ?_⟩
    refine (WithLp.equiv 2 _).injective (Prod.ext hs ?_)
    change toScaled c ((t * c / c : ℝ) : AddCircle a) = z.snd
    rw [mul_div_cancel_right₀ _ hc.out]
    exact (Equiv.eq_symm_apply _).1 ht
  set r := min (a / 4) (|c| * a / 4)
  have hr : 0 < r := by positivity
  have h := dimH_univ_eq_finrank_of_isometryOn hL hs (U := ball 0 r)
    (by rw [isOpen_ball.interior_eq]; exact ⟨0, mem_ball_self hr⟩) fun x hx y hy => by
      have key (z : WithLp 2 (ℝ × ℝ)) (hz : z ∈ ball 0 r) : |z.fst| < r ∧ |z.snd| < r := by
        rw [mem_ball, dist_prod_eq, sqrt_lt' hr] at hz
        simp only [WithLp.zero_fst, WithLp.zero_snd, Real.dist_eq, sub_zero] at hz
        exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg |z.snd|, sq_abs z.fst]) hr.le,
          abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg |z.fst|, sq_abs z.snd]) hr.le⟩
      obtain ⟨x1, x2⟩ := key x hx
      obtain ⟨y1, y2⟩ := key y hy
      have r1 : r ≤ a / 4 := min_le_left _ _
      have r2 : r ≤ |c| * a / 4 := min_le_right _ _
      have e1 : |x.fst - y.fst| ≤ a / 2 := by linarith [abs_sub x.fst y.fst]
      have e2 : |x.snd / c - y.snd / c| ≤ a / 2 := by
        refine le_of_mul_le_mul_left ?_ hc0
        rw [hq]
        linarith [abs_sub x.snd y.snd]
      rw [hd, dist_prod_eq, ConeCurvature.dist_addCircle_of_le h0 e1,
        ConeCurvature.dist_addCircle_of_le h0 e2, hq, Real.dist_eq, Real.dist_eq]
  have h2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq]; simp
  rw [h, h2]
  norm_num

omit hc in
/-- **Thin flat tori collapse to a circle** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 10.7.6): the tori `S × cS` converge to the circle `S` for `c → 0`. -/
theorem tendsto : Tendsto (fun c : ℝ => correspondenceEGHDist (CollapsingTorus a c) (AddCircle a))
    (𝓝 0) (𝓝 0) :=
  tendsto_prod_scaledSpace (AddCircle a) (AddCircle a)

end CollapsingTorus

end TopComb.AlexandrovLimits
