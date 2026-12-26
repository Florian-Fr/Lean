module

public import TopComb.Discontinuity.AngularSphere
public import TopComb.LengthSpaceLimits.RemovedSets
import Mathlib.Analysis.Real.Pi.Bounds
import TopComb.AlexandrovSpaces.Spheres
import TopComb.MetricConvergence.GromovHausdorffDistance
import TopComb.MetricGluing.IntrinsicSpace

/-!
# Spheres with a small ball removed

The unit sphere of a Euclidean space `E`, with the angular metric, minus an open ball of radius `r`,
with its inner metric. If the sphere has dimension at least `2`, then these spaces converge to the
sphere for `r → 0`: two points of the boundary of the ball are joined by a curve of length at most
`5 r` in the boundary. For the circle they do not converge to the circle: they are segments of
length `2π - 2r`, and the diameter of the circle is `π`.

## Main results

* `tendsto_sphere_ballComplement`: convergence in dimension at least two.
* `not_tendsto_circle_ballComplement`: no convergence for the circle.
* `exists_metricSpace_sphere_ballComplement`: the inner metric is finite.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.2.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.Discontinuity
  InnerProductGeometry Module
open scoped ENNReal RealInnerProductSpace Real

namespace TopComb.LengthSpaceLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Small circles and spheres -/

section Parallel

variable (p : AngSphere E) (r : ℝ)

/-- The points at distance `r` from `p`, parametrized by the directions at `p`. -/
noncomputable def parallel (u : AngSphere (ℝ ∙ (p : E))ᗮ) : AngSphere E :=
  ⟨Real.cos r • (p : E) + Real.sin r • ((u : (ℝ ∙ (p : E))ᗮ) : E), by
    have h1 : ⟪Real.cos r • (p : E), Real.sin r • ((u : (ℝ ∙ (p : E))ᗮ) : E)⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 (u : (ℝ ∙ (p : E))ᗮ).2]
      simp
    have h2 : ‖((u : (ℝ ∙ (p : E))ᗮ) : E)‖ = 1 := AngSphere.coe_norm u
    have h3 := norm_add_sq_real (Real.cos r • (p : E)) (Real.sin r • ((u : (ℝ ∙ (p : E))ᗮ) : E))
    rw [h1, norm_smul, norm_smul, h2, AngSphere.coe_norm, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, mul_zero, add_zero, Real.cos_sq_add_sin_sq] at h3
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3⟩

variable {r}

theorem coe_parallel (u : AngSphere (ℝ ∙ (p : E))ᗮ) :
    (parallel p r u : E) = Real.cos r • (p : E) + Real.sin r • ((u : (ℝ ∙ (p : E))ᗮ) : E) := rfl

theorem dist_parallel (h0 : 0 ≤ r) (hπ : r ≤ π) (u : AngSphere (ℝ ∙ (p : E))ᗮ) :
    dist (parallel p r u) p = r := by
  rw [AngSphere.dist_eq_arccos, coe_parallel, inner_add_left, inner_smul_left, inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (u : (ℝ ∙ (p : E))ᗮ).2,
    real_inner_self_eq_norm_sq, AngSphere.coe_norm]
  simpa using Real.arccos_cos h0 hπ

/-- The parametrization of the points at distance `r` is Lipschitz with a constant that is
proportional to `r`. -/
theorem dist_parallel_parallel_le (h0 : 0 ≤ r) (hπ : r ≤ π) (u v : AngSphere (ℝ ∙ (p : E))ᗮ) :
    dist (parallel p r u) (parallel p r v) ≤ π / 2 * r * dist u v := by
  have h1 := AngSphere.angle_le_mul_chord (parallel p r u).toSphere (parallel p r v).toSphere
  have h2 : dist (parallel p r u).toSphere (parallel p r v).toSphere =
      Real.sin r * dist u.toSphere v.toSphere := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, AngSphere.coe_toSphere,
      AngSphere.coe_toSphere, coe_parallel, coe_parallel, dist_add_left, dist_smul₀,
      Real.norm_eq_abs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)]
    rfl
  rw [h2] at h1
  refine (AngSphere.dist_eq_angle _ _).trans_le (h1.trans ?_)
  rw [mul_assoc]
  have h3 := AngSphere.chord_le_angle u.toSphere v.toSphere
  have h4 : 0 ≤ dist u.toSphere v.toSphere := dist_nonneg
  gcongr
  · exact Real.sin_le h0
  · exact h3

/-- Every point at distance `r ∈ (0, π)` from `p` is in the image of the parametrization. -/
theorem exists_parallel_eq (h0 : 0 < r) (hπ : r < π) {x : AngSphere E} (hx : dist x p = r) :
    ∃ u, parallel p r u = x := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 : ⟪(x : E), (p : E)⟫ = Real.cos r := by
    rw [← hx, AngSphere.dist_eq_angle, ← inner_eq_cos_angle_of_norm_eq_one x.coe_norm p.coe_norm]
  set w : E := (x : E) - Real.cos r • (p : E) with hw
  have h2 : w ∈ (ℝ ∙ (p : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hw, inner_sub_left, inner_smul_left, h1,
      real_inner_self_eq_norm_sq, p.coe_norm]
    simp
  have h3 : ‖w‖ = Real.sin r := by
    have h4 := norm_sub_sq_real (x : E) (Real.cos r • (p : E))
    rw [inner_smul_right, h1, norm_smul, p.coe_norm, x.coe_norm, mul_one, Real.norm_eq_abs, sq_abs,
      ← hw] at h4
    refine (sq_eq_sq₀ (norm_nonneg _) hs.le).1 ?_
    rw [h4, Real.sin_sq]
    ring
  refine ⟨⟨(Real.sin r)⁻¹ • ⟨w, h2⟩, ?_⟩, AngSphere.ext ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, ← Submodule.norm_coe, h3, Real.norm_eq_abs, abs_inv,
      abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  · change Real.cos r • (p : E) + Real.sin r • ((Real.sin r)⁻¹ • w) = x
    rw [smul_inv_smul₀ hs.ne', hw, add_sub_cancel]

end Parallel

/-! ### Spheres of dimension at least two -/

section Sphere

variable [FiniteDimensional ℝ E]

/-- The dimension of the space of directions at a point of the sphere. -/
theorem finrank_orthogonal_angSphere (p : AngSphere E) :
    finrank ℝ (ℝ ∙ (p : E))ᗮ + 1 = finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p : E))
  rw [finrank_span_singleton p.coe_ne_zero] at h
  omega

/-- Two points of the boundary of a ball of radius `r` in a sphere of dimension at least `2` have
inner distance at most `5 r` in the complement of the ball. -/
theorem intrinsicEDist_sphere_ballComplement_le (hE : 3 ≤ finrank ℝ E) (p : AngSphere E) {r : ℝ}
    (h0 : 0 < r) (hπ : r < π) (x y : ((ball p r)ᶜ : Set (AngSphere E)))
    (hx : (x : AngSphere E) ∈ closure (ball p r)) (hy : (y : AngSphere E) ∈ closure (ball p r)) :
    intrinsicEDist x y ≤ ENNReal.ofReal (5 * r) := by
  have hd (z : ((ball p r)ᶜ : Set (AngSphere E))) (hz : (z : AngSphere E) ∈ closure (ball p r)) :
      dist (z : AngSphere E) p = r :=
    le_antisymm (mem_closedBall.1 (closure_ball_subset_closedBall hz)) (not_lt.1 z.2)
  obtain ⟨u, hu⟩ := exists_parallel_eq p h0 hπ (hd x hx)
  obtain ⟨v, hv⟩ := exists_parallel_eq p h0 hπ (hd y hy)
  have hrank : 1 < Module.rank ℝ (ℝ ∙ (p : E))ᗮ := by
    have := finrank_orthogonal_angSphere p
    rw [← finrank_eq_rank]
    exact_mod_cast (by omega : 1 < finrank ℝ (ℝ ∙ (p : E))ᗮ)
  have := AlexandrovSpaces.isGeodesicSpace_angSphere hrank
  let f : AngSphere (ℝ ∙ (p : E))ᗮ → ((ball p r)ᶜ : Set (AngSphere E)) := fun w ↦
    ⟨parallel p r w, not_lt.2 (dist_parallel p h0.le hπ.le w).ge⟩
  have hr : 0 < π / 2 * r := by positivity
  have hf : LipschitzWith (π / 2 * r).toNNReal f := LipschitzWith.of_dist_le_mul fun w w' ↦ by
    rw [Real.coe_toNNReal _ hr.le]
    exact dist_parallel_parallel_le p h0.le hπ.le w w'
  have h1 := MetricGluing.lipschitzWith_toIntrinsicSpace_comp (Real.toNNReal_pos.2 hr).ne' hf u v
  rw [Function.comp_apply, Function.comp_apply, MetricGluing.edist_toIntrinsicSpace,
    show f u = x from Subtype.ext hu, show f v = y from Subtype.ext hv] at h1
  refine h1.trans ?_
  rw [show ((π / 2 * r).toNNReal : ℝ≥0∞) = ENNReal.ofReal (π / 2 * r) from rfl, edist_dist,
    ← ENNReal.ofReal_mul hr.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := AngSphere.dist_le_pi u v
  have h3 : π < 3.15 := Real.pi_lt_d2
  have h4 : π * π ≤ 10 := by nlinarith [Real.pi_pos]
  calc π / 2 * r * dist u v ≤ π / 2 * r * π := by gcongr
    _ = π * π / 2 * r := by ring
    _ ≤ 5 * r := by gcongr; linarith

/-- Every point of a sphere of positive dimension has distance at most `2 r` from the complement of
a given ball of radius `r`. -/
theorem exists_mem_sphere_ballComplement (hE : 2 ≤ finrank ℝ E) (p : AngSphere E) {r : ℝ}
    (h0 : 0 < r) (hπ : r < π) (x : AngSphere E) : ∃ y ∈ (ball p r)ᶜ, dist y x ≤ 2 * r := by
  by_cases hx : x ∈ ball p r
  · have hE' : 0 < finrank ℝ (ℝ ∙ (p : E))ᗮ := by
      have := finrank_orthogonal_angSphere p
      omega
    have : Nontrivial (ℝ ∙ (p : E))ᗮ := finrank_pos_iff.1 hE'
    obtain ⟨w, hw⟩ := exists_norm_eq (ℝ ∙ (p : E))ᗮ zero_le_one
    let u : AngSphere (ℝ ∙ (p : E))ᗮ := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have h1 := dist_parallel p h0.le hπ.le u
    refine ⟨parallel p r u, not_lt.2 h1.ge, ?_⟩
    linarith [dist_triangle_right (parallel p r u) x p, mem_ball.1 hx]
  · exact ⟨x, hx, by rw [dist_self]; positivity⟩

/-- **Spheres with a small ball removed** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 7.5.2 (1)). Let `Y i` be the unit sphere of a Euclidean space of dimension
at least three, minus the open ball of radius `r i > 0` about `p i`, with the inner metric. If
`r i → 0`, then the spaces `Y i` converge to the sphere. -/
theorem tendsto_sphere_ballComplement (hE : 3 ≤ finrank ℝ E) {ι : Type*} {l : Filter ι}
    (p : ι → AngSphere E) {r : ι → ℝ} (h0 : ∀ i, 0 < r i) (hr : Tendsto r l (𝓝 0))
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    (e : ∀ i, Y i ≃ ((ball (p i) (r i))ᶜ : Set (AngSphere E)))
    (he : ∀ i y y', edist y y' = intrinsicEDist (e i y) (e i y')) :
    Tendsto (fun i ↦ correspondenceEGHDist (Y i) (AngSphere E)) l (𝓝 0) := by
  have := AlexandrovSpaces.isGeodesicSpace_angSphere (E := E) (by
    rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E))
  have hπ := hr.eventually_lt_const Real.pi_pos
  refine tendsto_compl_of_intrinsicEDist_le (fun i ↦ isOpen_ball) (c := fun i ↦ 5 * r i)
    (by simpa using hr.const_mul 5) ?_ ?_ e he
  · filter_upwards [hπ] with i hi using intrinsicEDist_sphere_ballComplement_le hE (p i) (h0 i) hi
  · filter_upwards [hπ] with i hi x
    obtain ⟨y, hy, hd⟩ := exists_mem_sphere_ballComplement (by omega) (p i) (h0 i) hi x
    exact ⟨y, hy, by linarith [h0 i]⟩

/-- Every point of the sphere minus an open ball about `p` is joined to `-p` by a curve in this
set. -/
theorem intrinsicEDist_sphere_ballComplement_neg_ne_top (hE : 2 ≤ finrank ℝ E) (p : AngSphere E)
    {r : ℝ} (x y : ((ball p r)ᶜ : Set (AngSphere E))) (hy : (y : AngSphere E) = -p) :
    intrinsicEDist x y ≠ ∞ := by
  have := AlexandrovSpaces.isGeodesicSpace_angSphere (E := E) (by
    rw [← finrank_eq_rank]; exact_mod_cast hE)
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x : AngSphere E) y
  have hx : r ≤ dist (x : AngSphere E) p := not_lt.1 x.2
  refine ne_top_of_le_ne_top (edist_ne_top (x : AngSphere E) y)
    ((intrinsicEDist_subtype_le zero_le_one hγ.continuousOn (fun t ht ↦ not_lt.2 (hx.trans ?_))
      hγ.source hγ.target).trans hγ.eVariationOn_eq.le)
  have h1 := hγ.dist_add_dist ht
  rw [hy, AngSphere.dist_neg_right, AngSphere.dist_neg_right] at h1
  linarith [dist_nonneg (x := (x : AngSphere E)) (y := γ t)]

/-- The inner distance of the sphere of dimension at least `1` minus an open ball is a metric. -/
theorem exists_metricSpace_sphere_ballComplement (hE : 2 ≤ finrank ℝ E) (p : AngSphere E) {r : ℝ}
    (hπ : r ≤ π) :
    ∃ m : MetricSpace ((ball p r)ᶜ : Set (AngSphere E)), ∀ x y, m.edist x y = intrinsicEDist x y :=
  ⟨@EMetricSpace.toMetricSpace _ intrinsicEMetricSpace fun x y ↦ by
    let q : ((ball p r)ᶜ : Set (AngSphere E)) := ⟨-p, not_lt.2 (hπ.trans_eq
      ((dist_comm _ _).trans (AngSphere.dist_self_neg p)).symm)⟩
    rw [intrinsicEMetricSpace_edist]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨intrinsicEDist_sphere_ballComplement_neg_ne_top hE p x q rfl, ?_⟩)
      (intrinsicEDist_triangle x q y)
    rw [intrinsicEDist_comm]
    exact intrinsicEDist_sphere_ballComplement_neg_ne_top hE p y q rfl,
    intrinsicEMetricSpace_edist⟩

end Sphere

/-! ### The circle -/

section Circle

variable [FiniteDimensional ℝ E]

/-- In the circle minus the open ball of radius `r` about `p` there are two points whose inner
distance is at least `2 (π - r)`: every curve between the two ends passes through `-p`. -/
theorem exists_le_intrinsicEDist_circle (hE : finrank ℝ E = 2) (p : AngSphere E) {r : ℝ}
    (h0 : 0 < r) (hπ : r < π) : ∃ x y : ((ball p r)ᶜ : Set (AngSphere E)),
      ENNReal.ofReal (2 * (π - r)) ≤ intrinsicEDist x y := by
  have h1 : finrank ℝ (ℝ ∙ (p : E))ᗮ = 1 := by
    have := finrank_orthogonal_angSphere p
    omega
  have : Nontrivial (ℝ ∙ (p : E))ᗮ := finrank_pos_iff (R := ℝ) |>.1 (by omega)
  obtain ⟨w, hw⟩ := exists_norm_eq (ℝ ∙ (p : E))ᗮ zero_le_one
  let u : AngSphere (ℝ ∙ (p : E))ᗮ := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hpw : ⟪(p : E), (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hww : ⟪(w : E), (w : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hw, one_pow]
  have hu : ((u : (ℝ ∙ (p : E))ᗮ) : E) = w := rfl
  have hu' : (((-u : AngSphere (ℝ ∙ (p : E))ᗮ) : (ℝ ∙ (p : E))ᗮ) : E) = -w := rfl
  refine ⟨⟨parallel p r u, not_lt.2 (dist_parallel p h0.le hπ.le u).ge⟩,
    ⟨parallel p r (-u), not_lt.2 (dist_parallel p h0.le hπ.le (-u)).ge⟩, ?_⟩
  refine le_intrinsicEDist_iff.2 fun γ ↦ ?_
  -- The curve passes through a point that is orthogonal to `w`.
  have hcont : Continuous fun t ↦ ⟪((γ t : AngSphere E) : E), (w : E)⟫ :=
    (AngSphere.continuous_coe.comp (continuous_subtype_val.comp γ.continuous)).inner
      continuous_const
  obtain ⟨t, ht⟩ : ∃ t, ⟪((γ t : AngSphere E) : E), (w : E)⟫ = 0 := by
    refine mem_range_of_exists_le_of_exists_ge hcont ⟨1, ?_⟩ ⟨0, ?_⟩
    · rw [γ.target, coe_parallel, hu', inner_add_left, inner_smul_left, inner_smul_left, hpw,
        inner_neg_left, hww]
      simpa using hs.le
    · rw [γ.source, coe_parallel, hu, inner_add_left, inner_smul_left, inner_smul_left, hpw, hww]
      simpa using hs.le
  -- This point is `-p`.
  have hneg : (γ t : AngSphere E) = -p := by
    set x : AngSphere E := (γ t : AngSphere E)
    set c := ⟪(x : E), (p : E)⟫ with hc
    have h2 : (x : E) - c • (p : E) ∈ (ℝ ∙ (p : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
        real_inner_self_eq_norm_sq, p.coe_norm, ← hc]
      simp
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' w (norm_pos_iff.1 (by
      rw [hw]; exact one_pos))).1 h1 ⟨_, h2⟩
    have ha' : a • (w : E) = (x : E) - c • (p : E) := congrArg Subtype.val ha
    have ha0 : a = 0 := by
      have := congrArg (fun z ↦ ⟪z, (w : E)⟫) ha'
      simp only [inner_smul_left, inner_sub_left, hww, hpw, ht] at this
      simpa using this
    have hx : (x : E) = c • (p : E) := by
      rw [ha0, zero_smul, eq_comm, sub_eq_zero] at ha'
      exact ha'
    have hc1 : |c| = 1 := by
      have := congrArg norm hx
      rwa [norm_smul, x.coe_norm, p.coe_norm, mul_one, Real.norm_eq_abs, eq_comm] at this
    rcases eq_or_eq_neg_of_abs_eq hc1 with h | h
    · have h5 : x = p := AngSphere.ext (by rw [hx, h, one_smul])
      have h6 : x ∉ ball p r := (γ t).2
      rw [h5] at h6
      exact absurd (mem_ball_self h0) h6
    · exact AngSphere.ext (by rw [hx, h, neg_one_smul, AngSphere.coe_neg])
  have h3 (v : AngSphere (ℝ ∙ (p : E))ᗮ) : edist (parallel p r v) (-p) =
      ENNReal.ofReal (π - r) := by
    rw [edist_dist, AngSphere.dist_neg_right, dist_parallel p h0.le hπ.le]
  have hle : ENNReal.ofReal (2 * (π - r)) = edist (γ 0) (γ t) + edist (γ t) (γ 1) := by
    rw [Subtype.edist_eq, Subtype.edist_eq, hneg, edist_comm (-p), γ.source, γ.target, h3, h3,
      ← ENNReal.ofReal_add (by linarith) (by linarith), two_mul]
  rw [hle]
  calc edist (γ 0) (γ t) + edist (γ t) (γ 1) ≤
        eVariationOn γ (Iic t) + eVariationOn γ (Ici t) :=
        add_le_add (eVariationOn.edist_le γ (mem_Iic.2 unitInterval.nonneg') self_mem_Iic)
          (eVariationOn.edist_le γ self_mem_Ici (mem_Ici.2 unitInterval.le_one'))
    _ ≤ eVariationOn γ (Iic t ∪ Ici t) :=
        eVariationOn.add_le_union γ fun a ha b hb ↦ (mem_Iic.1 ha).trans hb
    _ = eVariationOn γ univ := by rw [Iic_union_Ici]

/-- **The circle with a small arc removed** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 7.5.2 (2)). Let `Y i` be the unit circle minus the open ball of radius
`r i` about `p i`, with the inner metric. If `r i → 0`, then the spaces `Y i` do not converge to the
circle. It is enough that `0 < r i ≤ 1` for all `i`. -/
theorem not_tendsto_circle_ballComplement (hE : finrank ℝ E = 2) {ι : Type*} {l : Filter ι}
    [l.NeBot] (p : ι → AngSphere E) {r : ι → ℝ} (h0 : ∀ i, 0 < r i) (hr : ∀ i, r i ≤ 1)
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    (e : ∀ i, Y i ≃ ((ball (p i) (r i))ᶜ : Set (AngSphere E)))
    (he : ∀ i y y', edist y y' = intrinsicEDist (e i y) (e i y')) :
    ¬Tendsto (fun i ↦ correspondenceEGHDist (Y i) (AngSphere E)) l (𝓝 0) := by
  intro h
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (u := ENNReal.ofReal (1 / 2)) (by positivity)).exists
  have h3 := Real.pi_gt_d2
  obtain ⟨x, y, hxy⟩ := exists_le_intrinsicEDist_circle hE (p i) (h0 i) (by linarith [hr i])
  have h1 : ediam (univ : Set (AngSphere E)) ≤ ENNReal.ofReal π := ediam_le fun x _ y _ ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (AngSphere.dist_le_pi x y)
  have h2 : ENNReal.ofReal (2 * (π - r i)) ≤ ENNReal.ofReal (π + 1) := by
    calc ENNReal.ofReal (2 * (π - r i)) ≤ edist ((e i).symm x) ((e i).symm y) := by
          rw [he]; simpa using hxy
      _ ≤ ediam (univ : Set (Y i)) := edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
      _ ≤ ediam (univ : Set (AngSphere E)) + 2 * correspondenceEGHDist (Y i) (AngSphere E) :=
          ediam_le_ediam_add_correspondenceEGHDist
      _ ≤ ENNReal.ofReal π + 2 * ENNReal.ofReal (1 / 2) := by gcongr
      _ = ENNReal.ofReal (π + 1) := by
          rw [ENNReal.ofReal_add Real.pi_pos.le zero_le_one,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
          norm_num
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith [hr i]

end Circle

end TopComb.LengthSpaceLimits
