module

public import TopComb.ConeCurvature.ConesOverMaps
public import TopComb.MetricCones.ShortestPaths
public import TopComb.NormalBalls.Extension
import TauCeti.Topology.Circle.Normalize
import TopComb.NormalBalls.BoundaryPoints

/-!
# The Euclidean cone over the line

The Euclidean cone over the line `ℝ` is a space of curvature at most `0` in the large in which every
geodesic that ends at the apex is extendible, although the punctured balls at the apex are
contractible.

* `contractibleSpace_ball_diff_apex`: if the base is contractible, all punctured balls at the apex
  are contractible.
* `eventually_not_contractibleSpace_ball_diff`: at a point with a neighbourhood isometric to an open
  subset of the plane, the small punctured balls are not contractible.
* `isExtendibleBeyond_of_apply_eq_apex`: if for each point of the base there is a point at distance
  at least `π`, then every geodesic of the Euclidean cone that ends at the apex is extendible beyond
  the apex.

This is Example 9.1.26 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
which shows that the converse of `NormalBalls.IsNormalBall.contractibleSpace_diff_singleton` does
not hold.
-/

public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones
open TopComb.MetricCones.KCone TopComb.MetricCoverings TopComb.NormalBalls
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

/-! ### Punctured balls -/

/-- **Punctured balls at the apex** of the Euclidean cone over a contractible space are
contractible. -/
theorem contractibleSpace_ball_diff_apex {X : Type*} [EMetricSpace X] [ContractibleSpace X] {ε : ℝ}
    (hε : 0 < ε) : ContractibleSpace (ball (apex : KCone 0 X) ε \ {apex} : Set (KCone 0 X)) := by
  have h0 {s : ℝ} : √0 * s < π := by rw [sqrt_zero, zero_mul]; exact pi_pos
  let i : Ioo (0 : ℝ) ε × X → {r : ℝ // 0 < r ∧ √0 * r < π} × X :=
    Prod.map (fun r => ⟨r, r.2.1, h0⟩) id
  have hi : Topology.IsEmbedding i := by
    refine Topology.IsEmbedding.prodMap ?_ .id
    exact .of_comp (by fun_prop) continuous_subtype_val Topology.IsEmbedding.subtypeVal
  have hF := isOpenEmbedding_mk (κ := 0) (X := X) |>.isEmbedding.comp hi
  have hrange : range ((fun p : {r : ℝ // 0 < r ∧ √0 * r < π} × X => mk 0 p.1 p.2) ∘ i) =
      ball (apex : KCone 0 X) ε \ {apex} := by
    ext p
    constructor
    · rintro ⟨⟨r, x⟩, rfl⟩
      have h1 : radius (mk 0 (r : ℝ) x) = r := radius_mk r.2.1.le h0.le x
      refine ⟨?_, fun h => ?_⟩
      · change mk 0 (r : ℝ) x ∈ _
        rw [mem_ball, dist_apex_right, h1]
        exact r.2.2
      · change mk 0 (r : ℝ) x = _ at h
        rw [h, radius_apex] at h1
        exact r.2.1.ne h1
    · rintro ⟨h1, h2⟩
      rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, -, rfl⟩
      · exact (h2 rfl).elim
      · refine (h2 ?_).elim
        rw [mem_singleton_iff, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
      · rw [mem_ball, dist_apex_right, radius_mk hr.le h0.le] at h1
        exact ⟨(⟨r, hr, h1⟩, x), rfl⟩
  have : ContractibleSpace (Ioo (0 : ℝ) ε) :=
    (convex_Ioo 0 ε).contractibleSpace ⟨ε / 2, by constructor <;> linarith⟩
  exact (hF.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.contractibleSpace

/-- **At a point where a space is locally isometric to the plane, small punctured balls are not
contractible.** -/
theorem eventually_not_contractibleSpace_ball_diff {X : Type*} [MetricSpace X] {f : X → ℂ} {p : X}
    (hf : IsLocalIsometryAt f p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ ContractibleSpace (ball p ε \ {p} : Set X) := by
  obtain ⟨r, hr, h1, h2⟩ := hf.exists_forall_le
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r := by
    rcases eq_or_ne r ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' h, ENNReal.ofReal_toReal_le⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hεr : ENNReal.ofReal ε ≤ r := (ENNReal.ofReal_le_ofReal hε.2.le).trans hδr
  have him : f '' ball p ε = ball (f p) ε := by
    rw [← Metric.eball_ofReal, ← Metric.eball_ofReal]
    exact h2 _ hεr
  have hd {a b : X} (ha : a ∈ ball p ε) (hb : b ∈ ball p ε) : dist (f a) (f b) = dist a b := by
    rw [← Metric.eball_ofReal] at ha hb
    rw [dist_edist, dist_edist, h1 a (eball_subset_eball hεr ha) b (eball_subset_eball hεr hb)]
  have hp : p ∈ ball p ε := mem_ball_self hε.1
  -- the circle of radius `ε / 2`
  have hmem (z : Circle) : f p + (ε / 2 : ℝ) * z ∈ f '' ball p ε := by
    rw [him, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hε.1])]
    linarith [hε.1]
  choose g hg hgf using hmem
  have hg0 (z : Circle) : g z ≠ p := by
    intro h
    have h3 := hgf z
    rw [h, left_eq_add, mul_eq_zero, or_iff_left (Circle.coe_ne_zero z)] at h3
    have h4 : ε / 2 = 0 := by exact_mod_cast h3
    linarith [hε.1]
  have hgc : Continuous g := by
    have h3 : Isometry (fun z : {z : ℂ // ∃ w : Circle, z = f p + (ε / 2 : ℝ) * w} =>
        g z.2.choose) := Isometry.of_dist_eq fun z w => by
      rw [← hd (hg _) (hg _), hgf, hgf, ← z.2.choose_spec, ← w.2.choose_spec]
      rfl
    have h4 (z : Circle) (h : ∃ w : Circle, f p + (ε / 2 : ℝ) * (z : ℂ) = f p + (ε / 2 : ℝ) * w) :
        h.choose = z := by
      have h5 := h.choose_spec
      have h6 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith [hε.1] : (0 : ℝ) < ε / 2).ne'
      exact Circle.coe_injective (mul_left_cancel₀ h6 (add_left_cancel h5)).symm
    have h5 : g = (fun z : {z : ℂ // ∃ w : Circle, z = f p + (ε / 2 : ℝ) * w} => g z.2.choose) ∘
        fun z : Circle => ⟨f p + (ε / 2 : ℝ) * z, z, rfl⟩ := by
      funext z
      simp only [Function.comp_apply]
      rw [h4]
    rw [h5]
    exact h3.continuous.comp (by fun_prop)
  have hfc : ContinuousOn f (ball p ε) := by
    refine Metric.continuousOn_iff.2 fun a ha η hη => ⟨η, hη, fun b hb hab => ?_⟩
    rwa [hd hb ha]
  have hne (a : (ball p ε \ {p} : Set X)) : f a - f p ≠ 0 := by
    intro h
    have h3 := hd a.2.1 hp
    rw [dist_eq_norm, h, norm_zero, eq_comm, dist_eq_zero] at h3
    exact a.2.2 h3
  have hFc : Continuous fun a : (ball p ε \ {p} : Set X) => f a - f p :=
    ((hfc.comp_continuous continuous_subtype_val fun a => a.2.1).sub continuous_const)
  let F : C((ball p ε \ {p} : Set X), ℂ) := ⟨_, hFc⟩
  let G : C(Circle, (ball p ε \ {p} : Set X)) :=
    ⟨fun z => ⟨g z, hg z, hg0 z⟩, hgc.subtype_mk _⟩
  refine not_contractibleSpace_of_circle G (F.normalizeToCircle hne) fun z => Circle.ext ?_
  rw [ContinuousMap.coe_normalizeToCircle_apply]
  have h3 : F (G z) = (ε / 2 : ℝ) * z := by
    change f (g z) - f p = _
    rw [hgf, add_sub_cancel_left]
  have h4 : 0 < ε / 2 := by linarith [hε.1]
  rw [h3, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h4.le]
  have h5 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  field_simp

/-! ### Geodesics that end at the apex -/

/-- **Geodesics that end at the apex are extendible** in the Euclidean cone over a space in which
every point has a point at distance at least `π`. -/
theorem isExtendibleBeyond_of_apply_eq_apex {X : Type*} [EMetricSpace X]
    (hX : ∀ x : X, ∃ y : X, ENNReal.ofReal π ≤ edist x y) {γ : ℝ → KCone 0 X} {a : ℝ} (ha : 0 < a)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (h : γ a = apex) : IsExtendibleBeyond γ a := by
  have h0 {s : ℝ} : √0 * s < π := by rw [sqrt_zero, zero_mul]; exact pi_pos
  obtain ⟨ε, hε, hs⟩ := hγ a (right_mem_Icc.2 ha.le)
  -- near its end the geodesic is a ray
  set δ := min a (ε / 2)
  have hδ : 0 < δ := by positivity
  have hδa : δ ≤ a := min_le_left _ _
  have hs' : IsShortestOn γ (Icc (a - δ) a) := hs.mono fun t ht => by
    refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2, min_le_right a (ε / 2)]
  have hr (t : ℝ) (ht : t ∈ Icc (a - δ) a) : radius (γ t) = a - t := by
    rw [← dist_apex_right, ← h, hs' t ht a ⟨by linarith, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith [ht.2])]
  obtain ⟨x, hx⟩ : ∃ x, γ (a - δ) = mk 0 δ x := by
    have h1 := hr (a - δ) ⟨le_rfl, by linarith⟩
    rw [sub_sub_cancel] at h1
    rcases (γ (a - δ)).eq_apex_or_eq_coapex_or_exists with h2 | h2 | ⟨r, x, hr0, -, h2⟩
    · rw [h2, radius_apex] at h1; exact (hδ.ne h1).elim
    · rw [h2, radius_coapex, sqrt_zero, div_zero] at h1; exact (hδ.ne h1).elim
    · rw [h2, radius_mk hr0.le h0.le] at h1; exact ⟨x, by rw [h2, h1]⟩
  have hray (t : ℝ) (ht : t ∈ Icc (a - δ) a) : γ t = mk 0 (a - t) x := by
    have h1 : IsGeodesicSegment (fun u => γ (a - u * δ)) apex (mk 0 δ x) := by
      refine ⟨by simp [h], by simp [hx], fun u hu v hv => ?_⟩
      have h2 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : a - u * δ ∈ Icc (a - δ) a := by
        constructor <;> nlinarith [hu.1, hu.2]
      rw [hs' _ (h2 hu) _ (h2 hv), dist_apex_left, radius_mk hδ.le h0.le,
        show a - u * δ - (a - v * δ) = (v - u) * δ by ring, abs_mul, abs_of_pos hδ, abs_sub_comm]
    have h3 : (a - t) / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.2]) hδ.le, (div_le_one hδ).2 (by linarith [ht.1])⟩
    have h4 := eq_ray hδ.le h0 h1 h3
    simp only [div_mul_cancel₀ _ hδ.ne', sub_sub_cancel] at h4
    exact h4
  -- continue by the opposite ray
  obtain ⟨y, hy⟩ := hX x
  let σ : ℝ → KCone 0 X := fun t => if t ≤ a then γ t else mk 0 (t - a) y
  have hσ : IsShortestOn σ (Icc (a - δ) (a + 1)) := by
    have key {u v : ℝ} (hu : u ∈ Icc (a - δ) a) (hv : a < v) :
        dist (γ u) (mk 0 (v - a) y) = v - u := by
      rw [hray u hu]
      rcases hu.2.eq_or_lt with h2 | h2
      · rw [h2, sub_self, KCone.mk_zero, dist_apex_left, radius_mk (by linarith) h0.le]
      · rw [(dist_eq_radius_add_radius_iff (by linarith) (by linarith) h0.le).2 hy]
        ring
    intro u hu v hv
    simp only [σ]
    split_ifs with h2 h3 h3
    · exact hs' u ⟨hu.1, h2⟩ v ⟨hv.1, h3⟩
    · rw [not_le] at h3
      rw [key ⟨hu.1, h2⟩ h3, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [not_le] at h2
      rw [dist_comm, key ⟨hv.1, h3⟩ h2, abs_of_nonneg (by linarith)]
    · rw [not_le] at h2 h3
      rw [isShortestOn_ray (κ := 0) (a := 1) h0.le y (u - a) ⟨by linarith, by linarith [hu.2]⟩
        (v - a) ⟨by linarith, by linarith [hv.2]⟩]
      congr 1; ring
  refine ⟨a + 1, by linarith, σ, ?_, fun t ht => ite_eq_left ht.2⟩
  refine IsLocalGeodesicOn.of_locally fun t ht => ?_
  rcases lt_or_ge t a with h2 | h2
  · refine ⟨γ, _, hγ, Iio a, Iio_mem_nhds h2, fun u hu => ⟨hu.1.1, le_of_lt hu.2⟩, fun u hu => ?_⟩
    exact ite_eq_left (le_of_lt hu.2)
  · exact ⟨σ, _, hσ.isLocalGeodesicOn, Ioi (a - δ), Ioi_mem_nhds (by linarith),
      fun u hu => ⟨le_of_lt hu.2, hu.1.2⟩, fun u _ => rfl⟩

/-- In the line every point has a point at distance at least `π`. -/
theorem exists_pi_le_edist_real (x : ℝ) : ∃ y : ℝ, ENNReal.ofReal π ≤ edist x y :=
  ⟨x + π, by
    rw [edist_dist, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos pi_pos]⟩

/-- **Example: the Euclidean cone over the line** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Example 9.1.26). The apex is the only point `p` such that all sufficiently
small punctured balls at `p` are contractible. -/
theorem eventually_contractibleSpace_ball_diff_iff (p : KCone 0 ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ContractibleSpace (ball p ε \ {p} : Set (KCone 0 ℝ))) ↔ p = apex := by
  constructor
  · intro h
    by_contra hp
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨r, x, hr, -, rfl⟩
    · exact hp rfl
    · refine hp ?_
      rw [← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
    · obtain ⟨ε, h1, h2⟩ := (h.and (eventually_not_contractibleSpace_ball_diff
        (isLocalIsometryAt_developingMap hr x))).exists
      exact h2 h1
  · rintro rfl
    exact eventually_nhdsWithin_of_forall fun ε hε => contractibleSpace_ball_diff_apex hε

end TopComb.ConeCurvature
