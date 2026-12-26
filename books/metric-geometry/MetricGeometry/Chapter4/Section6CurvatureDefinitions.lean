module

public import MetricGeometry.Chapter4.Section3NormalRegions
public import MetricGeometry.Chapter4.Section6ModelPlanes

/-!
# Chapter 4, Section 6: definitions of curvature bounds, locally and in the large

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 128–130: 4.6.2–4.6.4, 4.6.6,
4.6.8.

The metric is strictly intrinsic (`IsGeodesicSpace X`), as in the whole chapter. The local bounds
are `CurvatureLE k X` and `CurvatureGE k X`, the bounds in the large `IsCATSpace k X` and
`IsCBBSpace k X`. The `k`-plane is `kPlane k`. The distance, triangle, angle and monotonicity
conditions in a region `U` are those of `MetricGeometry.Chapter4.Section3NormalRegions`, for
example `DistanceConditionLE k U`; they concern triangles of perimeter less than `2π / √k`, that is,
`√k * perimeter < 2 * π`, which is no condition for `k ≤ 0`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ModelSpaces
  TopComb.Discontinuity
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {k k₁ k₂ : ℝ}

/-! ### Triangles in the `k`-plane -/

/-- The distance from a vertex of a triangle in the `k`-plane to a point of the opposite side. -/
theorem dist_kPlane_eq_cevianDist {x y z m : kPlane k} (hm : dist x m + dist m y = dist x y)
    (hx : √k * dist x y < π) (hy : √k * dist y z < π) (hz : √k * dist z x < π)
    (hp : √k * (dist x y + dist y z + dist z x) ≤ 2 * π) :
    dist z m = cevianDist k (dist z x) (dist z y) (dist x m) (dist m y) := by
  rcases le_or_gt k 0 with hk | hk
  · have hp' : √k * (dist x y + dist y z + dist z x) < 2 * π := by
      rw [sqrt_eq_zero_of_nonpos hk, zero_mul]; positivity
    exact le_antisymm ((IsCATSpace.isCATOn (κ := k) univ).dist_le (mem_univ _) (mem_univ _)
      (mem_univ _) hm hp') ((IsCBBSpace.isCBBOn (κ := k) univ).le_dist (mem_univ _) (mem_univ _)
      (mem_univ _) hm hp')
  · exact le_antisymm (IsCATSpace.dist_le_of_perimeter_le hk hm hx hy hz hp)
      (IsCBBSpace.le_dist_of_perimeter_le hk hm hx hy hz hp)

/-- **Comparison triangles in the `k`-plane** (p. 129): a triangle in a metric space with sides less
than `R_k` and perimeter at most `2 R_k` has a comparison triangle in the `k`-plane. For perimeter
`2 R_k` it is a great circle with three points. By `triangle_kPlane_unique` the comparison triangle
is unique up to an isometry. -/
theorem exists_comparisonTriangle_kPlane {a b c : X} (hab : √k * dist a b < π)
    (hbc : √k * dist b c < π) (hac : √k * dist a c < π)
    (hp : √k * (dist a b + dist b c + dist a c) ≤ 2 * π) :
    ∃ a' b' c' : kPlane k, dist a' b' = dist a b ∧ dist b' c' = dist b c ∧
      dist a' c' = dist a c := by
  rcases hp.lt_or_eq with hp | hp
  · obtain ⟨x, y, z, h1, h2, h3⟩ := exists_triangle_kPlane (k := k) (a := dist a b) (b := dist a c)
      (c := dist b c) (by linarith [dist_triangle b a c, dist_comm b a]) (dist_triangle a b c)
      (by linarith [dist_triangle a c b, dist_comm c b])
      (by rwa [show dist a b + dist a c + dist b c = dist a b + dist b c + dist a c by ring])
    exact ⟨x, y, z, h1, h3, h2⟩
  · have hk : 0 < √k := by
      refine (sqrt_nonneg k).lt_of_ne fun h => ?_
      rw [← h, zero_mul] at hp
      exact absurd hp (by positivity)
    obtain ⟨x, y, hxy⟩ := exists_dist_angSphere_eq (E := EuclideanSpace ℝ (Fin 2)) (θ := π)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) ⟨pi_pos.le, le_rfl⟩
    refine ⟨.apex, .mk k (dist a b) x, .mk k (dist a c) y, ?_, ?_, ?_⟩
    · rw [KCone.dist_apex_left, KCone.radius_mk dist_nonneg hab.le]
    · rw [KCone.dist_mk_mk dist_nonneg hab.le dist_nonneg hac.le, angDist_angSphere, hxy,
        sideDist_pi_of_pi_le (sqrt_pos.1 hk) hab.le hac.le (by nlinarith)]
      rw [mul_comm, ← eq_div_iff hk.ne'] at hp
      rw [← mul_div_assoc]
      linarith
    · rw [KCone.dist_apex_left, KCone.radius_mk dist_nonneg hac.le]

/-! ### Local bounds -/

/-- **Exercise 4.6.3** (p. 128), curvature at most `k`: the bound is equivalent to each of the
following conditions, which hold in a neighbourhood of every point: the distance condition, the
triangle condition, the angle condition and the monotonicity condition for comparison with the
`k`-plane. -/
theorem exercise_4_6_3_le [IsGeodesicSpace X] : List.TFAE [CurvatureLE k X,
    ∀ q : X, ∃ U ∈ 𝓝 q, DistanceConditionLE k U, ∀ q : X, ∃ U ∈ 𝓝 q, TriangleConditionLE k U,
    ∀ q : X, ∃ U ∈ 𝓝 q, AngleConditionLE k U, ∀ q : X, ∃ U ∈ 𝓝 q, MonotonicityConditionLE k U] := by
  have key (H : CurvatureLE k X) (q : X) : ∃ V ∈ 𝓝 q, DistanceConditionLE k V ∧
      TriangleConditionLE k V ∧ AngleConditionLE k V ∧ MonotonicityConditionLE k V := by
    obtain ⟨U, hU, h⟩ := theorem_4_3_5.1.2 H q
    obtain ⟨V, hV, -, h⟩ := remark_4_3_6 hU h
    exact ⟨V, hV, h⟩
  tfae_have 1 → 2 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.1⟩
  tfae_have 1 → 3 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.1⟩
  tfae_have 1 → 4 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.2.1⟩
  tfae_have 1 → 5 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.2.2⟩
  tfae_have 2 → 1 := fun H => theorem_4_3_5.1.1 fun q => (H q).imp fun _ h => ⟨h.1, .inl h.2⟩
  tfae_have 3 → 1 := fun H =>
    theorem_4_3_5.1.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inl h.2)⟩
  tfae_have 4 → 1 := fun H =>
    theorem_4_3_5.1.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inr (.inl h.2))⟩
  tfae_have 5 → 1 := fun H =>
    theorem_4_3_5.1.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inr (.inr h.2))⟩
  tfae_finish

/-- **Exercise 4.6.3** (p. 128), curvature at least `k`: the bound is equivalent to each of the four
conditions in neighbourhoods of the points. -/
theorem exercise_4_6_3_ge [IsGeodesicSpace X] : List.TFAE [CurvatureGE k X,
    ∀ q : X, ∃ U ∈ 𝓝 q, DistanceConditionGE k U, ∀ q : X, ∃ U ∈ 𝓝 q, TriangleConditionGE k U,
    ∀ q : X, ∃ U ∈ 𝓝 q, AngleConditionGE k U, ∀ q : X, ∃ U ∈ 𝓝 q, MonotonicityConditionGE k U] := by
  have key (H : CurvatureGE k X) (q : X) : ∃ V ∈ 𝓝 q, DistanceConditionGE k V ∧
      TriangleConditionGE k V ∧ AngleConditionGE k V ∧ MonotonicityConditionGE k V := by
    obtain ⟨U, hU, h⟩ := theorem_4_3_5.2.2 H q
    obtain ⟨V, hV, -, h⟩ := remark_4_3_6_lower hU h
    exact ⟨V, hV, h⟩
  tfae_have 1 → 2 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.1⟩
  tfae_have 1 → 3 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.1⟩
  tfae_have 1 → 4 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.2.1⟩
  tfae_have 1 → 5 := fun H q => (key H q).imp fun _ h => ⟨h.1, h.2.2.2.2⟩
  tfae_have 2 → 1 := fun H => theorem_4_3_5.2.1 fun q => (H q).imp fun _ h => ⟨h.1, .inl h.2⟩
  tfae_have 3 → 1 := fun H =>
    theorem_4_3_5.2.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inl h.2)⟩
  tfae_have 4 → 1 := fun H =>
    theorem_4_3_5.2.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inr (.inl h.2))⟩
  tfae_have 5 → 1 := fun H =>
    theorem_4_3_5.2.1 fun q => (H q).imp fun _ h => ⟨h.1, .inr (.inr (.inr h.2))⟩
  tfae_finish

/-- A triangle with the point `γ₁ t` of the side `γ₁` and a comparison triangle in the `k`-plane. -/
private theorem dist_comparison {x y z : X} {γ₁ : ℝ → X} (h₁ : IsGeodesicSegment γ₁ x y)
    (hx : √k * dist x y < π) (hy : √k * dist y z < π) (hz : √k * dist z x < π)
    (hp : √k * (dist x y + dist y z + dist z x) ≤ 2 * π) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x' y' z' d' : kPlane k} (e1 : dist x' y' = dist x y) (e2 : dist y' z' = dist y z)
    (e3 : dist z' x' = dist z x) (hd : dist x' d' + dist d' y' = dist x' y')
    (hd' : dist x' d' = dist x (γ₁ t)) :
    dist z' d' = cevianDist k (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) := by
  rw [dist_kPlane_eq_cevianDist hd (by rwa [e1]) (by rwa [e2]) (by rwa [e3]) (by rwa [e1, e2, e3]),
    e3, dist_comm z', e2, dist_comm y z]
  have e4 : dist x' d' = t * dist x y := by rw [hd', h₁.dist_source_apply ht]
  rw [e4, show dist d' y' = (1 - t) * dist x y by linarith]

private theorem lt_pi_of_perimeter {x y z : X}
    (hp : √k * (dist x y + dist y z + dist z x) < 2 * π) :
    √k * dist x y < π ∧ √k * dist y z < π ∧ √k * dist z x < π := by
  have h := isModelTriangle_dist hp
  exact ⟨h.lt₂, by rw [dist_comm y z]; exact h.lt₃, h.lt₁⟩

/-- **Definition 4.6.2** (p. 128): a space with a strictly intrinsic metric has curvature at most
`k` (at least `k`) if and only if every point has a neighbourhood `U` such that the following holds
for all triangles `abc` in `U`: the perimeter is less than `2 R_k`, so that there is a unique
comparison triangle `a'b'c'` in the `k`-plane, and `|bd| ≤ |b'd'|` (`|bd| ≥ |b'd'|`) for all `d` in
`[ac]`, where `d'` is the point of `[a'c']` with `|a'd'| = |ad|`. -/
theorem definition_4_6_2 [IsGeodesicSpace X] :
    (CurvatureLE k X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      √k * (dist a c + dist c b + dist b a) < 2 * π ∧ ∀ a' b' c' d' : kPlane k,
        dist a' c' = dist a c → dist c' b' = dist c b → dist b' a' = dist b a →
        dist a' d' + dist d' c' = dist a' c' → ∀ d ∈ γ₁ '' Icc 0 1, dist a' d' = dist a d →
        dist b d ≤ dist b' d') ∧
    (CurvatureGE k X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      √k * (dist a c + dist c b + dist b a) < 2 * π ∧ ∀ a' b' c' d' : kPlane k,
        dist a' c' = dist a c → dist c' b' = dist c b → dist b' a' = dist b a →
        dist a' d' + dist d' c' = dist a' c' → ∀ d ∈ γ₁ '' Icc 0 1, dist a' d' = dist a d →
        dist b' d' ≤ dist b d) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a neighbourhood with small triangles
  have small (q : X) {U : Set X} (hU : U ∈ 𝓝 q) : ∃ V ∈ 𝓝 q, V ⊆ U ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      √k * (dist x y + dist y z + dist z x) < 2 * π := by
    obtain ⟨r, hr, h⟩ := exists_ball_perimeter_lt k q
    exact ⟨_, inter_mem hU (Metric.ball_mem_nhds q hr), inter_subset_left,
      fun x hx y hy z hz => h x hx.2 y hy.2 z hz.2⟩
  -- the point of a comparison triangle that corresponds to `γ t`
  have point {a c : X} {a' c' : kPlane k} (e : dist a' c' = dist a c) {γ : ℝ → X}
      (hγ : IsGeodesicSegment γ a c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ d', dist a' d' + dist d' c' = dist a' c' ∧ dist a' d' = dist a (γ t) := by
    obtain ⟨σ, hσ⟩ := (kPlane_curvature k).1.exists_isGeodesicSegment a' c'
    exact ⟨σ t, hσ.dist_add_dist ht, by rw [hσ.dist_source_apply ht, e, hγ.dist_source_apply ht]⟩
  constructor
  · rw [exercise_4_6_3_le.out 1 3 rfl rfl]
    refine ⟨fun H q => ?_, fun H q => ?_⟩
    · obtain ⟨U, hU, h⟩ := H q
      obtain ⟨V, hV, hVU, hs⟩ := small q hU
      refine ⟨V, hV, fun a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ => ?_⟩
      have hp := hs _ (h₁.source ▸ m₁ h01) _ (h₂.source ▸ m₂ h01) _ (h₃.source ▸ m₃ h01)
      refine ⟨hp, ?_⟩
      rintro a' b' c' d' e1 e2 e3 hd _ ⟨t, ht, rfl⟩ hd'
      obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      rw [dist_comparison h₁ p1 p2 p3 hp.le ht e1 e2 e3 hd hd']
      exact h a c b γ₁ γ₂ γ₃ h₁ h₂ h₃ (m₁.mono_right hVU) (m₂.mono_right hVU) (m₃.mono_right hVU)
        hp t ht
    · obtain ⟨U, hU, h⟩ := H q
      refine ⟨U, hU, fun a c b γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ hp t ht => ?_⟩
      obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      obtain ⟨a', c', b', e1, e2, e3⟩ := exists_comparisonTriangle_kPlane p1 p2
        (by rwa [dist_comm a b]) (by rw [dist_comm a b]; exact hp.le)
      rw [dist_comm, dist_comm a b] at e3
      obtain ⟨d', hd, hd'⟩ := point e1 h₁ ht
      rw [← dist_comparison h₁ p1 p2 p3 hp.le ht e1 e2 e3 hd hd']
      exact (h a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃).2 a' b' c' d' e1 e2 e3 hd _
        (mem_image_of_mem γ₁ ht) hd'
  · rw [exercise_4_6_3_ge.out 1 3 rfl rfl]
    refine ⟨fun H q => ?_, fun H q => ?_⟩
    · obtain ⟨U, hU, h⟩ := H q
      obtain ⟨V, hV, hVU, hs⟩ := small q hU
      refine ⟨V, hV, fun a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ => ?_⟩
      have hp := hs _ (h₁.source ▸ m₁ h01) _ (h₂.source ▸ m₂ h01) _ (h₃.source ▸ m₃ h01)
      refine ⟨hp, ?_⟩
      rintro a' b' c' d' e1 e2 e3 hd _ ⟨t, ht, rfl⟩ hd'
      obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      rw [dist_comparison h₁ p1 p2 p3 hp.le ht e1 e2 e3 hd hd']
      exact h a c b γ₁ γ₂ γ₃ h₁ h₂ h₃ (m₁.mono_right hVU) (m₂.mono_right hVU) (m₃.mono_right hVU)
        hp t ht
    · obtain ⟨U, hU, h⟩ := H q
      refine ⟨U, hU, fun a c b γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ hp t ht => ?_⟩
      obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      obtain ⟨a', c', b', e1, e2, e3⟩ := exists_comparisonTriangle_kPlane p1 p2
        (by rwa [dist_comm a b]) (by rw [dist_comm a b]; exact hp.le)
      rw [dist_comm, dist_comm a b] at e3
      obtain ⟨d', hd, hd'⟩ := point e1 h₁ ht
      rw [← dist_comparison h₁ p1 p2 p3 hp.le ht e1 e2 e3 hd hd']
      exact (h a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃).2 a' b' c' d' e1 e2 e3 hd _
        (mem_image_of_mem γ₁ ht) hd'

/-- **Exercise 4.6.4** (p. 129): if `k₁ > k₂`, then every space of curvature at least `k₁` is a
space of curvature at least `k₂`, and every space of curvature at most `k₂` is a space of curvature
at most `k₁`. -/
theorem exercise_4_6_4 (hk : k₂ < k₁) :
    (CurvatureGE k₁ X → CurvatureGE k₂ X) ∧ (CurvatureLE k₂ X → CurvatureLE k₁ X) :=
  ⟨fun _ => CurvatureGE.anti_curvature (κ := k₁) hk.le,
    fun _ => CurvatureLE.mono_curvature (κ := k₂) hk.le⟩

/-! ### Bounds in the large -/

/-- **Definition 4.6.6** (p. 129): a space with a strictly intrinsic metric has curvature at most
`k` (at least `k`) in the large if and only if the triangle condition holds for all triangles `abc`
that have a well-defined comparison triangle in the `k`-plane. By p. 129 this means that the sides
are less than `R_k` and the perimeter is at most `2 R_k`; such a triangle has a comparison triangle
(`exists_comparisonTriangle_kPlane`), which is unique up to an isometry
(`triangle_kPlane_unique`). -/
theorem definition_4_6_6 [IsGeodesicSpace X] :
    (IsCATSpace k X ↔ ∀ (a b c : X) (γ : ℝ → X), IsGeodesicSegment γ a c → √k * dist a c < π →
      √k * dist c b < π → √k * dist b a < π → √k * (dist a c + dist c b + dist b a) ≤ 2 * π →
      ∀ a' b' c' d' : kPlane k, dist a' c' = dist a c → dist c' b' = dist c b →
        dist b' a' = dist b a → dist a' d' + dist d' c' = dist a' c' →
        ∀ d ∈ γ '' Icc 0 1, dist a' d' = dist a d → dist b d ≤ dist b' d') ∧
    (IsCBBSpace k X ↔ ∀ (a b c : X) (γ : ℝ → X), IsGeodesicSegment γ a c → √k * dist a c < π →
      √k * dist c b < π → √k * dist b a < π → √k * (dist a c + dist c b + dist b a) ≤ 2 * π →
      ∀ a' b' c' d' : kPlane k, dist a' c' = dist a c → dist c' b' = dist c b →
        dist b' a' = dist b a → dist a' d' + dist d' c' = dist a' c' →
        ∀ d ∈ γ '' Icc 0 1, dist a' d' = dist a d → dist b' d' ≤ dist b d) := by
  have hR (x : ℝ) (h : √k * x < π) (hk : 0 < k) : x < π / √k := (lt_div_iff₀' (sqrt_pos.2 hk)).2 h
  have hR' (x : ℝ) (h : √k * x ≤ 2 * π) (hk : 0 < k) : x ≤ 2 * (π / √k) := by
    rwa [← mul_div_assoc, le_div_iff₀' (sqrt_pos.2 hk)]
  have h0 (x : ℝ) (hk : k ≤ 0) : √k * x < 2 * π := by
    rw [sqrt_eq_zero_of_nonpos hk, zero_mul]; positivity
  -- a comparison triangle with a point on a side
  have point {x y z m : X} (hm : dist x m + dist m y = dist x y)
      (hp : √k * (dist x y + dist y z + dist z x) < 2 * π) : ∃ a' b' c' d' : kPlane k,
        dist a' c' = dist x y ∧ dist c' b' = dist y z ∧ dist b' a' = dist z x ∧
        dist a' d' + dist d' c' = dist a' c' ∧ dist a' d' = dist x m := by
    obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
    obtain ⟨a', c', b', e1, e2, e3⟩ := exists_comparisonTriangle_kPlane p1 p2
      (by rwa [dist_comm x z]) (by rw [dist_comm x z]; exact hp.le)
    rw [dist_comm, dist_comm x z] at e3
    obtain ⟨σ, hσ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    obtain ⟨τ, hτ⟩ := (kPlane_curvature k).1.exists_isGeodesicSegment a' c'
    exact ⟨a', b', c', τ t, e1, e2, e3, hτ.dist_add_dist ht,
      by rw [hτ.dist_source_apply ht, e1, hσ.dist_source_apply ht]⟩
  constructor
  · refine ⟨fun H => ?_, fun H => ⟨⟨fun {x y} _ _ _ =>
      IsGeodesicSpace.exists_isGeodesicSegment x y, fun {x y z m} _ _ _ hm hp => ?_⟩⟩⟩
    · rintro a b c γ hγ p1 p2 p3 hp a' b' c' d' e1 e2 e3 hd _ ⟨t, ht, rfl⟩ hd'
      rcases le_or_gt k 0 with hk | hk
      · rw [dist_comparison hγ p1 p2 p3 hp ht e1 e2 e3 hd hd']
        exact H.isCATOn_univ.dist_apply_le (mem_univ _) (mem_univ _) (mem_univ _) (h0 _ hk) hγ ht
      · refine (exercise_4_6_7 hk (hγ.dist_add_dist ht) (hR _ p1 hk) (hR _ p2 hk) (hR _ p3 hk)
          (hR' _ hp hk) e1 e2 e3 hd' ?_).1 H
        have := hγ.dist_add_dist ht
        linarith
    · obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      obtain ⟨a', b', c', d', e1, e2, e3, hd, hd'⟩ := point hm hp
      obtain ⟨σ, hσ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
      have := H x z y σ hσ p1 p2 p3 hp.le a' b' c' d' e1 e2 e3 hd _ (mem_image_of_mem σ ht) hd'
      rwa [dist_comparison hσ p1 p2 p3 hp.le ht e1 e2 e3 hd hd', ← hσ.dist_source_apply ht,
        ← hσ.dist_apply_target ht] at this
  · refine ⟨fun H => ?_, fun H => ⟨⟨fun {x y} _ _ _ =>
      IsGeodesicSpace.exists_isGeodesicSegment x y, fun {x y z m} _ _ _ hm hp => ?_⟩⟩⟩
    · rintro a b c γ hγ p1 p2 p3 hp a' b' c' d' e1 e2 e3 hd _ ⟨t, ht, rfl⟩ hd'
      rcases le_or_gt k 0 with hk | hk
      · rw [dist_comparison hγ p1 p2 p3 hp ht e1 e2 e3 hd hd']
        exact H.isCBBOn_univ.le_dist_apply (mem_univ _) (mem_univ _) (mem_univ _) (h0 _ hk) hγ ht
      · refine (exercise_4_6_7 hk (hγ.dist_add_dist ht) (hR _ p1 hk) (hR _ p2 hk) (hR _ p3 hk)
          (hR' _ hp hk) e1 e2 e3 hd' ?_).2 H
        have := hγ.dist_add_dist ht
        linarith
    · obtain ⟨p1, p2, p3⟩ := lt_pi_of_perimeter hp
      obtain ⟨a', b', c', d', e1, e2, e3, hd, hd'⟩ := point hm hp
      obtain ⟨σ, hσ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
      have := H x z y σ hσ p1 p2 p3 hp.le a' b' c' d' e1 e2 e3 hd _ (mem_image_of_mem σ ht) hd'
      rwa [dist_comparison hσ p1 p2 p3 hp.le ht e1 e2 e3 hd hd', ← hσ.dist_source_apply ht,
        ← hσ.dist_apply_target ht] at this

/-- Two sides from `p`, the first one with a marked point. -/
private theorem exists_marked_sides [IsGeodesicSpace X] {p a b a' : X}
    (ha' : dist p a' + dist a' a = dist p a) :
    ∃ γ η : ℝ → X, IsShortestOn γ (Icc 0 (dist p a)) ∧ IsShortestOn η (Icc 0 (dist p b)) ∧
      γ 0 = p ∧ η 0 = p ∧ γ (dist p a) = a ∧ η (dist p b) = b ∧ γ (dist p a') = a' := by
  obtain ⟨σ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment p a'
  obtain ⟨σ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment a' a
  obtain ⟨σ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment p b
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_isShortestOn_through h₁ h₂ ha'
  obtain ⟨η, t1, t2, t3, -⟩ := exists_isShortestOn h₃
  refine ⟨fun s => σ (s - dist p a'), η, fun u hu v hv => ?_, t1, by simp [s3], t2, ?_, t3,
    by simp [s2]⟩
  · rw [s1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    congr 1; ring
  · change σ (dist p a - dist p a') = a
    rw [show dist p a - dist p a' = dist a' a by linarith, s4]

/-- The points of a hinge at the parameters `s ≤ s'` and `t ≤ t'`. -/
private theorem hinge_points {γ η : ℝ → X} {a b s s' t t' : ℝ} (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hs : 0 < s) (hss : s ≤ s') (hsa : s' ≤ a)
    (ht : 0 < t) (htt : t ≤ t') (htb : t' ≤ b) (hp : √k * (a + dist (γ a) (η b) + b) < 2 * π) :
    dist (γ 0) (γ s) = s ∧ dist (γ 0) (γ s') = s' ∧ dist (γ 0) (η t) = t ∧
      dist (γ 0) (η t') = t' ∧ dist (γ 0) (γ s) + dist (γ s) (γ s') = dist (γ 0) (γ s') ∧
      dist (γ 0) (η t) + dist (η t) (η t') = dist (γ 0) (η t') ∧
      √k * (dist (γ 0) (γ s') + dist (γ s') (η t') + dist (η t') (γ 0)) < 2 * π := by
  have m1 : s' ∈ Icc 0 a := ⟨hs.le.trans hss, hsa⟩
  have m2 : t' ∈ Icc 0 b := ⟨ht.le.trans htt, htb⟩
  have e2 := hγ.dist_zero m1
  have e4 := hη.dist_zero m2
  have e6 := hη.dist_add_dist_zero ⟨ht.le, htt.trans htb⟩ m2 htt
  have e3 := hη.dist_zero ⟨ht.le, htt.trans htb⟩
  have e7 := hγ s' m1 a ⟨m1.1.trans hsa, le_rfl⟩
  have e8 := hη t' m2 b ⟨m2.1.trans htb, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsa)] at e7
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htb)] at e8
  rw [← h0] at e3 e4 e6
  refine ⟨hγ.dist_zero ⟨hs.le, hss.trans hsa⟩, e2, e3, e4,
    hγ.dist_add_dist_zero ⟨hs.le, hss.trans hsa⟩ m1 hss, e6, ?_⟩
  rw [e2, dist_comm (η t'), e4]
  refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg k)).trans_lt hp
  linarith [dist_triangle (γ s') (γ a) (η t'), dist_triangle_right (γ a) (η t') (η b)]

/-- **Exercise 4.6.8** (p. 130), curvature at most `k` in the large: the bound is equivalent to the
distance condition, to the triangle condition, to the angle condition and to the monotonicity
condition for the whole space as region. -/
theorem exercise_4_6_8_le [IsGeodesicSpace X] : List.TFAE [IsCATSpace k X,
    DistanceConditionLE k (univ : Set X), TriangleConditionLE k (univ : Set X),
    AngleConditionLE k (univ : Set X), MonotonicityConditionLE k (univ : Set X)] := by
  tfae_have 1 → 2 := fun H p a b γ _ hγ _ hp t ht =>
    H.isCATOn_univ.dist_apply_le (mem_univ _) (mem_univ _) (mem_univ _) hp hγ ht
  tfae_have 2 → 3 := fun H x y z γ₁ γ₂ γ₃ h₁ _ _ _ _ _ hp t ht =>
    H z x y γ₁ (mem_univ _) h₁ (mapsTo_univ _ _) hp t ht
  tfae_have 3 → 1 := fun H => ⟨⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun {x y z m} _ _ _ hm hp => by
      obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
      obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
      obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
      have := H x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) hp t
        ht
      rwa [← h₁.dist_source_apply ht, ← h₁.dist_apply_target ht] at this⟩⟩
  tfae_have 1 → 4 := fun H γ η ζ a b ha hb hγ hη h0 _ _ _ _ hp =>
    H.isCATOn_univ.exists_hasAngle ha hb hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _) hp
  tfae_have 4 → 1 := fun H => isCATSpace_iff_upperAngle_le.2 fun γ η a b ha hb hγ hη h0 hp => by
    obtain ⟨ζ, hζ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ a) (η b)
    obtain ⟨θ, h1, h2⟩ := H γ η ζ a b ha hb hγ hη h0 hζ (mapsTo_univ _ _) (mapsTo_univ _ _)
      (mapsTo_univ _ _) hp
    rwa [h1.upperAngle_eq]
  tfae_have 1 → 5 := fun H γ η a b hγ hη h0 _ _ hp s s' t t' hs hss hsa ht htt htb => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hinge_points hγ hη h0 hs hss hsa ht htt htb hp
    have := H.isCATOn_univ.compAngle_le_compAngle (mem_univ _) (mem_univ _) (mem_univ _)
      (mem_univ _) e5 e6 e7 (by rwa [e1]) (by rwa [e3])
    rwa [e1, e2, e3, e4] at this
  tfae_have 5 → 1 := fun H => ⟨isCATOn_iff_compAngle_le.2
    ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun p _ a _ b _ a' ha' hp hb hpa' => by
      obtain ⟨γ, η, h1, h2, e1, e2, e3, e4, e5⟩ := exists_marked_sides (b := b) ha'
      have := H γ η _ _ h1 h2 (e1.trans e2.symm) (mapsTo_univ _ _) (mapsTo_univ _ _)
        (by rwa [e3, e4, dist_comm p b]) (dist p a') (dist p a) (dist p b) (dist p b) hpa'
        (by linarith [dist_nonneg (x := a') (y := a)]) le_rfl hb le_rfl le_rfl
      rwa [e3, e4, e5] at this⟩⟩
  tfae_finish

/-- **Exercise 4.6.8** (p. 130), curvature at least `k` in the large: the bound is equivalent to the
distance condition, to the triangle condition, to the angle condition and to the monotonicity
condition for the whole space as region. -/
theorem exercise_4_6_8_ge [IsGeodesicSpace X] : List.TFAE [IsCBBSpace k X,
    DistanceConditionGE k (univ : Set X), TriangleConditionGE k (univ : Set X),
    AngleConditionGE k (univ : Set X), MonotonicityConditionGE k (univ : Set X)] := by
  tfae_have 1 → 2 := fun H p a b γ _ hγ _ hp t ht =>
    H.isCBBOn_univ.le_dist_apply (mem_univ _) (mem_univ _) (mem_univ _) hp hγ ht
  tfae_have 2 → 3 := fun H x y z γ₁ γ₂ γ₃ h₁ _ _ _ _ _ hp t ht =>
    H z x y γ₁ (mem_univ _) h₁ (mapsTo_univ _ _) hp t ht
  tfae_have 3 → 1 := fun H => ⟨⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun {x y z m} _ _ _ hm hp => by
      obtain ⟨γ₁, h₁, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
      obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
      obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment z x
      have := H x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) hp t
        ht
      rwa [← h₁.dist_source_apply ht, ← h₁.dist_apply_target ht] at this⟩⟩
  tfae_have 1 → 4 := fun H => ⟨fun γ η ζ a b ha hb hγ hη h0 _ _ _ _ hp =>
      H.isCBBOn_univ.exists_hasAngle ha hb hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _) hp,
    fun γ η a b c ha hb hc hγ hη h0 _ _ =>
      CurvatureGE.upperAngle_add_eq_pi (κ := k) ha hb hc hγ hη h0⟩
  tfae_have 4 → 1 := fun H => isCBBSpace_iff_compAngle_le_upperAngle.2
    ⟨fun γ η a b ha hb hγ hη h0 hp => by
      obtain ⟨ζ, hζ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ a) (η b)
      obtain ⟨θ, h1, h2⟩ := H.1 γ η ζ a b ha hb hγ hη h0 hζ (mapsTo_univ _ _) (mapsTo_univ _ _)
        (mapsTo_univ _ _) hp
      rwa [h1.upperAngle_eq],
    fun γ η a b c ha hb hc hγ hη h0 =>
      (H.2 γ η a b c ha hb hc hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _)).le⟩
  tfae_have 1 → 5 := fun H γ η a b hγ hη h0 _ _ hp s s' t t' hs hss hsa ht htt htb => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hinge_points hγ hη h0 hs hss hsa ht htt htb hp
    have := H.isCBBOn_univ.compAngle_le_compAngle (mem_univ _) (mem_univ _) (mem_univ _)
      (mem_univ _) e5 e6 e7 (by rwa [e1]) (by rwa [e3])
    rwa [e1, e2, e3, e4] at this
  tfae_have 5 → 1 := fun H => ⟨isCBBOn_iff_le_compAngle.2
    ⟨fun x _ y _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun p _ a _ b _ a' ha' hp hb hpa' => by
      obtain ⟨γ, η, h1, h2, e1, e2, e3, e4, e5⟩ := exists_marked_sides (b := b) ha'
      have := H γ η _ _ h1 h2 (e1.trans e2.symm) (mapsTo_univ _ _) (mapsTo_univ _ _)
        (by rwa [e3, e4, dist_comm p b]) (dist p a') (dist p a) (dist p b) (dist p b) hpa'
        (by linarith [dist_nonneg (x := a') (y := a)]) le_rfl hb le_rfl le_rfl
      rwa [e3, e4, e5] at this⟩⟩
  tfae_finish

end MetricGeometry
