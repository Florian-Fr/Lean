module

public import TopComb.ConeCurvature.ConeBounds
import TopComb.AlexandrovSpaces.LocalQuadruples
import TopComb.MetricCones.Scaling

/-!
# The curvature of cones

Let `X` be a space whose distances may be infinite, for instance a length space with several
components, and `κ` a real number. `AngleSpace X` is `X` with the distances truncated at `π`.

* `isCATSpace_kCone_tfae`, `isCATSpace_kCone_iff`: **the cone `KCone κ X` has curvature at most `κ`
  if and only if the base has curvature at most `1` in the large.** The local bound at the apex is
  equivalent to the bound in the large.
* `isCBBSpace_kCone_tfae`, `isCBBSpace_kCone_iff`: **the cone has curvature at least `κ` if and only
  if the base has curvature at least `1` in the large and `d(x, y) + d(y, z) + d(z, x) ≤ 2π` for all
  `x`, `y`, `z`**, for the truncated distances. The case of a base with two points at distance
  at least `π`, whose cone is a line for `κ ≤ 0`, is included.
* `exists_isCATOn_mk_iff`, `exists_isCBBOn_mk_iff`, `forall_isCATOn_iff_curvatureLE`,
  `forall_isCBBOn_iff_curvatureGE`: outside the poles the local bounds of the cone are equivalent to
  the local bounds `1` of the base.

The case `κ = 0` is Theorem 4.7.1 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001); the lower bound for all `κ` is used in Theorem 10.2.3 there.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

variable {κ r : ℝ} {X : Type*} [EMetricSpace X]

/-! ### Small radii and neighbourhoods -/

/-- A neighbourhood of the apex contains all points with a certain small radius. -/
private theorem exists_radius_mem {U : Set (KCone κ X)} (hU : U ∈ 𝓝 (apex : KCone κ X)) :
    ∃ r, 0 < r ∧ √κ * r < π ∧ (∀ x, mk κ r x ∈ U) ∧ ∀ x y z : X,
      √κ * (dist (mk κ r x) (mk κ r y) + dist (mk κ r y) (mk κ r z) + dist (mk κ r z) (mk κ r x))
        < 2 * π := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  have hq := sqrt_nonneg κ
  have h0 : 0 < min (ε / 2) (ρ / 3) := by positivity
  have h1 : √κ * min (ε / 2) (ρ / 3) ≤ π / 6 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (ε / 2) (ρ / 3)) hq
    linarith
  have h2 : √κ * min (ε / 2) (ρ / 3) < π := by linarith [pi_pos]
  refine ⟨_, h0, h2, fun x => h ?_, fun x y z => ?_⟩
  · rw [Metric.mem_ball, dist_apex_right, radius_mk h0.le h2.le]
    linarith [min_le_left (ε / 2) (ρ / 3)]
  · have key (a b : X) : dist (mk κ (min (ε / 2) (ρ / 3)) a) (mk κ (min (ε / 2) (ρ / 3)) b) ≤
        2 * min (ε / 2) (ρ / 3) := by
      have := dist_le_add (mk κ (min (ε / 2) (ρ / 3)) a) (mk κ (min (ε / 2) (ρ / 3)) b)
      rw [radius_mk h0.le h2.le, radius_mk h0.le h2.le] at this
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (key x y) (key y z)) (key z x)) hq
    have h3 : (0 : ℝ) < π := pi_pos
    nlinarith

private theorem coneOver_mem_nhds (hr : 0 < r) (hr' : √κ * r < π) {x : X}
    {V : Set (AngleSpace X)} (hV : V ∈ 𝓝 (toAngleSpace x)) : coneOver κ V ∈ 𝓝 (mk κ r x) := by
  have h1 := (isOpenEmbedding_mk (κ := κ) (X := X)).isOpenMap.image_mem_nhds
    (x := (⟨r, hr, hr'⟩, x)) (s := Prod.snd ⁻¹' (toAngleSpace ⁻¹' V))
    (continuous_snd.continuousAt
      (isHomeomorph_toAngleSpace.continuous.continuousAt.preimage_mem_nhds hV))
  refine mem_of_superset h1 ?_
  rintro _ ⟨⟨⟨s, hs, hs'⟩, y⟩, hy, rfl⟩
  exact mk_mem_coneOver hs.le hs'.le hy

/-- The base points of a neighbourhood of a point of the cone, with a condition on perimeters. -/
private theorem exists_base_nhds {x : X} {U : Set (KCone κ X)}
    (hU : U ∈ 𝓝 (mk κ r x)) : ∃ V ∈ 𝓝 (toAngleSpace x), (∀ y, toAngleSpace y ∈ V → mk κ r y ∈ U) ∧
      ∀ a b c, toAngleSpace a ∈ V → toAngleSpace b ∈ V → toAngleSpace c ∈ V →
        √κ * (dist (mk κ r a) (mk κ r b) + dist (mk κ r b) (mk κ r c) + dist (mk κ r c) (mk κ r a))
          < 2 * π := by
  obtain ⟨δ, hδ, hper⟩ := exists_ball_perimeter_lt κ (mk κ r x)
  have hc : Continuous fun y : X => mk κ r y := continuous_mk.comp (.prodMk_right r)
  have h1 := hc.continuousAt.preimage_mem_nhds (inter_mem hU (Metric.ball_mem_nhds _ hδ))
  refine ⟨_, isHomeomorph_toAngleSpace.isOpenMap.image_mem_nhds h1, ?_, ?_⟩
  · intro y hy
    rw [toAngleSpace.injective.mem_set_image] at hy
    exact hy.1
  · intro a b c ha hb hc
    rw [toAngleSpace.injective.mem_set_image] at ha hb hc
    exact hper _ ha.2 _ hb.2 _ hc.2

/-! ### The bounds outside the poles -/

/-- **Upper bounds outside the poles**: the cone has curvature at most `κ` near the point `(r, x)`
if and only if the base has curvature at most `1` near `x`. -/
theorem exists_isCATOn_mk_iff (hr : 0 < r) (hr' : √κ * r < π) (x : X) :
    (∃ U ∈ 𝓝 (mk κ r x), IsCATOn κ U) ↔ ∃ V ∈ 𝓝 (toAngleSpace x), IsCATOn 1 V := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨V, hV, h1, h2⟩ := exists_base_nhds hU
    exact ⟨V, hV, isCATOn_of_mk_mem hr hr' h1 h2 h⟩
  · rintro ⟨V, hV, h⟩
    exact ⟨_, coneOver_mem_nhds hr hr' hV, isCATOn_coneOver h⟩

/-- **Lower bounds outside the poles**: the cone has curvature at least `κ` near the point `(r, x)`
if and only if the base has curvature at least `1` near `x`. -/
theorem exists_isCBBOn_mk_iff (hr : 0 < r) (hr' : √κ * r < π) (x : X) :
    (∃ U ∈ 𝓝 (mk κ r x), IsCBBOn κ U) ↔ ∃ V ∈ 𝓝 (toAngleSpace x), IsCBBOn 1 V := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨V, hV, h1, h2⟩ := exists_base_nhds hU
    exact ⟨V, hV, isCBBOn_of_mk_mem hr hr' h1 h2 h⟩
  · rintro ⟨V, hV, h⟩
    obtain ⟨δ, hδ, hper⟩ := exists_ball_perimeter_lt 1 (toAngleSpace x)
    simp only [sqrt_one, one_mul] at hper
    refine ⟨_, coneOver_mem_nhds hr hr' (inter_mem hV (Metric.ball_mem_nhds _ hδ)),
      isCBBOn_coneOver (h.mono inter_subset_left)
        (fun a ha b hb c hc => (hper a ha.2 b hb.2 c hc.2).le) ?_⟩
    intro a ha b hb c hc w _ _ h1
    exact absurd h1 (hper a ha.2 b hb.2 c hc.2).ne

private theorem forall_ne_poles_iff {P : KCone κ X → Prop} :
    (∀ p, p ≠ apex → p ≠ coapex → P p) ↔ ∀ r x, 0 < r → √κ * r < π → P (mk κ r x) := by
  constructor
  · intro h r x hr hr'
    refine h _ (fun h0 => ?_) (fun h0 => ?_)
    · rw [← radius_eq_zero_iff, radius_mk hr.le hr'.le] at h0
      exact hr.ne' h0
    · have h1 := congrArg (√κ * ·) (radius_eq_pi_div_iff.2 h0)
      simp only [radius_mk hr.le hr'.le] at h1
      rcases (sqrt_nonneg κ).eq_or_lt with h2 | h2
      · have h3 := radius_eq_pi_div_iff.2 h0
        rw [radius_mk hr.le hr'.le, ← h2, div_zero] at h3
        exact hr.ne' h3
      · rw [mul_div_cancel₀ _ h2.ne'] at h1
        exact hr'.ne h1
  · intro h p h0 h1
    rcases p.eq_apex_or_eq_coapex_or_exists with h2 | h2 | ⟨r, x, hr, hr', rfl⟩
    · exact (h0 h2).elim
    · exact (h1 h2).elim
    · exact h r x hr hr'

/-- **The cone without its poles has curvature at most `κ` if and only if the base has curvature at
most `1`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (1)
for `κ = 0`). -/
theorem forall_isCATOn_iff_curvatureLE :
    (∀ p : KCone κ X, p ≠ apex → p ≠ coapex → ∃ U ∈ 𝓝 p, IsCATOn κ U) ↔
      CurvatureLE 1 (AngleSpace X) := by
  rw [forall_ne_poles_iff]
  constructor
  · intro h
    obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
    have hρ'' : √κ * ρ < π := by linarith [pi_pos]
    exact ⟨toAngleSpace.surjective.forall.2 fun x =>
      (exists_isCATOn_mk_iff hρ hρ'' x).1 (h ρ x hρ hρ'')⟩
  · exact fun h r x hr hr' => (exists_isCATOn_mk_iff hr hr' x).2 (h.exists_isCATOn _)

/-- **The cone without its poles has curvature at least `κ` if and only if the base has curvature at
least `1`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.7.1 (1)
for `κ = 0`). -/
theorem forall_isCBBOn_iff_curvatureGE :
    (∀ p : KCone κ X, p ≠ apex → p ≠ coapex → ∃ U ∈ 𝓝 p, IsCBBOn κ U) ↔
      CurvatureGE 1 (AngleSpace X) := by
  rw [forall_ne_poles_iff]
  constructor
  · intro h
    obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
    have hρ'' : √κ * ρ < π := by linarith [pi_pos]
    exact ⟨toAngleSpace.surjective.forall.2 fun x =>
      (exists_isCBBOn_mk_iff hρ hρ'' x).1 (h ρ x hρ hρ'')⟩
  · exact fun h r x hr hr' => (exists_isCBBOn_mk_iff hr hr' x).2 (h.exists_isCBBOn _)

/-! ### The bounds in the large -/

/-- The cone over the empty space consists of the poles. -/
private theorem isCATSpace_and_isCBBSpace_of_isEmpty [IsEmpty X] :
    IsCATSpace κ (KCone κ X) ∧ IsCBBSpace κ (KCone κ X) := by
  have h1 {p q : KCone κ X} (h : √κ * dist p q < π) : p = q := by
    have hd (h : √κ * dist (apex : KCone κ X) coapex < π) : (apex : KCone κ X) = coapex := by
      rw [dist_apex_left, radius_coapex] at h
      rcases (sqrt_nonneg κ).eq_or_lt with h2 | h2
      · rw [eq_comm, ← radius_eq_zero_iff, radius_coapex, ← h2, div_zero]
      · rw [mul_div_cancel₀ _ h2.ne'] at h
        exact (lt_irrefl _ h).elim
    rcases p.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨_, x, -⟩
    · rcases q.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨_, x, -⟩
      · rfl
      · exact hd h
      · exact isEmptyElim x
    · rcases q.eq_apex_or_eq_coapex_or_exists with rfl | rfl | ⟨_, x, -⟩
      · exact (hd (by rwa [dist_comm])).symm
      · rfl
      · exact isEmptyElim x
    · exact isEmptyElim x
  have h2 {p q : KCone κ X} (h : √κ * dist p q < π) : ∃ γ : ℝ → KCone κ X,
      IsGeodesicSegment γ p q := by
    obtain rfl := h1 h
    exact ⟨fun _ => p, rfl, rfl, by simp⟩
  have h3 {x y z m : KCone κ X} (hm : dist x m + dist m y = dist x y)
      (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
      dist z m = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
    refine dist_eq_cevianDist_of_left hm hp ?_
    obtain rfl := h1 (isModelTriangle_dist hp).lt₂
    rw [dist_self, dist_comm m] at hm
    linarith [dist_nonneg (x := x) (y := m)]
  exact ⟨⟨⟨fun _ _ => h2, fun _ _ _ hm hp => (h3 hm hp).le⟩⟩,
    ⟨⟨fun _ _ => h2, fun _ _ _ hm hp => (h3 hm hp).ge⟩⟩⟩

/-- If the base has curvature at most `1` in the large, the cone has curvature at most `κ` in the
large. -/
theorem isCATSpace_kCone (κ : ℝ) (X : Type*) [EMetricSpace X] [h : IsCATSpace 1 (AngleSpace X)] :
    IsCATSpace κ (KCone κ X) := by
  cases isEmpty_or_nonempty X
  · exact isCATSpace_and_isCBBSpace_of_isEmpty.1
  · exact ⟨coneOver_univ (κ := κ) (X := X) ▸ isCATOn_coneOver h.isCATOn_univ⟩

/-- If the cone has curvature at most `κ` near the apex, the base has curvature at most `1` in the
large. -/
theorem isCATSpace_angleSpace_of_mem_nhds_apex {U : Set (KCone κ X)}
    (hU : U ∈ 𝓝 (apex : KCone κ X)) (h : IsCATOn κ U) : IsCATSpace 1 (AngleSpace X) := by
  obtain ⟨r, hr, hr', h1, h2⟩ := exists_radius_mem hU
  exact ⟨isCATOn_of_mk_mem hr hr' (fun x _ => h1 x) (fun x y z _ _ _ => h2 x y z) h⟩

/-- **The theorem on cones for upper curvature bounds** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 4.7.1 (2) and Remark 4.7.3 for `κ = 0`). For the cone of
curvature `κ` over any space the following are equivalent: curvature at most `κ` in the large;
curvature at most `κ`; the comparison in some neighbourhood of the apex; curvature at most `1` in
the large for the base; the same for each component of finiteness of the base. -/
theorem isCATSpace_kCone_tfae (κ : ℝ) (X : Type*) [EMetricSpace X] : List.TFAE
    [IsCATSpace κ (KCone κ X), CurvatureLE κ (KCone κ X),
      ∃ U ∈ 𝓝 (apex : KCone κ X), IsCATOn κ U, IsCATSpace 1 (AngleSpace X),
      ∀ x : X, IsCATSpace 1 (LengthStructures.finiteComponent x)] := by
  tfae_have 1 → 2 := fun _ => inferInstance
  tfae_have 2 → 3 := fun h => h.exists_isCATOn _
  tfae_have 3 → 4 := fun ⟨_, hU, h⟩ => isCATSpace_angleSpace_of_mem_nhds_apex hU h
  tfae_have 4 → 1 := fun _ => isCATSpace_kCone κ X
  tfae_have 4 ↔ 5 := isCATSpace_angleSpace_iff_finiteComponent
  tfae_finish

theorem isCATSpace_kCone_iff :
    IsCATSpace κ (KCone κ X) ↔ IsCATSpace 1 (AngleSpace X) :=
  (isCATSpace_kCone_tfae κ X).out 1 4

theorem curvatureLE_kCone_iff :
    CurvatureLE κ (KCone κ X) ↔ IsCATSpace 1 (AngleSpace X) :=
  (isCATSpace_kCone_tfae κ X).out 2 4

/-! ### Lower bounds in the large -/

/-- If the base has curvature at least `1` in the large and the triangles have perimeter at most
`2π`, the cone has curvature at least `κ` in the large. -/
theorem isCBBSpace_kCone (κ : ℝ) [h : IsCBBSpace 1 (AngleSpace X)]
    (hper : ∀ x y z : X, angDist x y + angDist y z + angDist z x ≤ 2 * π) :
    IsCBBSpace κ (KCone κ X) := by
  cases isEmpty_or_nonempty X
  · exact isCATSpace_and_isCBBSpace_of_isEmpty.2
  · refine ⟨coneOver_univ (κ := κ) (X := X) ▸ isCBBOn_coneOver h.isCBBOn_univ
      (fun x _ y _ z _ => hper _ _ _) fun x _ y _ z _ w hw hxy h1 =>
        min_le_dist_of_perimeter_eq dist_angleSpace_le hw hxy h1⟩

/-- If the cone has curvature at least `κ` near the apex, the base has curvature at least `1` in the
large. -/
theorem isCBBSpace_angleSpace_of_mem_nhds_apex {U : Set (KCone κ X)}
    (hU : U ∈ 𝓝 (apex : KCone κ X)) (h : IsCBBOn κ U) : IsCBBSpace 1 (AngleSpace X) := by
  obtain ⟨r, hr, hr', h1, h2⟩ := exists_radius_mem hU
  exact ⟨isCBBOn_of_mk_mem hr hr' (fun x _ => h1 x) (fun x y z _ _ _ => h2 x y z) h⟩

/-- If the cone has curvature at least `κ` near the apex, it has curvature at least `κ` near every
point. -/
theorem curvatureGE_kCone_of_mem_nhds_apex {U : Set (KCone κ X)}
    (hU : U ∈ 𝓝 (apex : KCone κ X)) (h : IsCBBOn κ U) : CurvatureGE κ (KCone κ X) := by
  have h1 := isCBBSpace_angleSpace_of_mem_nhds_apex hU h
  refine ⟨fun p => ?_⟩
  by_cases h2 : p = apex
  · exact h2 ▸ ⟨U, hU, h⟩
  by_cases h3 : p = coapex
  · subst h3
    have hκ : 0 < κ := by
      by_contra! h4
      refine h2 ?_
      rw [← radius_eq_zero_iff, radius_coapex, sqrt_eq_zero_of_nonpos h4, div_zero]
    refine ⟨reflection hκ X '' U, ?_, ?_⟩
    · rw [← reflection_apex hκ]
      exact (reflection hκ X).toHomeomorph.isOpenMap.image_mem_nhds hU
    · have := h.image one_pos (fun x y => by rw [(reflection hκ X).dist_eq, one_mul])
        (reflection hκ X).surjective
      rwa [one_pow, div_one] at this
  · exact forall_isCBBOn_iff_curvatureGE.2 inferInstance p h2 h3

/-- **If the cone has curvature at least `κ`, the triangles in the base have perimeter at most
`2π`**, for the distances truncated at `π`: these are the angles of three rays at the apex, and
three angles have sum at most `2π`. -/
theorem angDist_add_add_le [h : CurvatureGE κ (KCone κ X)] (x y z : X) :
    angDist x y + angDist y z + angDist z x ≤ 2 * π := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_radius κ
  have hρ'' : √κ * ρ ≤ π := by linarith [pi_pos]
  have := AlexandrovSpaces.CurvatureGE.upperAngle_add_add_le (κ := κ) hρ hρ hρ
    (isShortestOn_ray hρ'' x) (isShortestOn_ray hρ'' y) (isShortestOn_ray hρ'' z)
    (by rw [KCone.mk_zero, KCone.mk_zero]) (by rw [KCone.mk_zero, KCone.mk_zero])
  rwa [(hasAngle_ray κ x y).upperAngle_eq, (hasAngle_ray κ y z).upperAngle_eq,
    (hasAngle_ray κ z x).upperAngle_eq] at this

/-- **The theorem on cones for lower curvature bounds** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 4.7.1 (3) and Remark 4.7.3 for `κ = 0`). For the cone of
curvature `κ` over any space the following are equivalent: curvature at least `κ` in the large;
curvature at least `κ`; the comparison in some neighbourhood of the apex; curvature at least `1` in
the large for the base with the truncated distances, whose triangles have perimeter at most
`2π`. -/
theorem isCBBSpace_kCone_tfae (κ : ℝ) (X : Type*) [EMetricSpace X] : List.TFAE
    [IsCBBSpace κ (KCone κ X), CurvatureGE κ (KCone κ X),
      ∃ U ∈ 𝓝 (apex : KCone κ X), IsCBBOn κ U,
      IsCBBSpace 1 (AngleSpace X) ∧
        ∀ x y z : X, angDist x y + angDist y z + angDist z x ≤ 2 * π] := by
  tfae_have 1 → 2 := fun _ => inferInstance
  tfae_have 2 → 3 := fun h => h.exists_isCBBOn _
  tfae_have 3 → 4 := fun ⟨_, hU, h⟩ =>
    have := curvatureGE_kCone_of_mem_nhds_apex hU h
    ⟨isCBBSpace_angleSpace_of_mem_nhds_apex hU h, angDist_add_add_le (κ := κ)⟩
  tfae_have 4 → 1 := fun ⟨_, h⟩ => isCBBSpace_kCone κ h
  tfae_finish

theorem isCBBSpace_kCone_iff :
    IsCBBSpace κ (KCone κ X) ↔ IsCBBSpace 1 (AngleSpace X) ∧
      ∀ x y z : X, angDist x y + angDist y z + angDist z x ≤ 2 * π :=
  (isCBBSpace_kCone_tfae κ X).out 1 4

theorem curvatureGE_kCone_iff :
    CurvatureGE κ (KCone κ X) ↔ IsCBBSpace 1 (AngleSpace X) ∧
      ∀ x y z : X, angDist x y + angDist y z + angDist z x ≤ 2 * π :=
  (isCBBSpace_kCone_tfae κ X).out 2 4

end TopComb.ConeCurvature
