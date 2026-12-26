module

public import TopComb.ConeCurvature.ModelComparison
public import TopComb.ConeCurvature.Betweenness
import TopComb.ModelSpaces.FullPerimeter

/-!
# Curvature bounds for parts of a cone and parts of the base

Let `V` be a set in the base `X` of the cone `KCone κ X`. The base has the distance truncated at `π`
(`AngleSpace X`), and `coneOver κ V` is the part of the cone over `V`, with the poles if `V` is not
empty.

* `isCATOn_coneOver`: if the comparison with the unit sphere holds for triangles with vertices in
  `V`, curvature at most `1`, then the comparison with the plane of curvature `κ` holds for all
  triangles with vertices in `coneOver κ V`. There is no condition on the perimeters in `V`:
  triangles over large triangles satisfy the comparison without any hypothesis
  (`sideDist_min_le_cevianDist`).
* `isCBBOn_coneOver`: the same for curvature at least `1`, if the triangles in `V` have perimeter at
  most `2π`, and the comparison holds also for perimeter `2π`.
* `isCATOn_of_mk_mem`, `isCBBOn_of_mk_mem`: the converse. It is enough to have the comparison for
  triangles with the vertices `(r, x)`, `x ∈ V`, for one radius `r`.

The source is the proof of Theorem 4.7.1 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), which is the case `κ = 0`. There a triangle over a triangle of perimeter more than
`2π` is compared with a triangle in the cone over a long circle; here an inequality in the model
space is used.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.ModelSpaces
open scoped ENNReal Topology

namespace TopComb.ConeCurvature

variable {κ r s t : ℝ} {X : Type*} [EMetricSpace X] {V : Set (AngleSpace X)}

/-- The part of the cone over a set `V` of points of the base. -/
def coneOver (κ : ℝ) (V : Set (AngleSpace X)) : Set (KCone κ X) :=
  {p | ∃ r x, 0 ≤ r ∧ √κ * r ≤ π ∧ toAngleSpace x ∈ V ∧ mk κ r x = p}

theorem mk_mem_coneOver {x : X} (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hx : toAngleSpace x ∈ V) :
    mk κ r x ∈ coneOver κ V := ⟨r, x, hr, hr', hx, rfl⟩

theorem coneOver_univ [Nonempty X] : coneOver κ (univ : Set (AngleSpace X)) = univ :=
  eq_univ_of_forall fun p => by
    obtain ⟨x, hx⟩ := p.exists_eq_mk
    exact ⟨_, x, radius_nonneg p, sqrt_mul_radius_le p, mem_univ _, hx.symm⟩

/-! ### Triangles in the cone -/

/-- The data of a triangle in the cone and a point of a side, in terms of the base. -/
private theorem exists_data {x y z : X} {m : KCone κ X} (hr : 0 ≤ r) (hr' : √κ * r ≤ π)
    (hs : 0 ≤ s) (hs' : √κ * s ≤ π) (ht : 0 ≤ t) (ht' : √κ * t ≤ π)
    (hm : dist (mk κ r x) m + dist m (mk κ s y) = dist (mk κ r x) (mk κ s y))
    (hp : √κ * (dist (mk κ r x) (mk κ s y) + dist (mk κ s y) (mk κ t z) +
      dist (mk κ t z) (mk κ r x)) < 2 * π) :
    ∃ ρ w, 0 ≤ ρ ∧ √κ * ρ ≤ π ∧ angDist x w + angDist w y = angDist x y ∧
      (angDist x y = π → w = x ∨ w = y) ∧
      sideDist κ r ρ (angDist x w) + sideDist κ ρ s (angDist w y) =
        sideDist κ r s (angDist x w + angDist w y) ∧
      √κ * (sideDist κ r s (angDist x w + angDist w y) + sideDist κ s t (angDist y z) +
        sideDist κ t r (angDist z x)) < 2 * π ∧
      dist (mk κ t z) m = sideDist κ t ρ (angDist z w) ∧
      cevianDist κ (dist (mk κ t z) (mk κ r x)) (dist (mk κ t z) (mk κ s y)) (dist (mk κ r x) m)
        (dist m (mk κ s y)) = cevianDist κ (sideDist κ t r (angDist z x))
          (sideDist κ t s (angDist y z)) (sideDist κ r ρ (angDist x w))
          (sideDist κ ρ s (angDist w y)) := by
  have hd : √κ * dist (mk κ r x) (mk κ s y) < π := (isModelTriangle_dist hp).lt₂
  obtain ⟨w, hmw, hw, hw'⟩ := exists_base_of_between hr hr' hs hs' hm hd
  have hρ := radius_nonneg m
  have hρ' := sqrt_mul_radius_le m
  generalize radius m = ρ at hmw hρ hρ'
  subst hmw
  rw [dist_mk_mk hr hr' hs hs', dist_mk_mk hs hs' ht ht', dist_mk_mk ht ht' hr hr'] at hp
  rw [dist_mk_mk hr hr' hs hs', dist_mk_mk hr hr' hρ hρ', dist_mk_mk hρ hρ' hs hs'] at hm
  refine ⟨ρ, w, hρ, hρ', hw, hw', by rwa [hw], by rwa [hw], dist_mk_mk ht ht' hρ hρ' z w, ?_⟩
  rw [dist_mk_mk ht ht' hr hr', dist_mk_mk ht ht' hs hs', dist_mk_mk hr hr' hρ hρ',
    dist_mk_mk hρ hρ' hs hs', angDist_comm z y]

/-! ### From the base to the cone -/

/-- **Upper bounds: from the base to the cone.** If `V` has curvature at most `1` in the sense of
triangles, then the part of the cone over `V` has curvature at most `κ`. -/
theorem isCATOn_coneOver (h : IsCATOn 1 V) : IsCATOn κ (coneOver κ V) := by
  constructor
  · rintro _ _ ⟨r, x, hr, hr', hx, rfl⟩ ⟨s, y, hs, hs', hy, rfl⟩ -
    exact exists_isGeodesicSegment_mk hr hr' hs hs' fun h0 =>
      h.exists_isGeodesicSegment hx hy (by rwa [sqrt_one, one_mul, dist_toAngleSpace])
  · rintro _ _ _ m ⟨r, x, hr, hr', hx, rfl⟩ ⟨s, y, hs, hs', hy, rfl⟩ ⟨t, z, ht, ht', hz, rfl⟩ hm hp
    obtain ⟨ρ, w, hρ, hρ', hw, -, hm', hp', e1, e2⟩ := exists_data hr hr' hs hs' ht ht' hm hp
    rw [e1, e2]
    rcases lt_or_ge (angDist x y + angDist y z + angDist z x) (2 * π) with h1 | h1
    · have h2 : √1 * (dist (toAngleSpace x) (toAngleSpace y) + dist (toAngleSpace y)
          (toAngleSpace z) + dist (toAngleSpace z) (toAngleSpace x)) < 2 * π := by
        rwa [sqrt_one, one_mul]
      have h3 := isModelTriangle_dist_add (x := toAngleSpace x) (y := toAngleSpace y)
        (m := toAngleSpace w) hw h2
      have h4 := h.dist_le hx hy hz (m := toAngleSpace w) hw h2
      simp only [dist_toAngleSpace, angDist_comm z y] at h3 h4
      rw [cevianDist_sideDist hr hr' hs hs' ht ht' hρ hρ' (angDist_nonneg _ _) (angDist_nonneg _ _)
        hm' hp' h3]
      exact sideDist_le_sideDist ht ht' hρ hρ' (angDist_nonneg _ _) h4
        (by simpa using sqrt_mul_cevianDist_le 1 _ _ _ _)
    · refine le_trans ?_ (sideDist_min_le_cevianDist hr hr' hs hs' ht ht' hρ hρ'
        (angDist_nonneg _ _) (angDist_nonneg _ _) hm' hp' (angDist_le_pi _ _) (angDist_le_pi _ _)
        (by rw [hw]; exact angDist_le_pi _ _) (by rw [hw]; linarith))
      refine sideDist_le_sideDist ht ht' hρ hρ' (angDist_nonneg _ _)
        (le_min (le_min (angDist_triangle _ _ _) ?_) (angDist_le_pi _ _)) (min_le_right _ _)
      have := angDist_triangle z y w
      rwa [angDist_comm z y, angDist_comm y w] at this

/-- **Lower bounds: from the base to the cone.** Let `V` have curvature at least `1` in the sense of
triangles, let the triangles with vertices in `V` have perimeter at most `2π`, and let the
comparison hold also for the perimeter `2π`, where the triangle is compared with a great circle.
Then the part of the cone over `V` has curvature at least `κ`. -/
theorem isCBBOn_coneOver (h : IsCBBOn 1 V)
    (hper : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, dist x y + dist y z + dist z x ≤ 2 * π)
    (heq : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∀ w, dist x w + dist w y = dist x y → dist x y < π →
      dist x y + dist y z + dist z x = 2 * π →
      min (dist z x + dist x w) (dist z y + dist w y) ≤ dist z w) :
    IsCBBOn κ (coneOver κ V) := by
  constructor
  · rintro _ _ ⟨r, x, hr, hr', hx, rfl⟩ ⟨s, y, hs, hs', hy, rfl⟩ -
    exact exists_isGeodesicSegment_mk hr hr' hs hs' fun h0 =>
      h.exists_isGeodesicSegment hx hy (by rwa [sqrt_one, one_mul, dist_toAngleSpace])
  · rintro _ _ _ m ⟨r, x, hr, hr', hx, rfl⟩ ⟨s, y, hs, hs', hy, rfl⟩ ⟨t, z, ht, ht', hz, rfl⟩ hm hp
    obtain ⟨ρ, w, hρ, hρ', hw, hw', hm', hp', e1, e2⟩ := exists_data hr hr' hs hs' ht ht' hm hp
    rw [e1, e2]
    rcases (hper _ hx _ hy _ hz).lt_or_eq with h1 | h1
    · have h2 : √1 * (dist (toAngleSpace x) (toAngleSpace y) + dist (toAngleSpace y)
          (toAngleSpace z) + dist (toAngleSpace z) (toAngleSpace x)) < 2 * π := by
        rwa [sqrt_one, one_mul]
      have h3 := isModelTriangle_dist_add (x := toAngleSpace x) (y := toAngleSpace y)
        (m := toAngleSpace w) hw h2
      have h4 := h.le_dist hx hy hz (m := toAngleSpace w) hw h2
      simp only [dist_toAngleSpace, angDist_comm z y] at h3 h4
      rw [cevianDist_sideDist hr hr' hs hs' ht ht' hρ hρ' (angDist_nonneg _ _) (angDist_nonneg _ _)
        hm' hp' h3]
      exact sideDist_le_sideDist ht ht' hρ hρ' (cevianDist_nonneg _ _ _ _ _) h4 (angDist_le_pi _ _)
    · have h2 := heq _ hx _ hy _ hz (toAngleSpace w) hw
      simp only [dist_toAngleSpace, angDist_comm z y] at h1 h2
      rw [cevianDist_sideDist_of_eq hr hr' hs hs' ht ht' hρ hρ' (angDist_nonneg _ _)
        (angDist_nonneg _ _) hm' hp' (angDist_le_pi _ _) (angDist_le_pi _ _)
        (by rw [hw]; exact angDist_le_pi _ _) (by rw [hw]; linarith)]
      refine sideDist_le_sideDist ht ht' hρ hρ' (le_min (add_nonneg (angDist_nonneg _ _)
        (angDist_nonneg _ _)) (add_nonneg (angDist_nonneg _ _) (angDist_nonneg _ _))) ?_
        (angDist_le_pi _ _)
      rcases (angDist_le_pi x y).lt_or_eq with h3 | h3
      · exact h2 h3 h1
      · rcases hw' h3 with rfl | rfl
        · exact (min_le_left _ _).trans (by simp)
        · exact (min_le_right _ _).trans (by simp [angDist_comm])

/-- In a space of curvature at least `1` with distances at most `π` the comparison holds for
triangles of perimeter `2π`. -/
theorem min_le_dist_of_perimeter_eq {A : Type*} [MetricSpace A] [IsCBBSpace 1 A]
    (hA : ∀ a b : A, dist a b ≤ π) {x y z w : A} (hw : dist x w + dist w y = dist x y)
    (hxy : dist x y < π) (h : dist x y + dist y z + dist z x = 2 * π) :
    min (dist z x + dist x w) (dist z y + dist w y) ≤ dist z w := by
  rcases (hA y z).lt_or_eq with h1 | h1
  · rcases (hA z x).lt_or_eq with h2 | h2
    · have h3 := IsCBBSpace.le_dist_of_perimeter_le (κ := 1) one_pos hw
        (by rwa [sqrt_one, one_mul]) (by rwa [sqrt_one, one_mul]) (by rwa [sqrt_one, one_mul])
        (by rw [sqrt_one, one_mul, h])
      rwa [cevianDist_of_perimeter_eq one_pos dist_nonneg dist_nonneg (by rwa [sqrt_one, one_mul])
        (by rwa [sqrt_one, one_mul, dist_comm z y]) (by rwa [sqrt_one, one_mul, hw])
        (by rw [sqrt_one, one_mul, hw, dist_comm z y]; linarith)] at h3
    · refine (min_le_right _ _).trans ?_
      have := dist_triangle z w x
      rw [dist_comm z y]
      linarith [dist_comm w x]
  · refine (min_le_left _ _).trans ?_
    have := dist_triangle z w y
    linarith [dist_comm z y]

/-! ### From the cone to the base -/

section Converse

variable {U : Set (KCone κ X)} (hr : 0 < r) (hr' : √κ * r < π)
  (hU : ∀ x, toAngleSpace x ∈ V → mk κ r x ∈ U)
  (hper : ∀ x y z, toAngleSpace x ∈ V → toAngleSpace y ∈ V → toAngleSpace z ∈ V →
    √κ * (dist (mk κ r x) (mk κ r y) + dist (mk κ r y) (mk κ r z) + dist (mk κ r z) (mk κ r x))
      < 2 * π)
include hr hr' hU hper

private theorem exists_segment
    (h : ∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π → ∃ γ : ℝ → KCone κ X, IsGeodesicSegment γ x y)
    {x y : AngleSpace X} (hx : x ∈ V) (hy : y ∈ V) (hd : √1 * dist x y < π) :
    ∃ γ : ℝ → AngleSpace X, IsGeodesicSegment γ x y := by
  rw [sqrt_one, one_mul] at hd
  obtain ⟨x, rfl⟩ := toAngleSpace.surjective x
  obtain ⟨y, rfl⟩ := toAngleSpace.surjective y
  obtain ⟨Γ, hΓ⟩ := h _ (hU x hx) _ (hU y hy) (by
    have := hper x y x hx hy hx
    rw [dist_self, add_zero, dist_comm (mk κ r y), ← two_mul, mul_left_comm] at this
    linarith)
  exact exists_isGeodesicSegment_toAngleSpace hr hr' hr hr' hd hΓ

omit hU in
/-- The data of a triangle over a triangle of the base with all radii equal to `r`. -/
private theorem exists_data_of_base {x y z w : X} (hx : toAngleSpace x ∈ V)
    (hy : toAngleSpace y ∈ V) (hz : toAngleSpace z ∈ V)
    (hw : dist (toAngleSpace x) (toAngleSpace w) + dist (toAngleSpace w) (toAngleSpace y) =
      dist (toAngleSpace x) (toAngleSpace y))
    (hp : √1 * (dist (toAngleSpace x) (toAngleSpace y) + dist (toAngleSpace y) (toAngleSpace z) +
      dist (toAngleSpace z) (toAngleSpace x)) < 2 * π) :
    ∃ ρ, 0 < ρ ∧ √κ * ρ < π ∧
      dist (mk κ r x) (mk κ ρ w) + dist (mk κ ρ w) (mk κ r y) = dist (mk κ r x) (mk κ r y) ∧
      dist (mk κ r z) (mk κ ρ w) = sideDist κ r ρ (angDist z w) ∧
      cevianDist κ (dist (mk κ r z) (mk κ r x)) (dist (mk κ r z) (mk κ r y))
        (dist (mk κ r x) (mk κ ρ w)) (dist (mk κ ρ w) (mk κ r y)) =
        sideDist κ r ρ (cevianDist 1 (angDist z x) (angDist z y) (angDist x w) (angDist w y)) := by
  have h3 := isModelTriangle_dist_add hw hp
  have h4 := h3.lt₂
  rw [sqrt_one, one_mul] at h4
  have hper := hper x y z hx hy hz
  simp only [dist_toAngleSpace] at hw h3 h4
  obtain ⟨ρ, hρ, hρ', h5⟩ := exists_radius_of_add_lt_pi hr hr' hr hr' (angDist_nonneg x w)
    (angDist_nonneg w y) h4
  refine ⟨ρ, hρ, hρ', ?_, dist_mk_mk hr.le hr'.le hρ.le hρ'.le _ _, ?_⟩
  · rw [dist_mk_mk hr.le hr'.le hr.le hr'.le, dist_mk_mk hr.le hr'.le hρ.le hρ'.le,
      dist_mk_mk hρ.le hρ'.le hr.le hr'.le, h5, hw]
  · simp only [dist_mk_mk hr.le hr'.le hr.le hr'.le, dist_mk_mk hr.le hr'.le hρ.le hρ'.le,
      dist_mk_mk hρ.le hρ'.le hr.le hr'.le] at hper ⊢
    rw [angDist_comm y z] at hper
    exact cevianDist_sideDist hr.le hr'.le hr.le hr'.le hr.le hr'.le hρ.le hρ'.le
      (angDist_nonneg _ _) (angDist_nonneg _ _) h5 (by rwa [hw]) h3

/-- **Upper bounds: from the cone to the base.** Let `U` be a set in the cone with curvature at most
`κ` in the sense of triangles, which contains the points `(r, x)`, `x ∈ V`, for one radius `r`. If
the triangles with these vertices have perimeter less than `2π / √κ`, then `V` has curvature at most
`1`. -/
theorem isCATOn_of_mk_mem (h : IsCATOn κ U) : IsCATOn 1 V := by
  refine ⟨exists_segment hr hr' hU hper fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun {x y z w} hx hy hz hw hp => ?_⟩
  obtain ⟨x, rfl⟩ := toAngleSpace.surjective x
  obtain ⟨y, rfl⟩ := toAngleSpace.surjective y
  obtain ⟨z, rfl⟩ := toAngleSpace.surjective z
  obtain ⟨w, rfl⟩ := toAngleSpace.surjective w
  obtain ⟨ρ, hρ, hρ', h1, h2, h3⟩ := exists_data_of_base hr hr' hper hx hy hz hw hp
  have h4 := h.dist_le (hU x hx) (hU y hy) (hU z hz) h1 (hper x y z hx hy hz)
  rw [h2, h3] at h4
  exact not_lt.1 fun h5 => h4.not_gt
    (sideDist_lt_sideDist hr hr' hρ hρ' (cevianDist_nonneg _ _ _ _ _) h5 (angDist_le_pi _ _))

/-- **Lower bounds: from the cone to the base.** Let `U` be a set in the cone with curvature at
least `κ` in the sense of triangles, which contains the points `(r, x)`, `x ∈ V`, for one radius
`r`. If the triangles with these vertices have perimeter less than `2π / √κ`, then `V` has curvature
at least `1`. -/
theorem isCBBOn_of_mk_mem (h : IsCBBOn κ U) : IsCBBOn 1 V := by
  refine ⟨exists_segment hr hr' hU hper fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun {x y z w} hx hy hz hw hp => ?_⟩
  obtain ⟨x, rfl⟩ := toAngleSpace.surjective x
  obtain ⟨y, rfl⟩ := toAngleSpace.surjective y
  obtain ⟨z, rfl⟩ := toAngleSpace.surjective z
  obtain ⟨w, rfl⟩ := toAngleSpace.surjective w
  obtain ⟨ρ, hρ, hρ', h1, h2, h3⟩ := exists_data_of_base hr hr' hper hx hy hz hw hp
  have h4 := h.le_dist (hU x hx) (hU y hy) (hU z hz) h1 (hper x y z hx hy hz)
  rw [h2, h3] at h4
  exact not_lt.1 fun h5 => h4.not_gt
    (sideDist_lt_sideDist hr hr' hρ hρ' (angDist_nonneg _ _) h5
      (by simpa using sqrt_mul_cevianDist_le 1 _ _ _ _))

end Converse

end TopComb.ConeCurvature
