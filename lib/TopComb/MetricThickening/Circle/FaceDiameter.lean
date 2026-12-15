module

public import TopComb.MetricThickening.Circle.Faces
public import TopComb.Rips.CircleSample
public import TopComb.Rips.Critical.GeoSphere

@[expose] public section

/-!
# Faces of `B_2` and `B_4` are simplices of small diameter (Corollary 12 for `k ≤ 2`)

Corollary 12 of arXiv:1907.06276 (cited there from Sinn and Vinzant) states that every face of
`B_{2k}` is a simplex whose vertex set `Z ⊆ S¹` has diameter at most `2π(k − 1)/(2k − 1)` on the
circle. For `k ≤ 2` it follows from Theorem 11: every proper face of `B_{2k}` is `conv(sm_{2k}(Z))`
for a finite set `Z` of angles whose moment points are affinely independent
(`AffineIndepOn ℝ (symTrigMoment k) Z`) and whose points `circlePoint '' Z` of the geodesic circle
have diameter at most `2π(k − 1)/(2k − 1)` (`exists_vertices_properFace_one`,
`exists_vertices_properFace_two`, `exists_vertices_properFace_le_two`).

A point of `B_{2k}` lies on the boundary exactly when it lies in a proper face
(`mem_frontier_orbitope_iff`), and the moment points `sm_{2k}(t)` are extreme points of `B_{2k}`
for `k ∈ {1, 2}` (`symTrigMoment_mem_extremePoints`).
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb TopComb.Circle TopComb.Rips

/-- Two angles with the same moment point `sm_{2k}` (`k ≥ 1`) are the same point of the circle. -/
theorem angle_eq_of_symTrigMoment_eq {k : ℕ} (hk : 1 ≤ k) {s t : ℝ}
    (h : symTrigMoment k s = symTrigMoment k t) : (s : Real.Angle) = t := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * k)) => v ⟨0, by omega⟩) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * k)) => v ⟨1, by omega⟩) h
  simp [symTrigMoment] at h0 h1
  exact Real.Angle.cos_sin_inj h0 h1

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  norm_num

/-- Two points of the geodesic circle whose angles `s`, `t` have `cos(s − t) ≥ −1/2` are at
distance at most `2π/3`. -/
theorem dist_circlePoint_le_of_cos {s t : ℝ} (h : -1 / 2 ≤ cos (s - t)) :
    dist (GeoSphere.ofSphere (circlePoint s)) (GeoSphere.ofSphere (circlePoint t)) ≤
      2 * π / 3 := by
  rw [GeoSphere.dist_eq_theta, GeoSphere.toSphere_ofSphere, GeoSphere.toSphere_ofSphere,
    angle_circlePoint_eq_arccos]
  calc arccos (cos (s - t)) ≤ arccos (cos (2 * π / 3)) :=
        arccos_le_arccos (by rw [cos_two_pi_div_three]; exact h)
    _ = 2 * π / 3 := arccos_cos (by positivity) (by linarith [pi_pos])

/-- A set of angles whose pairwise differences have cosine at least `−1/2` has diameter at most
`2π/3` on the geodesic circle. -/
theorem diam_circlePoint_le_of_cos {Z : Set ℝ} (h : ∀ s ∈ Z, ∀ t ∈ Z, -1 / 2 ≤ cos (s - t)) :
    Metric.diam (circlePoint '' Z : Set (GeoSphere 1)) ≤ 2 * π / 3 := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  exact dist_circlePoint_le_of_cos (h s hs t ht)

/-- If `cos 3x = 1`, then `cos x ∈ {1, −1/2}`; in particular `cos x ≥ −1/2`. -/
theorem neg_half_le_cos_of_cos_three_mul_eq_one {x : ℝ} (h : cos (3 * x) = 1) :
    -1 / 2 ≤ cos x := by
  rw [cos_three_mul] at h
  have h1 := cos_le_one x
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg (2 * cos x + 1)]

/-- The two endpoints of an edge (`0 < d < 2π`) have affinely independent moment points. -/
theorem affineIndepOn_symTrigMoment_pair {k : ℕ} (hk : 1 ≤ k) (t : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hd : d < 2 * π) : AffineIndepOn ℝ (symTrigMoment k) {t, t + d} := by
  refine (affineIndepOn_pair_iff ℝ (by linarith : t ≠ t + d)).2 fun h => ?_
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (angle_eq_of_symTrigMoment_eq hk h)
  have h1 : (n : ℝ) < 0 := by nlinarith [pi_pos]
  have h2 : (-1 : ℝ) < n := by nlinarith [pi_pos]
  have h1' : n < 0 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  omega

/-- The vertices of a triangle `t, t + 2π/3, t + 4π/3` have affinely independent moment points
`sm_4`. -/
theorem affineIndepOn_symTrigMoment_triangle (t : ℝ) :
    AffineIndepOn ℝ (symTrigMoment 2) {t, t + 2 * π / 3, t + 4 * π / 3} := by
  have hb : t + 2 * π / 3 ≠ t := by linarith [pi_pos]
  have hc : t + 4 * π / 3 ≠ t := by linarith [pi_pos]
  have hbc : t + 2 * π / 3 ≠ t + 4 * π / 3 := by linarith [pi_pos]
  rw [affineIndepOn_iff_linearIndepOn_vsub (mem_insert t _)]
  have e : ({t, t + 2 * π / 3, t + 4 * π / 3} : Set ℝ) \ {t} = {t + 2 * π / 3, t + 4 * π / 3} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact absurd h hx
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hb⟩
      · exact ⟨Or.inr (Or.inr rfl), hc⟩
  rw [e]
  -- Two functionals `cos(τ − t ∓ π/3)` separate the differences.
  have hℓ : ∀ x τ, inner ℝ (rotEvenCoeff 1 0 x) (symTrigMoment 2 τ) = cos (τ - x) := fun x τ => by
    change rakedPoly 2 _ τ = _
    rw [rakedPoly_rotEvenCoeff]
    ring
  have v1 : inner ℝ (rotEvenCoeff 1 0 (t + π / 3))
      (symTrigMoment 2 (t + 2 * π / 3) -ᵥ symTrigMoment 2 t) = 0 := by
    rw [vsub_eq_sub, inner_sub_right, hℓ, hℓ, show t + 2 * π / 3 - (t + π / 3) = π / 3 by ring,
      show t - (t + π / 3) = -(π / 3) by ring, cos_neg, sub_self]
  have v2 : inner ℝ (rotEvenCoeff 1 0 (t + π / 3))
      (symTrigMoment 2 (t + 4 * π / 3) -ᵥ symTrigMoment 2 t) = -3 / 2 := by
    rw [vsub_eq_sub, inner_sub_right, hℓ, hℓ, show t + 4 * π / 3 - (t + π / 3) = π by ring,
      show t - (t + π / 3) = -(π / 3) by ring, cos_neg, cos_pi, cos_pi_div_three]
    norm_num
  have v3 : inner ℝ (rotEvenCoeff 1 0 (t - π / 3))
      (symTrigMoment 2 (t + 2 * π / 3) -ᵥ symTrigMoment 2 t) = -3 / 2 := by
    rw [vsub_eq_sub, inner_sub_right, hℓ, hℓ, show t + 2 * π / 3 - (t - π / 3) = π by ring,
      show t - (t - π / 3) = π / 3 by ring, cos_pi, cos_pi_div_three]
    norm_num
  refine (linearIndepOn_pair_iff _ hbc ?_).2 fun c h => ?_
  · intro h0
    rw [h0, inner_zero_right] at v3
    norm_num at v3
  · have h' := congrArg (inner ℝ (rotEvenCoeff 1 0 (t + π / 3))) h
    rw [inner_smul_right, v1, v2, mul_zero] at h'
    norm_num at h'

/-- `sm_2(t)` is an extreme point of `B_2`, and `sm_4(t)` one of `B_4`. -/
theorem symTrigMoment_mem_extremePoints {k : ℕ} (hk : k = 1 ∨ k = 2) (t : ℝ) :
    symTrigMoment k t ∈ (orbitope k).extremePoints ℝ := by
  rcases hk with rfl | rfl
  · exact (isProperFace_vertex_one t).2.2.1.mem_extremePoints
  · exact (isProperFace_vertex_two t).2.2.1.mem_extremePoints

/-- **Corollary 12** of arXiv:1907.06276 for `k = 2`. Every proper face of `B_4` is a simplex
`conv(sm_4(Z))`, with affinely independent vertices `sm_4(Z)`, whose vertex set `Z ⊆ S¹` has
diameter at most `2π/3` on the circle. -/
theorem exists_vertices_properFace_two {F : Set (EuclideanSpace ℝ (Fin (2 * 2)))}
    (hF : IsProperFace (orbitope 2) F) :
    ∃ Z : Finset ℝ, F = convexHull ℝ (symTrigMoment 2 '' Z) ∧
      AffineIndepOn ℝ (symTrigMoment 2) (Z : Set ℝ) ∧
      Metric.diam (circlePoint '' (Z : Set ℝ) : Set (GeoSphere 1)) ≤ 2 * π / 3 := by
  rcases (isProperFace_orbitope_two_iff F).1 hF with ⟨t, rfl⟩ | ⟨t, d, hd0, hd, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨{t}, by simp, by simp, ?_⟩
    rw [Finset.coe_singleton]
    refine diam_circlePoint_le_of_cos ?_
    rintro s rfl u rfl
    rw [sub_self, cos_zero]
    norm_num
  · refine ⟨{t, t + d}, by simp, by
      simpa using affineIndepOn_symTrigMoment_pair (le_refl _ |>.trans (by norm_num)) t hd0
        (by linarith [pi_pos]), ?_⟩
    rw [Finset.coe_pair]
    refine diam_circlePoint_le_of_cos ?_
    have hcd : -1 / 2 ≤ cos d := by
      rw [← cos_two_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hd0.le (by linarith [pi_pos]) hd
    rintro s (rfl | rfl) u (rfl | rfl)
    · rw [sub_self, cos_zero]; norm_num
    · rw [show s - (s + d) = -d by ring, cos_neg]; exact hcd
    · rw [show u + d - u = d by ring]; exact hcd
    · rw [sub_self, cos_zero]; norm_num
  · refine ⟨{t, t + 2 * π / 3, t + 4 * π / 3}, by simp [image_insert_eq, image_singleton], by
      simpa using affineIndepOn_symTrigMoment_triangle t, ?_⟩
    rw [Finset.coe_insert, Finset.coe_pair]
    refine diam_circlePoint_le_of_cos ?_
    rintro s (rfl | rfl | rfl) u (rfl | rfl | rfl) <;>
      refine neg_half_le_cos_of_cos_three_mul_eq_one ((cos_eq_one_iff _).2 ?_) <;>
      first
        | (refine ⟨0, ?_⟩; push_cast; ring1)
        | (refine ⟨1, ?_⟩; push_cast; ring1)
        | (refine ⟨-1, ?_⟩; push_cast; ring1)
        | (refine ⟨2, ?_⟩; push_cast; ring1)
        | (refine ⟨-2, ?_⟩; push_cast; ring1)

/-- **Corollary 12** of arXiv:1907.06276 for `k = 1`. Every proper face of the disk `B_2` is a
point `sm_2(t)`: a simplex with one vertex, of diameter `0 = 2π(k − 1)/(2k − 1)`. -/
theorem exists_vertices_properFace_one {F : Set (EuclideanSpace ℝ (Fin (2 * 1)))}
    (hF : IsProperFace (orbitope 1) F) :
    ∃ Z : Finset ℝ, F = convexHull ℝ (symTrigMoment 1 '' Z) ∧
      AffineIndepOn ℝ (symTrigMoment 1) (Z : Set ℝ) ∧
      Metric.diam (circlePoint '' (Z : Set ℝ) : Set (GeoSphere 1)) ≤ 0 := by
  obtain ⟨t, rfl⟩ := (isProperFace_orbitope_one_iff F).1 hF
  refine ⟨{t}, by simp, by simp, ?_⟩
  refine Metric.diam_le_of_forall_dist_le le_rfl ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩
  simp only [Finset.coe_singleton, mem_singleton_iff] at hs hu
  subst hs hu
  exact le_of_eq (dist_self _)

/-- **Corollary 12** of arXiv:1907.06276 for `k ≤ 2`. Every proper face of `B_{2k}` is a simplex
`conv(sm_{2k}(Z))`, with affinely independent vertices `sm_{2k}(Z)`, whose vertex set `Z ⊆ S¹` has
diameter at most `2π(k − 1)/(2k − 1)` on the circle. (For `k = 0`, `B_0` is a point and has no
proper face.) -/
theorem exists_vertices_properFace_le_two {k : ℕ} (hk : k ≤ 2)
    {F : Set (EuclideanSpace ℝ (Fin (2 * k)))}
    (hF : IsProperFace (orbitope k) F) :
    ∃ Z : Finset ℝ, F = convexHull ℝ (symTrigMoment k '' Z) ∧
      AffineIndepOn ℝ (symTrigMoment k) (Z : Set ℝ) ∧
      Metric.diam (circlePoint '' (Z : Set ℝ) : Set (GeoSphere 1)) ≤
        2 * π * ((k : ℝ) - 1) / (2 * k - 1) := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exfalso
    have : Subsingleton (EuclideanSpace ℝ (Fin (2 * 0))) :=
      ⟨fun a b => by ext i; exact absurd i.isLt (by simp)⟩
    obtain ⟨hne, -, hext, hFC⟩ := hF
    have h2 : orbitope 0 = univ := Set.Nonempty.eq_univ ⟨0, zero_mem_orbitope 0⟩
    exact hFC (hne.eq_univ.trans h2.symm)
  · obtain ⟨Z, h1, h2, h3⟩ := exists_vertices_properFace_one hF
    exact ⟨Z, h1, h2, by norm_num; exact h3⟩
  · obtain ⟨Z, h1, h2, h3⟩ := exists_vertices_properFace_two hF
    exact ⟨Z, h1, h2, by norm_num; linarith⟩

/-- A point of `B_{2k}` where a raked polynomial `p ≤ M` has `⟪z, x⟫ = M` lies in the convex hull
of the moment points where `p` attains `M`. -/
theorem mem_convexHull_rakedPoly_max {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k))} {M : ℝ}
    (hle : ∀ t, rakedPoly k z t ≤ M) {x : EuclideanSpace ℝ (Fin (2 * k))} (hx : x ∈ orbitope k)
    (hxM : inner ℝ z x = M) :
    x ∈ convexHull ℝ (symTrigMoment k '' {t | rakedPoly k z t = M}) := by
  set ℓ := innerₛₗ ℝ z
  have h : ∀ y ∈ range (symTrigMoment k), ℓ y ≤ M := by
    rintro _ ⟨t, rfl⟩
    exact hle t
  have e : {y ∈ range (symTrigMoment k) | ℓ y = M} =
      symTrigMoment k '' {t | rakedPoly k z t = M} := by
    ext y
    constructor
    · rintro ⟨⟨t, rfl⟩, hy⟩
      exact ⟨t, hy, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩
  rw [← e, (convexHull_sep_eq_of_le ℓ h).1]
  exact ⟨hx, hxM⟩

/-- The boundary of `B_{2k}` is the union of its proper faces. -/
theorem mem_frontier_orbitope_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin (2 * k))} :
    x ∈ frontier (orbitope k) ↔ ∃ F, IsProperFace (orbitope k) F ∧ x ∈ F := by
  rw [frontier_orbitope]
  constructor
  · rintro ⟨hx, hxi⟩
    obtain ⟨z, hz0, hz⟩ := exists_support_orbitope hxi
    have hle : ∀ t, rakedPoly k z t ≤ inner ℝ z x := fun t => hz _ (symTrigMoment_mem_orbitope k t)
    have hmem := mem_convexHull_rakedPoly_max hle hx rfl
    have hne : ∃ t, rakedPoly k z t = inner ℝ z x := by
      obtain ⟨_, ⟨t, ht, -⟩⟩ := (convexHull_nonempty_iff.1 ⟨x, hmem⟩)
      exact ⟨t, ht⟩
    exact ⟨_, (isProperFace_of_rakedPoly_max hz0 hle hne).1, hmem⟩
  · rintro ⟨F, hF, hxF⟩
    exact ⟨hF.2.2.1.subset hxF, hF.notMem_interior hxF⟩

end TopComb.CircleThickening
