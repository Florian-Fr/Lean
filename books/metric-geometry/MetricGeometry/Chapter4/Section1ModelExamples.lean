module

public import TopComb.ModelSpaces.Overview

/-!
# Chapter 4, Section 1: first examples and the triangle condition

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 103–108: 4.1.5, 4.1.10,
4.1.12–4.1.14.

Spaces of nonpositive and of nonnegative curvature are `CurvatureLE 0 X` and `CurvatureGE 0 X`. The
Euclidean plane is `EuclideanSpace ℝ (Fin 2)`, and shortest paths from `a` to `b` are geodesic
segments on `[0, 1]` (`TauCeti.IsGeodesicSegment`). The direct product is `WithLp 2 (X × Y)`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ModelSpaces
  TopComb.NormalBalls
open scoped Topology

namespace MetricGeometry

/-- **Example 4.1.5** (p. 103): the plane with the norm `|x| + |y|` is neither nonnegatively nor
nonpositively curved. More generally there is no upper and no lower curvature bound. -/
theorem example_4_1_5 :
    (∀ x y : ℝ, ‖WithLp.toLp 1 (x, y)‖ = |x| + |y|) ∧
      ¬CurvatureGE 0 (WithLp 1 (ℝ × ℝ)) ∧ ¬CurvatureLE 0 (WithLp 1 (ℝ × ℝ)) ∧
      ∀ κ : ℝ, ¬CurvatureGE κ (WithLp 1 (ℝ × ℝ)) ∧ ¬CurvatureLE κ (WithLp 1 (ℝ × ℝ)) :=
  ⟨fun x y => by simp [WithLp.prod_norm_eq_of_L1], not_curvatureGE_taxicab 0,
    not_curvatureLE_taxicab 0, fun κ => ⟨not_curvatureGE_taxicab κ, not_curvatureLE_taxicab κ⟩⟩

/-! ### The distance condition and the triangle condition -/

section Conditions

variable {X : Type*} [MetricSpace X]

private theorem perimeter_zero (x y z : X) :
    √(0 : ℝ) * (dist x y + dist y z + dist z x) < 2 * π := by
  rw [sqrt_zero, zero_mul]; positivity

/-- The comparison function `g₀` in terms of the sides. -/
private theorem dist_lineMap_plane {p a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist p (AffineMap.lineMap a b t) =
      cevianDist 0 (dist p a) (dist p b) (t * dist a b) ((1 - t) * dist a b) := by
  have h1 : dist a (AffineMap.lineMap a b t) = t * dist a b := by
    rw [dist_left_lineMap, norm_of_nonneg ht.1]
  have h2 : dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
    rw [dist_lineMap_right, norm_of_nonneg (sub_nonneg.2 ht.2)]
  rw [dist_eq_cevianDist_euclidean (x := a) (y := b) (by rw [h1, h2]; ring), h1, h2]

/-- The point `d'` of the side of a comparison triangle in terms of the sides. -/
private theorem dist_plane {p a b d : EuclideanSpace ℝ (Fin 2)} (hd : d ∈ segment ℝ a b) :
    dist p d = cevianDist 0 (dist p a) (dist p b) (dist a d) (dist a b - dist a d) := by
  have h := dist_add_dist_of_mem_segment hd
  rw [dist_eq_cevianDist_euclidean h, ← h, add_sub_cancel_left]

private theorem exists_plane (a b c : X) : ∃ a' b' c' : EuclideanSpace ℝ (Fin 2),
    dist a' b' = dist a b ∧ dist b' c' = dist b c ∧ dist c' a' = dist c a := by
  obtain ⟨b', a', c', h1, h2, h3⟩ := hasModelTriangles_euclideanPlane _ _ _
    (isModelTriangle_dist (x := b) (y := c) (z := a) (perimeter_zero b c a))
  exact ⟨a', b', c', by rw [dist_comm, h1], h2, by rw [dist_comm, h3, dist_comm]⟩

/-- **Exercise 4.1.10** (p. 107), nonpositive curvature. In a space where any two points are joined
by a shortest path the following conditions are equivalent. Definition 4.1.2: every point has a
neighbourhood `U` such that for `p` in `U` and a shortest path `γ` in `U` the comparison function
`g₀` satisfies `g₀ ≥ g`. Definition 4.1.9: every point has a neighbourhood `U` such that
`|db| ≤ |d'b'|` for all triangles `abc` in `U` and `d ∈ [ac]`. The library form `CurvatureLE 0`. -/
theorem exercise_4_1_10 [IsGeodesicSpace X] : List.TFAE [
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (a b : X) (γ : ℝ → X), IsGeodesicSegment γ a b →
      MapsTo γ (Icc 0 1) U → ∀ p' a' b' : EuclideanSpace ℝ (Fin 2), dist a' b' = dist a b →
      dist p' a' = dist p a → dist p' b' = dist p b →
      ∀ t ∈ Icc (0 : ℝ) 1, dist p (γ t) ≤ dist p' (AffineMap.lineMap a' b' t),
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ a c →
      IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a → MapsTo γ₁ (Icc 0 1) U →
      MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U → ∀ a' b' c' : EuclideanSpace ℝ (Fin 2),
      dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      ∀ d ∈ γ₁ '' Icc 0 1, ∀ d' ∈ segment ℝ a' c', dist a' d' = dist a d → dist d b ≤ dist d' b',
    CurvatureLE 0 X] := by
  tfae_have 1 → 2 := fun H q => by
    obtain ⟨U, hU, h⟩ := H q
    refine ⟨U, hU, ?_⟩
    rintro a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ a' b' c' hab hbc hac _ ⟨t, ht, rfl⟩ d' hd' hd
    have := h b (h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) a c γ₁ h₁ m₁ b' a' c' hac
      (by rw [dist_comm, hab, dist_comm]) hbc t ht
    rw [dist_lineMap_plane ht] at this
    rw [dist_comm, dist_comm d', dist_plane hd', hd, h₁.dist_source_apply ht, hac]
    rw [hac] at this
    convert this using 2
    ring
  tfae_have 2 → 3 := fun H => curvatureLE_iff_forall_segments.2 fun q => by
    obtain ⟨U, hU, h⟩ := H q
    refine ⟨U, hU, fun x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ _ t ht => ?_⟩
    obtain ⟨x', z', y', e1, e2, e3⟩ := exists_plane x z y
    rw [dist_comm y', dist_comm y] at e3
    have := h x z y γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ x' z' y' e1 e2 e3 _ (mem_image_of_mem γ₁ ht)
      (AffineMap.lineMap x' y' t) (segment_eq_image_lineMap ℝ x' y' ▸ mem_image_of_mem _ ht)
      (by rw [dist_left_lineMap, norm_of_nonneg ht.1, h₁.dist_source_apply ht, e3])
    rwa [dist_comm, dist_comm _ z', dist_lineMap_plane ht, e3, e2, dist_comm z', e1,
      dist_comm x z] at this
  tfae_have 3 → 1 := fun H q => by
    obtain ⟨U, hU, h⟩ := H.exists_isCATOn q
    refine ⟨U, hU, fun p hp a b γ hγ m p' a' b' hab hpa hpb t ht => ?_⟩
    rw [dist_lineMap_plane ht, hab, hpa, hpb]
    exact h.dist_apply_le (hγ.source ▸ m (left_mem_Icc.2 zero_le_one))
      (hγ.target ▸ m (right_mem_Icc.2 zero_le_one)) hp (perimeter_zero _ _ _) hγ ht
  tfae_finish

/-- **Exercise 4.1.10** (p. 107), nonnegative curvature: the same equivalence with the inequalities
`g₀ ≤ g` and `|db| ≥ |d'b'|`. -/
theorem exercise_4_1_10_nonneg [IsGeodesicSpace X] : List.TFAE [
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (a b : X) (γ : ℝ → X), IsGeodesicSegment γ a b →
      MapsTo γ (Icc 0 1) U → ∀ p' a' b' : EuclideanSpace ℝ (Fin 2), dist a' b' = dist a b →
      dist p' a' = dist p a → dist p' b' = dist p b →
      ∀ t ∈ Icc (0 : ℝ) 1, dist p' (AffineMap.lineMap a' b' t) ≤ dist p (γ t),
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X), IsGeodesicSegment γ₁ a c →
      IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a → MapsTo γ₁ (Icc 0 1) U →
      MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U → ∀ a' b' c' : EuclideanSpace ℝ (Fin 2),
      dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      ∀ d ∈ γ₁ '' Icc 0 1, ∀ d' ∈ segment ℝ a' c', dist a' d' = dist a d → dist d' b' ≤ dist d b,
    CurvatureGE 0 X] := by
  tfae_have 1 → 2 := fun H q => by
    obtain ⟨U, hU, h⟩ := H q
    refine ⟨U, hU, ?_⟩
    rintro a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ a' b' c' hab hbc hac _ ⟨t, ht, rfl⟩ d' hd' hd
    have := h b (h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)) a c γ₁ h₁ m₁ b' a' c' hac
      (by rw [dist_comm, hab, dist_comm]) hbc t ht
    rw [dist_lineMap_plane ht] at this
    rw [dist_comm, dist_comm (γ₁ t), dist_plane hd', hd, h₁.dist_source_apply ht, hac]
    rw [hac] at this
    convert this using 2
    ring
  tfae_have 2 → 3 := fun H => curvatureGE_iff_forall_segments.2 fun q => by
    obtain ⟨U, hU, h⟩ := H q
    refine ⟨U, hU, fun x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ _ t ht => ?_⟩
    obtain ⟨x', z', y', e1, e2, e3⟩ := exists_plane x z y
    rw [dist_comm y', dist_comm y] at e3
    have := h x z y γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ x' z' y' e1 e2 e3 _ (mem_image_of_mem γ₁ ht)
      (AffineMap.lineMap x' y' t) (segment_eq_image_lineMap ℝ x' y' ▸ mem_image_of_mem _ ht)
      (by rw [dist_left_lineMap, norm_of_nonneg ht.1, h₁.dist_source_apply ht, e3])
    rwa [dist_comm, dist_comm _ z, dist_lineMap_plane ht, e3, e2, dist_comm z', e1,
      dist_comm x z] at this
  tfae_have 3 → 1 := fun H q => by
    obtain ⟨U, hU, h⟩ := H.exists_isCBBOn q
    refine ⟨U, hU, fun p hp a b γ hγ m p' a' b' hab hpa hpb t ht => ?_⟩
    rw [dist_lineMap_plane ht, hab, hpa, hpb]
    exact h.le_dist_apply (hγ.source ▸ m (left_mem_Icc.2 zero_le_one))
      (hγ.target ▸ m (right_mem_Icc.2 zero_le_one)) hp (perimeter_zero _ _ _) hγ ht
  tfae_finish

end Conditions

/-! ### Midpoints of two sides -/

/-- **Exercise 4.1.12** (p. 107), first part: in a space of nonpositive curvature every point has a
neighbourhood such that `2|de| ≤ |ac|` for all `a`, `b`, `c` in it, where `d` and `e` are midpoints
of `a`, `b` and of `b`, `c`. -/
theorem exercise_4_1_12 {X : Type*} [MetricSpace X] [CurvatureLE 0 X] (p : X) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d e : X,
      dist a d = dist a b / 2 → dist d b = dist a b / 2 → dist b e = dist b c / 2 →
      dist e c = dist b c / 2 → 2 * dist d e ≤ dist a c :=
  CurvatureLE.exists_nhds_two_mul_dist_midpoints_le p

/-- **Exercise 4.1.12** (p. 107), second part: there is a normed space with `2|de| = |ac|` for all
triangles that is not nonpositively curved. Its norm is strictly convex, so shortest paths are
unique. -/
theorem exercise_4_1_12_converse : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
    StrictConvexSpace ℝ V ∧ (∀ a b c d e : V, dist a d = dist a b / 2 → dist d b = dist a b / 2 →
      dist b e = dist b c / 2 → dist e c = dist b c / 2 → 2 * dist d e = dist a c) ∧
      ¬CurvatureLE 0 V := by
  obtain ⟨V, i, j, h1, h2, h3⟩ := exists_midpointInequality_not_curvatureLE
  exact ⟨V, i, j, h1, h2, h3 0⟩

/-! ### Direct products -/

/-- **Example 4.1.13 and Exercise 4.1.14** (p. 107): the direct product of two nonpositively
(nonnegatively) curved spaces is nonpositively (nonnegatively) curved. The product of two length
spaces is a length space (`proposition_3_6_1`). -/
theorem exercise_4_1_14 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (CurvatureLE 0 X → CurvatureLE 0 Y → CurvatureLE 0 (WithLp 2 (X × Y))) ∧
      (CurvatureGE 0 X → CurvatureGE 0 Y → CurvatureGE 0 (WithLp 2 (X × Y))) :=
  ⟨fun _ _ => curvatureLE_prod X Y le_rfl, fun _ _ => curvatureGE_prod X Y le_rfl⟩

end MetricGeometry
