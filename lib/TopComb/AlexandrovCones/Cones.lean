module

public import TopComb.AlexandrovCones.FourPoints
public import TopComb.MetricCones.Topology
import TopComb.AlexandrovSpaces.Spheres

/-!
# Cones over spaces of curvature at least one

* `isAlexandrov_kCone`: **the `κ`-cone over an Alexandrov space of curvature at least `1` is an
  Alexandrov space of curvature at least `κ`**, for all real `κ`. For `κ = 0` these are Euclidean
  cones, for `κ = 1` spherical suspensions. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
  Geometry*, 2001, Theorem 10.2.3, first part.)
* `kCone_quadruple`: the statement on four points, for spaces without shortest paths.

For the triangle comparison without completeness, and for its local form, see
`TopComb.ConeCurvature`.

The proof uses four points in place of triangles. For four points of the base there is a
configuration in the unit sphere with the same distances from the first point and with other
distances at least as large (`exists_comparison_configuration`). The four points of the cone then
have the same property with respect to the cone over the sphere, which has constant curvature `κ`.
There is no case distinction for triangles that contain an origin, and none for large triangles.
-/

public section

open Real Set Module TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovSpaces TopComb.Discontinuity

namespace TopComb.AlexandrovCones

/-- The cone over the unit sphere of a space of dimension at least two is an Alexandrov space of
curvature at least `κ`. It is the space of constant curvature `κ`. -/
theorem isAlexandrov_kCone_angSphere (κ : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace (AngSphere E)] (hE : 1 < Module.rank ℝ E) :
    IsAlexandrov κ (KCone κ (AngSphere E)) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have := isGeodesicSpace_angSphere hE
  exact { (inferInstance : IsCBBSpace κ (KCone κ (AngSphere E))) with
    completeSpace := inferInstance
    isGeodesicSpace := inferInstance
    sqrt_mul_dist_le := KCone.sqrt_mul_dist_le }

/-- The cone over the unit sphere of dimension two, where the sphere is given as the spherical
suspension of the circle. -/
private theorem isAlexandrov_kCone_kCone (κ : ℝ) :
    IsAlexandrov κ (KCone κ (KCone 1 (AngSphere ℂ))) := by
  have hE : 1 < Module.rank ℝ (WithLp 2 (ℝ × ℂ)) := by
    rw [← finrank_eq_rank, ← Nat.cast_one, Nat.cast_lt,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, finrank_prod, finrank_self,
      Complex.finrank_real_complex]
    norm_num
  have := isAlexandrov_kCone_angSphere κ (WithLp 2 (ℝ × ℂ)) hE
  exact .of_isometryEquiv (KCone.congr κ (sphereEquiv ℂ).toEquiv
    (sphereEquiv ℂ).isometry.angDist_eq).symm

variable {X : Type*} [MetricSpace X]

/-- The distance of two points of the base is at most `π` if the perimeters are at most `2π`. -/
theorem dist_le_pi_of_perimeter_le (hp : ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π)
    (x y : X) : dist x y ≤ π := by
  have := hp x y y
  rw [dist_self, dist_comm y x] at this
  linarith

/-- **The quadruple condition for cones.** Let `X` be a metric space in which all perimeters of
triangles are at most `2π` and the three comparison angles for the unit sphere at a point have sum
at most `2π`. Then the `κ`-cone over `X` has the corresponding property for `κ`. The space `X` need
not be connected or complete. -/
theorem kCone_quadruple [Nonempty X] (κ : ℝ)
    (hp : ∀ x y z : X, dist x y + dist y z + dist z x ≤ 2 * π)
    (h : ∀ p a b c : X, compAngle 1 (dist p a) (dist p b) (dist a b) +
      compAngle 1 (dist p b) (dist p c) (dist b c) + compAngle 1 (dist p c) (dist p a) (dist c a) ≤
        2 * π) (P A B C : KCone κ X) :
    compAngle κ (dist P A) (dist P B) (dist A B) + compAngle κ (dist P B) (dist P C) (dist B C) +
      compAngle κ (dist P C) (dist P A) (dist C A) ≤ 2 * π := by
  obtain ⟨p, hP⟩ := exists_eq_mk P
  obtain ⟨a, hA⟩ := exists_eq_mk A
  obtain ⟨b, hB⟩ := exists_eq_mk B
  obtain ⟨c, hC⟩ := exists_eq_mk C
  have hd := dist_le_pi_of_perimeter_le hp
  have hp' (x y : X) : √1 * (dist p x + dist p y + dist x y) ≤ 2 * π := by
    rw [sqrt_one, one_mul, dist_comm p y]
    linarith [hp p x y]
  obtain ⟨p', a', b', c', ha, hb, hc, hab, hbc, hca⟩ := exists_comparison_configuration
    (κ := 1) (by simpa using hd) (hp' a b) (hp' b c) (hp' c a) (h p a b c)
  have hd' (x y : KCone 1 (AngSphere ℂ)) : dist x y ≤ π := by
    simpa using KCone.sqrt_mul_dist_le x y
  -- distances in the two cones
  have heq {S : KCone κ X} {s : X} {s' : KCone 1 (AngSphere ℂ)} (hS : S = mk κ (radius S) s)
      (hs : dist p' s' = dist p s) :
      dist (mk κ (radius P) p') (mk κ (radius S) s') = dist P S := by
    conv_rhs => rw [hP, hS]
    rw [dist_mk_mk (radius_nonneg _) (sqrt_mul_radius_le _) (radius_nonneg _)
      (sqrt_mul_radius_le _), dist_mk_mk (radius_nonneg _) (sqrt_mul_radius_le _) (radius_nonneg _)
      (sqrt_mul_radius_le _), angDist_eq_dist (hd' _ _), angDist_eq_dist (hd _ _), hs]
  have hle {S T : KCone κ X} {s t : X} {s' t' : KCone 1 (AngSphere ℂ)}
      (hS : S = mk κ (radius S) s) (hT : T = mk κ (radius T) t) (hst : dist s t ≤ dist s' t') :
      dist S T ≤ dist (mk κ (radius S) s') (mk κ (radius T) t') := by
    conv_lhs => rw [hS, hT]
    rw [dist_mk_mk (radius_nonneg _) (sqrt_mul_radius_le _) (radius_nonneg _)
      (sqrt_mul_radius_le _), dist_mk_mk (radius_nonneg _) (sqrt_mul_radius_le _) (radius_nonneg _)
      (sqrt_mul_radius_le _), angDist_eq_dist (hd' _ _), angDist_eq_dist (hd _ _)]
    exact sideDist_le_sideDist (radius_nonneg _) (sqrt_mul_radius_le _) (radius_nonneg _)
      (sqrt_mul_radius_le _) dist_nonneg hst (hd' _ _)
  have := isAlexandrov_kCone_kCone κ
  exact quadruple_of_configuration KCone.sqrt_mul_dist_le (heq hA ha) (heq hB hb) (heq hC hc)
    (hle hA hB hab) (hle hB hC hbc) (hle hC hA hca) (IsAlexandrov.quadruple κ _ _ _ _)

/-- **Cones over Alexandrov spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.2.3, first part): if `X` is a nonempty Alexandrov space of curvature at
least `1`, then the `κ`-cone over `X` is an Alexandrov space of curvature at least `κ`, for every
real number `κ`. -/
theorem isAlexandrov_kCone [Nonempty X] [h : IsAlexandrov 1 X] (κ : ℝ) :
    IsAlexandrov κ (KCone κ X) := by
  have := h.completeSpace
  have := h.isGeodesicSpace
  have hp (x y z : X) : dist x y + dist y z + dist z x ≤ 2 * π := by
    simpa using h.perimeter_le 1 x y z
  exact { isCBBSpace_iff_quadruple.2 fun P A B C _ _ _ _ _ _ => kCone_quadruple κ hp
      (IsAlexandrov.quadruple 1) P A B C with
    completeSpace := inferInstance
    isGeodesicSpace := inferInstance
    sqrt_mul_dist_le := KCone.sqrt_mul_dist_le }

end TopComb.AlexandrovCones
