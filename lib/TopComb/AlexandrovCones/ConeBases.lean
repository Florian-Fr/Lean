module

public import TopComb.AlexandrovCones.Cones
import TopComb.ConeCurvature.LengthSpaceBase

/-!
# Bases of cones with curvature bounded below

* `isAlexandrov_or_isAntipodalPair`: let `X` be a metric space with distances at most `π`. **If the
  `κ`-cone over `X` is an Alexandrov space of curvature at least `κ`, then `X` is an Alexandrov
  space of curvature at least `1`, or consists of two points at distance `π`.** (D. Burago, Y.
  Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.2.3, second part.) It is not
  assumed that `X` is a length space, or complete. That triangles in `X` have perimeter at most `2π`
  is a consequence (`perimeter_le_of_kCone`).
* `isAlexandrov_kCone_iff`: with the first part of the theorem this is an equivalence.
* `IsAntipodalPair`: spaces that consist of two points at distance `π`. They are isometric to the
  unit sphere of the real line (`IsAntipodalPair.exists_equiv_angSphere`). Their Euclidean cone is a
  line, their spherical suspension a circle of length `2π`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovSpaces TopComb.ConeCurvature TopComb.Discontinuity

namespace TopComb.AlexandrovCones

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-! ### Two points at distance `π` -/

/-- The space consists of two points at distance `π`, as the unit sphere of the real line with the
angular metric. -/
def IsAntipodalPair (X : Type*) [MetricSpace X] : Prop :=
  ∃ x y : X, dist x y = π ∧ ∀ z, z = x ∨ z = y

namespace IsAntipodalPair

theorem dist_eq_pi (h : IsAntipodalPair X) {x y : X} (hxy : x ≠ y) : dist x y = π := by
  obtain ⟨a, b, hab, h⟩ := h
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · rwa [dist_comm]
  · exact absurd rfl hxy

/-- A pair of points at distance `π` is not an Alexandrov space, because it is not connected. -/
theorem not_isGeodesicSpace (h : IsAntipodalPair X) : ¬ IsGeodesicSpace X := by
  intro hX
  obtain ⟨x, y, hxy, h⟩ := h
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  have h1 := hγ.dist_eq (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h2 := hγ.dist_eq (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [hγ.source] at h1
  rw [hγ.target] at h2
  norm_num at h1 h2
  rcases h (γ (1 / 2)) with h3 | h3
  · rw [h3, dist_self, hxy] at h1
    linarith [pi_pos]
  · rw [h3, dist_self, hxy] at h2
    linarith [pi_pos]

/-- Two spaces that consist of two points at distance `π` are isometric. -/
theorem nonempty_equiv {Y : Type*} [MetricSpace Y] (h : IsAntipodalPair X)
    (hY : IsAntipodalPair Y) : Nonempty (X ≃ᵢ Y) := by
  classical
  have hX := h
  have hY' := hY
  obtain ⟨x, y, hxy, h⟩ := h
  obtain ⟨u, v, huv, hY⟩ := hY
  have hne : x ≠ y := fun h => by rw [h, dist_self] at hxy; exact pi_pos.ne hxy
  have hne' : u ≠ v := fun h => by rw [h, dist_self] at huv; exact pi_pos.ne huv
  have hf : Isometry fun z : X => if z = x then u else v := by
    refine Isometry.of_dist_eq fun a b => ?_
    rcases eq_or_ne a b with rfl | hab
    · rw [dist_self, dist_self]
    rw [hX.dist_eq_pi hab]
    refine hY'.dist_eq_pi ?_
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · exact absurd rfl hab
    · rwa [ite_eq_left rfl, ite_eq_right hab.symm]
    · rw [ite_eq_right hab, ite_eq_left rfl]
      exact hne'.symm
    · exact absurd rfl hab
  refine ⟨.mk' _ (fun w => if w = u then x else y) (fun w => ?_) hf⟩
  rcases hY w with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hne'.symm, ite_eq_right hne.symm]

/-- The unit sphere of the real line, with the angular metric, consists of two points at distance
`π`. -/
theorem angSphere_real : IsAntipodalPair (AngSphere ℝ) := by
  have h1 : (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by simp
  obtain ⟨u, hu⟩ : ∃ u : AngSphere ℝ, (u : ℝ) = 1 := ⟨AngSphere.ofSphere ⟨1, h1⟩, rfl⟩
  refine ⟨u, -u, AngSphere.dist_self_neg u, fun z => ?_⟩
  have hz : |(z : ℝ)| = 1 := z.coe_norm
  rcases (abs_eq zero_le_one).1 hz with h | h
  · exact .inl (AngSphere.ext (h.trans hu.symm))
  · exact .inr (AngSphere.ext (by rw [AngSphere.coe_neg, h, hu]))

theorem of_isometryEquiv {Y : Type*} [MetricSpace Y] (h : IsAntipodalPair X) (e : X ≃ᵢ Y) :
    IsAntipodalPair Y := by
  obtain ⟨x, y, hxy, h⟩ := h
  refine ⟨e x, e y, by rwa [e.dist_eq], fun z => ?_⟩
  exact (h (e.symm z)).imp (fun h => by rw [← h, e.apply_symm_apply])
    fun h => by rw [← h, e.apply_symm_apply]

theorem exists_equiv_angSphere (h : IsAntipodalPair X) : Nonempty (X ≃ᵢ AngSphere ℝ) :=
  h.nonempty_equiv angSphere_real

/-- The `κ`-cone over two points at distance `π` is an Alexandrov space of curvature at least `κ`:
it is a complete line for `κ ≤ 0` and a circle for `κ > 0`. -/
theorem isAlexandrov_kCone (h : IsAntipodalPair X) (κ : ℝ) : IsAlexandrov κ (KCone κ X) := by
  obtain ⟨e⟩ := h.exists_equiv_angSphere
  have : IsGeodesicSpace (KCone κ (AngSphere ℝ)) := by
    refine isGeodesicSpace_of_isStrictlyIntrinsicBelow fun x y hxy => ?_
    have h1 : x = y := by
      by_contra hne
      rw [edist_dist, angSphere_real.dist_eq_pi hne] at hxy
      exact lt_irrefl _ hxy
    subst h1
    exact ⟨fun _ => x, ⟨continuousOn_const, rfl, rfl⟩, by
      rw [edist_self]
      exact eVariationOn.constant_on fun a ha b hb => by
        obtain ⟨_, -, rfl⟩ := ha
        obtain ⟨_, -, rfl⟩ := hb
        rfl⟩
  have : IsAlexandrov κ (KCone κ (AngSphere ℝ)) :=
    { (inferInstance : IsCBBSpace κ (KCone κ (AngSphere ℝ))) with
      completeSpace := inferInstance
      isGeodesicSpace := inferInstance
      sqrt_mul_dist_le := KCone.sqrt_mul_dist_le }
  exact .of_isometryEquiv (KCone.congr κ e.toEquiv e.isometry.angDist_eq).symm

end IsAntipodalPair

/-! ### The base of a cone -/

/-- If the `κ`-cone over a space with distances at most `π` has curvature at least `κ`, then
triangles in the space have perimeter at most `2π`. -/
theorem perimeter_le_of_kCone (κ : ℝ) (hd : ∀ x y : X, dist x y ≤ π) [CurvatureGE κ (KCone κ X)]
    (x y z : X) : dist x y + dist y z + dist z x ≤ 2 * π := by
  simpa only [angDist_eq_dist (hd _ _)] using angDist_add_add_le (κ := κ) x y z

/-- **The base of a cone with curvature bounded below** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Theorem 10.2.3, second part): if distances in `X` are at most `π` and the
`κ`-cone over `X` is an Alexandrov space of curvature at least `κ`, then `X` is an Alexandrov space
of curvature at least `1`, or consists of two points at distance `π`. -/
theorem isAlexandrov_or_isAntipodalPair (κ : ℝ) (hd : ∀ x y : X, dist x y ≤ π)
    [h : IsAlexandrov κ (KCone κ X)] : IsAlexandrov 1 X ∨ IsAntipodalPair X := by
  have hX : IsCBBSpace 1 X := isCBBSpace_angleSpace_iff.1 (isCBBSpace_kCone_iff.1 h.toIsCBBSpace).1
  have hc : CompleteSpace X := KCone.completeSpace_iff.1 h.completeSpace
  exact (isGeodesicSpace_or_pair (perimeter_le_of_kCone κ hd)).imp_left fun h1 =>
    { hX with
      completeSpace := hc
      isGeodesicSpace := h1
      sqrt_mul_dist_le := by simpa using hd }

/-- **Cones with curvature bounded below.** Let `X` be a nonempty metric space with distances at
most `π`. The `κ`-cone over `X` is an Alexandrov space of curvature at least `κ` if and only if `X`
is an Alexandrov space of curvature at least `1` or consists of two points at distance `π`. The
condition on `X` does not depend on `κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.2.3.) -/
theorem isAlexandrov_kCone_iff [Nonempty X] (κ : ℝ) (hd : ∀ x y : X, dist x y ≤ π) :
    IsAlexandrov κ (KCone κ X) ↔ IsAlexandrov 1 X ∨ IsAntipodalPair X :=
  ⟨fun _ => isAlexandrov_or_isAntipodalPair κ hd, fun h =>
    h.elim (fun _ => isAlexandrov_kCone κ) fun h => h.isAlexandrov_kCone κ⟩

end TopComb.AlexandrovCones
