module

public import TopComb.AlmostSphericalSections.Basic

/-!
# Chapter 14: Almost spherical bodies

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4, pp. 341–342 and 347.

The predicates `TopComb.IsAlmostSpherical t K` and `TopComb.IsAlmostEllipsoidal t K` are defined in
the library. The norm of a symmetric convex body `K` is `gauge K`, and the dual set `K*` is
`InnerProductSpace.oneSidedPolar K`.
-/

public section

open Metric Module Set TopComb

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ}

/-- **Almost spherical bodies** (p. 341). A set `K` is `t`-almost spherical if there are a point `c`
and a number `r > 0` such that `K` contains the ball of radius `r` around `c` and is contained in
the ball of radius `t r` around `c`. If `K` is convex, compact and symmetric about the origin, then
the point `c` can be taken to be the origin. -/
theorem page_341_almost_spherical :
    (IsAlmostSpherical t K ↔ ∃ c r, 0 < r ∧ closedBall c r ⊆ K ∧ K ⊆ closedBall c (t * r)) ∧
      (Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) → (interior K).Nonempty →
        (IsAlmostSpherical t K ↔ ∃ r, 0 < r ∧ closedBall 0 r ⊆ K ∧ K ⊆ closedBall 0 (t * r))) :=
  ⟨Iff.rfl, fun h1 h2 h3 h4 ↦ (IsSymmetricBody.mk h1 h2 h3 h4).isAlmostSpherical_iff_center⟩

/-- **Almost ellipsoidal bodies** (pp. 341–342). A set `K` is `t`-almost ellipsoidal if there is an
ellipsoid `E = {c + T x | ‖x‖ ≤ 1}` in `K` whose image under the homothety with the centre `c` and
the ratio `t` contains `K`. For `t > 0` this means that a linear isomorphism takes `K` to a
`t`-almost spherical set. -/
theorem page_341_almost_ellipsoidal (ht : 0 < t) :
    (IsAlmostEllipsoidal t K ↔
      ∃ (c : EuclideanSpace ℝ (Fin n))
        (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
        (fun x ↦ c + T x) '' closedBall 0 1 ⊆ K ∧
          K ⊆ AffineMap.homothety c t '' ((fun x ↦ c + T x) '' closedBall 0 1)) ∧
      (IsAlmostEllipsoidal t K ↔
        ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          IsAlmostSpherical t (A '' K)) :=
  ⟨Iff.rfl, isAlmostEllipsoidal_iff_exists_image ht⟩

/-- **Almost spherical bodies and norms** (p. 344). Let `K` be a convex compact set that is
symmetric about the origin and has interior points. For `t > 0` it is `t`-almost spherical if and
only if there is `a > 0` with `a ≤ ‖x‖_K ≤ t a` for all unit vectors `x`. -/
theorem page_344_almost_spherical (hK : Convex ℝ K) (hKc : IsCompact K)
    (hsymm : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty) (ht : 0 < t) :
    IsAlmostSpherical t K ↔ ∃ a, 0 < a ∧ ∀ x, ‖x‖ = 1 → a ≤ gauge K x ∧ gauge K x ≤ t * a := by
  have h := IsSymmetricBody.mk hK hKc hsymm hi
  rw [h.isAlmostSpherical_iff ht]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun h1 x hx ↦ ?_, fun h1 x ↦ ?_⟩
  · simpa [hx] using h1 x
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨h2, h3⟩ := h1 _ (norm_smul_inv_norm (𝕜 := ℝ) hx)
    rw [gauge_smul_of_nonneg (by simp), smul_eq_mul] at h2 h3
    change a ≤ ‖x‖⁻¹ * _ at h2
    change ‖x‖⁻¹ * _ ≤ _ at h3
    rw [← div_eq_inv_mul] at h2 h3
    exact ⟨(le_div_iff₀ hx0).1 h2, (div_le_iff₀ hx0).1 h3⟩

/-- **Exercise 14.4.1** (p. 347). A set `K` is contained in the unit ball `Bⁿ` if and only if its
dual set `K*` contains `Bⁿ`. If `Bⁿ ⊆ K ⊆ t Bⁿ` with `t > 0`, then `t⁻¹ Bⁿ ⊆ K* ⊆ Bⁿ`. -/
theorem exercise_14_4_1 :
    (K ⊆ closedBall 0 1 ↔ closedBall 0 1 ⊆ InnerProductSpace.oneSidedPolar K) ∧
      (0 < t → closedBall 0 1 ⊆ K → K ⊆ closedBall 0 t →
        closedBall 0 t⁻¹ ⊆ InnerProductSpace.oneSidedPolar K ∧
          InnerProductSpace.oneSidedPolar K ⊆ closedBall 0 1) := by
  have h1 := InnerProductSpace.oneSidedPolar_closedBall (E := EuclideanSpace ℝ (Fin n)) one_pos
  rw [inv_one] at h1
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ht h2 h3 ↦ ⟨?_, ?_⟩⟩
  · rw [← h1]
    exact InnerProductSpace.oneSidedPolar_antitone h
  · refine Subset.trans (fun x hx ↦ ?_) (InnerProductSpace.oneSidedPolar_antitone h |>.trans h1.le)
    rw [InnerProductSpace.mem_oneSidedPolar]
    intro y hy
    rw [real_inner_comm]
    exact InnerProductSpace.mem_oneSidedPolar.1 hy x hx
  · rw [← InnerProductSpace.oneSidedPolar_closedBall ht]
    exact InnerProductSpace.oneSidedPolar_antitone h3
  · rw [← h1]
    exact InnerProductSpace.oneSidedPolar_antitone h2

end LecturesOnDiscreteGeometry
