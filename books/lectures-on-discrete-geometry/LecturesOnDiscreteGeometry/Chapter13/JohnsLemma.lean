module

public import TopComb.Convex.InscribedEllipsoids
public import TopComb.Convex.EnclosingEllipsoids
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TopComb.Convex.EllipsoidRatios

/-!
# Chapter 13: John's lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.4, pp. 325–328.
-/

public section

open Metric Module MeasureTheory TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem finrank_n : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp

/-- **Theorem 13.4.1, John's lemma** (p. 325). For every compact convex set `K` in `ℝ^n` with
interior points there is an ellipsoid `E = {c + T x | ‖x‖ ≤ 1}` in `K` such that `K` lies in the
image of `E` under the homothety with the centre `c` and the ratio `n`. If `K` is symmetric about
the origin, then there is such an ellipsoid with `c = 0` for the ratio `√n`. -/
theorem theorem_13_4_1 (hK : Convex ℝ K) (hKc : IsCompact K) (hi : (interior K).Nonempty) :
    (∃ (c : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (fun x ↦ c + T x) '' closedBall 0 1 ⊆ K ∧
        K ⊆ AffineMap.homothety c (n : ℝ) '' ((fun x ↦ c + T x) '' closedBall 0 1)) ∧
    ((∀ x ∈ K, -x ∈ K) → ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      T '' closedBall 0 1 ⊆ K ∧
        K ⊆ AffineMap.homothety (0 : EuclideanSpace ℝ (Fin n)) √n '' (T '' closedBall 0 1)) := by
  constructor
  · obtain ⟨c, T, h1, h2⟩ := exists_affineEllipsoid_subset_subset hK hKc hi
    rw [finrank_n, ← image_homothety_affineEllipsoid] at h2
    exact ⟨c, T, h1, h2⟩
  · intro hs
    obtain ⟨T, h1, h2⟩ := exists_affineEllipsoid_subset_subset_sqrt hK hKc hs hi
    have hT : affineEllipsoid 0 (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        T '' closedBall 0 1 := by simp [affineEllipsoid]
    rw [finrank_n, ← image_homothety_affineEllipsoid, hT] at h2
    exact ⟨T, hT ▸ h1, h2⟩

/-- **The ratio `n` is the best possible** (p. 325). If an `n`-dimensional simplex, for example a
regular one, contains an ellipsoid `E` with the centre `c` and lies in the image of `E` under the
homothety with the centre `c` and the ratio `t ≥ 0`, then `t ≥ n`. -/
theorem page_325_simplex {v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hv : AffineIndependent ℝ v)
    (c : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) (h1 : (fun x ↦ c + T x) '' closedBall 0 1 ⊆ convexHull ℝ (Set.range v))
    (h2 : convexHull ℝ (Set.range v) ⊆
      AffineMap.homothety c t '' ((fun x ↦ c + T x) '' closedBall 0 1)) : (n : ℝ) ≤ t := by
  let b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  refine le_of_affineEllipsoid_subset_simplex_subset b (c := c)
    (T := (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ht h1 ?_
  rw [← image_homothety_affineEllipsoid]
  exact h2

/-- **The ratio `√n` is the best possible for symmetric bodies** (p. 325). If the cube `[-1, 1]^n`
contains an ellipsoid `E` with the centre `c` and lies in the image of `E` under the homothety with
the centre `c` and the ratio `t ≥ 0`, then `t ≥ √n`. -/
theorem page_325_cube (c : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (h1 : (fun x ↦ c + T x) '' closedBall 0 1 ⊆ {x | ∀ i, |x i| ≤ 1})
    (h2 : {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} ⊆
      AffineMap.homothety c t '' ((fun x ↦ c + T x) '' closedBall 0 1)) : √n ≤ t := by
  have h3 := sqrt_le_of_affineEllipsoid_subset_cube_subset (T := T) (c := c) ht h1 (by
    rw [← image_homothety_affineEllipsoid]
    exact h2)
  rwa [Fintype.card_fin] at h3

/-- **The ellipsoid of largest volume** (p. 325). A compact convex set `K` in `ℝ^n` with interior
points contains exactly one ellipsoid of largest volume. This ellipsoid has the properties in
Theorem 13.4.1: its image under the homothety with the ratio `n` from its centre contains `K`, and
if `K` is symmetric about the origin, then the centre is the origin and the ratio `√n` is
sufficient. -/
theorem page_325_maximal_ellipsoid (hK : Convex ℝ K) (hKc : IsCompact K)
    (hi : (interior K).Nonempty) :
    (∃! E, IsEllipsoid E ∧ E ⊆ K ∧ ∀ E', IsEllipsoid E' → E' ⊆ K → volume E' ≤ volume E) ∧
    ∀ (c : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (fun x ↦ c + T x) '' closedBall 0 1 ⊆ K →
      (∀ E', IsEllipsoid E' → E' ⊆ K → volume E' ≤ volume ((fun x ↦ c + T x) '' closedBall 0 1)) →
        K ⊆ AffineMap.homothety c (n : ℝ) '' ((fun x ↦ c + T x) '' closedBall 0 1) ∧
        ((∀ x ∈ K, -x ∈ K) → c = 0 ∧
          K ⊆ AffineMap.homothety c √n '' ((fun x ↦ c + T x) '' closedBall 0 1)) := by
  constructor
  · obtain ⟨E, hE, hu⟩ := existsUnique_isMaxInscribedEllipsoid hK hKc hi
    exact ⟨E, ⟨hE.isEllipsoid, hE.subset, hE.volume_le⟩, fun E' h ↦ hu E' ⟨h.1, h.2.1, h.2.2⟩⟩
  · intro c T h1 h2
    have h : IsMaxInscribedEllipsoid K
        (affineEllipsoid c (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
      ⟨⟨c, T, rfl⟩, h1, h2⟩
    have h3 := h.subset_smul hK hKc
    rw [finrank_n, ← image_homothety_affineEllipsoid] at h3
    refine ⟨h3, fun hs ↦ ⟨h.center_eq_zero hK hKc hs, ?_⟩⟩
    have h4 := h.subset_sqrt_smul hK hKc hs
    rwa [finrank_n, ← image_homothety_affineEllipsoid] at h4

/-- **John's theorem on the contact points** (p. 327). Let `K` be a compact convex set in `ℝ^n`. The
unit ball is the ellipsoid of largest volume in `K` if and only if it is contained in `K` and there
are unit vectors `u_1, …, u_m` on the boundary of `K` and numbers `w_1, …, w_m > 0` such that
`∑ w_i u_i = 0` and `∑ w_i ⟨u_i, x⟩ u_i = x` for all `x`. -/
theorem page_327_contact_points (hK : Convex ℝ K) (hKc : IsCompact K) :
    (closedBall 0 1 ⊆ K ∧ ∀ E, IsEllipsoid E → E ⊆ K →
      volume E ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↔
    closedBall 0 1 ⊆ K ∧ ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ),
      (∀ i, ‖u i‖ = 1 ∧ u i ∈ frontier K ∧ 0 < w i) ∧ ∑ i, w i • u i = 0 ∧
        ∀ x, ∑ i, (w i * ⟪u i, x⟫) • u i = x := by
  have h := isMaxInscribedEllipsoid_closedBall_iff hK hKc
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨-, m, u, w, hu⟩ := h.1 ⟨isEllipsoid_closedBall 0 one_pos, h1, h2⟩
    exact ⟨h1, m, u, w, fun i ↦ ⟨hu.norm_eq_one i, hu.mem_frontier i, hu.pos i⟩,
      hu.sum_smul_eq_zero, hu.sum_inner_smul⟩
  · rintro ⟨h1, m, u, w, hu, h2, h3⟩
    have h4 := h.2 ⟨h1, m, u, w, fun i ↦ (hu i).1, fun i ↦ (hu i).2.1, fun i ↦ (hu i).2.2, h2, h3⟩
    exact ⟨h1, h4.volume_le⟩

/-- **The enclosing ellipsoid of smallest volume** (p. 327 and Exercise 13.4.3). For every bounded
set `X` in `ℝ^n` that is not contained in a hyperplane there is exactly one ellipsoid of smallest
volume that contains `X`. -/
theorem page_327_minimal_ellipsoid {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : Bornology.IsBounded X) (hspan : affineSpan ℝ X = ⊤) :
    ∃! E, IsEllipsoid E ∧ X ⊆ E ∧ ∀ E', IsEllipsoid E' → X ⊆ E' → volume E ≤ volume E' := by
  obtain ⟨E, hE, hu⟩ := existsUnique_isMinEnclosingEllipsoid hX hspan
  exact ⟨E, ⟨hE.isEllipsoid, hE.subset, hE.le_volume⟩, fun E' h ↦ hu E' ⟨h.1, h.2.1, h.2.2⟩⟩

end LecturesOnDiscreteGeometry
