module

public import TopComb.ConvexVolume.VolumeQueries
public import PaperLib.Geometry.Convex.Zonotope
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.MeasureTheory.Measure.Real

/-!
# Chapter 13: Polytopes with few vertices in a ball

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, pp. 315–317.

`Convex.IsPolytope P` says that `P` is the convex hull of a finite set; the vertices of `P` are its
extreme points.
-/

public section

open MeasureTheory Metric Set Real Convex TopComb

namespace LecturesOnDiscreteGeometry

variable {n N : ℕ}

/-- **Theorem 13.2.1** (p. 315). Let `P` be a convex polytope contained in the unit ball `B` of
`ℝ^n` and having at most `N` vertices. Then `vol(P) / vol(B) ≤ (C ln(N/n + 1) / n)^(n/2)`, where
`C = 50`. -/
theorem theorem_13_2_1 {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P)
    (hPB : P ⊆ closedBall 0 1) (hN : (P.extremePoints ℝ).ncard ≤ N) :
    volume.real P / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (50 * log (N / n + 1) / n) ^ ((n : ℝ) / 2) := by
  have h := volume_convexHull_le_rpow_log_div hP.extremePoints_finite
    (extremePoints_subset.trans hPB) hN
  rw [← hP.convexHull_extremePoints, finrank_euclideanSpace_fin] at h
  have hL : 0 ≤ log ((N : ℝ) / n + 1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  exact div_le_of_le_mul₀ measureReal_nonneg (by positivity) h

/-- **Formula (13.1)** (p. 315). In the situation of Theorem 13.2.1 one has
`vol(P) / vol(B) ≤ (C ln N / n)^(n/2)`, where `C = 10`. -/
theorem formula_13_1 {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P)
    (hPB : P ⊆ closedBall 0 1) (hN : (P.extremePoints ℝ).ncard ≤ N) :
    volume.real P / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (10 * log N / n) ^ ((n : ℝ) / 2) := by
  have h := volume_convexHull_le_rpow_log hP.extremePoints_finite
    (extremePoints_subset.trans hPB) hN
  rw [← hP.convexHull_extremePoints, finrank_euclideanSpace_fin] at h
  exact div_le_of_le_mul₀ measureReal_nonneg (by positivity) h

/-- **The volume is not determined by the answers of a membership oracle** (pp. 316–317). Let
`x_1, …, x_N` be the points of `ℝ^n` that a deterministic algorithm asks for when the body is the
unit ball `B`, and let `K` be the convex hull of the points `x_i` in `B`. Then `K ⊆ B`, for each of
the points the answers for `K` and for `B` are the same, and
`vol(B) ≥ (c n / ln(N/n + 1))^(n/2) vol(K)`, where `c = 1/50`. -/
theorem page_317_oracle (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    convexHull ℝ (range x ∩ closedBall 0 1) ⊆ closedBall 0 1 ∧
      (∀ i, x i ∈ convexHull ℝ (range x ∩ closedBall 0 1) ↔ x i ∈ closedBall 0 1) ∧
      (n / (50 * log (N / n + 1))) ^ ((n : ℝ) / 2) *
          volume.real (convexHull ℝ (range x ∩ closedBall 0 1)) ≤
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hN : (range x).ncard ≤ N := by
    have h := Finite.card_range_le x
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  refine ⟨convexHull_min inter_subset_right (convex_closedBall 0 1), fun i ↦ ?_, ?_⟩
  · simpa using mem_convexHull_inter_union_iff (X := range x) (convex_closedBall 0 1)
      (empty_subset _) (mem_range_self i)
  · simpa using rpow_mul_volume_convexHull_inter_ball_le (finite_range x) hN

/-- **Membership oracles for bodies that contain a ball** (pp. 316–317). For `1 ≤ n ≤ N` the body
`K` in the statement before can be chosen between the balls of radius `1 / √n` and `1` around the
origin, with `c = 1/100`. If moreover `n ≥ 2` and `N ≤ n^a`, then `vol(B) ≥ (c' n / ln n)^(n/2)
vol(K)`, where `c' = 1 / (100 a)`. -/
theorem page_317_oracle_bodies (hn : 1 ≤ n) (hnN : n ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K ∧ IsCompact K ∧ closedBall 0 (1 / √n) ⊆ K ∧
      K ⊆ closedBall 0 1 ∧ (∀ i, x i ∈ K ↔ x i ∈ closedBall 0 1) ∧
      (n / (100 * log (N / n + 1))) ^ ((n : ℝ) / 2) * volume.real K ≤
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      ∀ a : ℕ, 2 ≤ n → N ≤ n ^ a → (n / (100 * a * log n)) ^ ((n : ℝ) / 2) * volume.real K ≤
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hN : (range x).ncard ≤ N := by
    have h := Finite.card_range_le x
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  obtain ⟨K, h1, h2, h3, h4, h5, h6⟩ := exists_convex_body_same_answers (finite_range x) hN
    (by simpa using hn) (by simpa using hnN)
  rw [finrank_euclideanSpace_fin] at h3 h6
  refine ⟨K, h1, h2, h3, h4, fun i ↦ h5 _ (mem_range_self i), h6, fun a hn2 ha ↦ le_trans ?_ h6⟩
  have ha1 : 1 ≤ a := by
    by_contra! h
    rw [Nat.lt_one_iff.1 h, pow_zero] at ha
    omega
  have h7 := log_div_add_one_le_mul_log hn2 ha1 ha
  have h8 : 0 < log ((N : ℝ) / n + 1) :=
    log_pos (lt_add_of_pos_left _ (div_pos (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast hn)))
  rw [mul_assoc]
  gcongr

end LecturesOnDiscreteGeometry
