module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Zonotope
import PaperLib.Analysis.PolyhedralBanach.Polytope
import TopComb.ConvexVolume.BlaschkeSantalo
import TopComb.ConvexVolume.SlabPolars
import TopComb.ConvexVolume.SlabVolumes

/-!
# Chapter 13: Intersections of slabs and polar bodies

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, p. 320.

Vectors `u_1, …, u_N` of `ℝ^n` define the slabs `{x | |⟨u_i, x⟩| ≤ 1}`. The polar body
`K* = {y | ⟨x, y⟩ ≤ 1 for all x ∈ K}` is `InnerProductSpace.oneSidedPolar K`. The volumes are
elements of `[0, ∞]`, since an intersection of slabs and a polar body may have infinite volume.
-/

public section

open MeasureTheory Metric Set Real Convex TopComb
open scoped ENNReal RealInnerProductSpace Nat

namespace LecturesOnDiscreteGeometry

variable {n N : ℕ}

/-- **The intersection of slabs, normals of length at most 1** (p. 320). Let `u_1, …, u_N` be
vectors of `ℝ^n` of length at most `1`, and let `K` be the intersection of the slabs
`|⟨u_i, x⟩| ≤ 1`. Then `vol(B) / vol(K) ≤ ((C / n) ln(N/n + 1))^(n/2)`, where `B` is the unit ball
and `C = 12`. The quotient is `0` if `vol(K) = ∞`. -/
theorem page_320_slabs (u : Fin N → EuclideanSpace ℝ (Fin n)) (hu : ∀ i, ‖u i‖ ≤ 1) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
        volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |⟪u i, x⟫| ≤ 1} ≤
      ENNReal.ofReal ((12 / n * log (N / n + 1)) ^ ((n : ℝ) / 2)) := by
  have h := volume_closedBall_div_volume_slabs_le u hu
  rwa [finrank_euclideanSpace_fin, Fintype.card_fin, mul_div_right_comm] at h

private theorem root_le {S : ℝ≥0∞} (hn : n ≠ 0) {a : ℝ} (h : ENNReal.ofReal (a ^ n) ≤ S)
    (ha : 0 ≤ a) : ENNReal.ofReal a ≤ S ^ (1 / n : ℝ) := by
  rw [one_div, ENNReal.le_rpow_inv_iff (by positivity), ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow ha]
  exact h

private theorem sum_eq (hn : n ≠ 0) {p : ℝ} (hp : 0 < p) (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    ∑ i, ‖u i‖ ^ p = n * (((∑ i, ‖u i‖ ^ p) / n) ^ (1 / p)) ^ p := by
  have h : 0 ≤ ∑ i, ‖u i‖ ^ p := Finset.sum_nonneg fun i _ ↦ rpow_nonneg (norm_nonneg _) _
  rw [← rpow_mul (by positivity), one_div_mul_cancel hp.ne', rpow_one]
  field_simp

private theorem mean_nonneg {p : ℝ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ ((∑ i, ‖u i‖ ^ p) / n) ^ (1 / p) :=
  rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _)
    n.cast_nonneg) _

/-- **The bound of Ball and Pajor for `p ≥ 2`** (p. 320). Let `u_1, …, u_N` be vectors of `ℝ^n`,
`n ≥ 1`, let `K` be the intersection of the slabs `|⟨u_i, x⟩| ≤ 1`, and let
`R = ((1/n) ∑ ‖u_i‖^p)^(1/p)`. If `p ≥ 2`, then `vol(K)^(1/n) ≥ 2 / (√(p/2) R)`. If
`R = 0`, then `K = ℝ^n`, and the right side is read as `0`. -/
theorem page_320_ball_pajor (hn : n ≠ 0) {p : ℝ} (hp : 2 ≤ p)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (2 / (√(p / 2) * ((∑ i, ‖u i‖ ^ p) / n) ^ (1 / p))) ≤
      volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |⟪u i, x⟫| ≤ 1} ^ (1 / n : ℝ) := by
  rcases (mean_nonneg (p := p) u).eq_or_lt with hR | hR
  · rw [← hR]
    simp
  refine root_le hn ?_ (by positivity)
  have h := le_volume_slabs_of_two_le hp u hR
    (by rw [finrank_euclideanSpace_fin]; exact (sum_eq hn (two_pos.trans_le hp) u).le)
  rwa [finrank_euclideanSpace_fin] at h

/-- **The bound of Ball and Pajor for `1 ≤ p ≤ 2`** (p. 320). In the situation of the statement for
`p ≥ 2`, but with `1 ≤ p ≤ 2`, one has `vol(K)^(1/n) ≥ 2 / R`. -/
theorem page_320_ball_pajor_le_two (hn : n ≠ 0) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (2 / ((∑ i, ‖u i‖ ^ p) / n) ^ (1 / p)) ≤
      volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |⟪u i, x⟫| ≤ 1} ^ (1 / n : ℝ) := by
  rcases (mean_nonneg (p := p) u).eq_or_lt with hR | hR
  · rw [← hR]
    simp
  refine root_le hn ?_ (by positivity)
  have h := le_volume_slabs_of_le_two (one_pos.trans_le hp) hp2 u hR
    (by rw [finrank_euclideanSpace_fin]; exact (sum_eq hn (one_pos.trans_le hp) u).le)
  rwa [finrank_euclideanSpace_fin] at h

/-- **The constant for `p < 2`** (p. 320). For the vectors `u_1, …, u_n` of the standard basis the
intersection `K` of the slabs is the cube `[-1, 1]^n`. Here `R = 1` and `vol(K)^(1/n) = 2`. So the
bound `2 / R` for `p ≤ 2` is best possible, and for `p < 2` the volume is smaller than
`2 / (√(p/2) R) = 2 / √(p/2)`. -/
theorem page_320_ball_pajor_cube (hn : n ≠ 0) {p : ℝ} (hp : 1 ≤ p) :
    ((∑ i : Fin n, ‖EuclideanSpace.single i (1 : ℝ)‖ ^ p) / n) ^ (1 / p) = 1 ∧
      volume {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, |⟪EuclideanSpace.single i (1 : ℝ), x⟫| ≤ 1} ^ (1 / n : ℝ) = 2 ∧
      (p < 2 → 2 < ENNReal.ofReal (2 / √(p / 2))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨by simp [hn0], ?_, fun hp2 ↦ ?_⟩
  · have h1 : {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, |⟪EuclideanSpace.single i (1 : ℝ), x⟫| ≤ 1} =
          WithLp.ofLp ⁻¹' Icc (fun _ ↦ -1) (fun _ ↦ 1) := by
      ext x
      simp [EuclideanSpace.inner_single_left, abs_le, Pi.le_def, forall_and]
    rw [h1, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    norm_num
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn0, ENNReal.rpow_one]
  · rw [← ENNReal.ofReal_ofNat]
    have h1 : √(p / 2) < 1 := by
      rw [sqrt_lt' one_pos]
      linarith
    have h2 : 0 < √(p / 2) := sqrt_pos.2 (by linarith)
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [lt_div_iff₀ h2]
    linarith

/-- **The Blaschke–Santaló inequality** (p. 320). If `K` is a centrally symmetric convex body in
`ℝ^n`, then `vol(K) vol(K*) ≤ vol(B)²`, where `B` is the unit ball. -/
theorem page_320_blaschke_santalo {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hc : IsCompact K) (hs : ∀ x ∈ K, -x ∈ K) :
    volume K * volume (InnerProductSpace.oneSidedPolar K) ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 :=
  volume_mul_volume_oneSidedPolar_le_of_neg_mem hc hK hs

/-- **The Blaschke–Santaló inequality for bodies with centre of gravity `0`** (p. 320). If `K` is a
convex body in `ℝ^n` with centre of gravity `0`, then `vol(K) vol(K*) ≤ vol(B)²`. -/
theorem page_320_blaschke_santalo_centroid {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hc : IsCompact K) (h0 : ∫ x in K, x = 0) :
    volume K * volume (InnerProductSpace.oneSidedPolar K) ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 :=
  volume_mul_volume_oneSidedPolar_le hc hK h0

/-- **The volume of the ball in the Blaschke–Santaló inequality** (p. 320). The square of the
volume of the unit ball in `ℝ^n` is at most `c₁^n / n!`, where `c₁ = 2π`. -/
theorem page_320_ball_volume (n : ℕ) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ n / n !) := by
  have h := volume_closedBall_sq_le (EuclideanSpace ℝ (Fin n))
  rwa [finrank_euclideanSpace_fin] at h

/-- **From slabs to polytopes** (p. 320). Let `K` be the intersection of the slabs
`|⟨u_i, x⟩| ≤ 1`, and let `P` be the convex hull of the points `u_i`. Then
`vol(P) vol(K) ≤ vol(B)²`. -/
theorem page_320_slabs_and_polytopes (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    volume (convexHull ℝ (range u)) *
        volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |⟪u i, x⟫| ≤ 1} ≤
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 :=
  volume_convexHull_mul_volume_slabs_le u

/-- **Theorem 13.2.1 from the volume of slabs** (p. 320). Let `P` be a convex polytope contained in
the unit ball `B` of `ℝ^n` and having at most `N` vertices. The statements on slabs and on polar
bodies give `vol(P) / vol(B) ≤ ((C / n) ln(N/n + 1))^(n/2)` with `C = 12`. -/
theorem page_320_polytopes_in_balls {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P)
    (hPB : P ⊆ closedBall 0 1) (hN : (P.extremePoints ℝ).ncard ≤ N) :
    volume.real P / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (12 / n * log (N / n + 1)) ^ ((n : ℝ) / 2) := by
  have h := volume_convexHull_le_rpow_twelve_mul_log_div hP.extremePoints_finite
    (extremePoints_subset.trans hPB) hN
  rw [← hP.convexHull_extremePoints, finrank_euclideanSpace_fin, mul_div_right_comm] at h
  have hL : 0 ≤ log ((N : ℝ) / n + 1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  exact div_le_of_le_mul₀ measureReal_nonneg (by positivity) h

end LecturesOnDiscreteGeometry
