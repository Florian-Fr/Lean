module

public import TopComb.ConvexVolume.HullVolumes
public import TopComb.ConvexVolume.LargeInradius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Membership queries do not determine the volume

A convex body in an `n`-dimensional space is examined by asking for finitely many points whether
they belong to the body. For every set `X` of at most `N` points the unit ball `B` and the convex
hull `K` of `X ∩ B` give the same answers, and by the bound for the volume of convex hulls the ratio
`vol B / vol K` is at least `(n / (50 ln(N / n + 1)))^(n/2)`. So a deterministic procedure that
estimates the volume of convex bodies from the answers to `N` such questions has the same result for
two bodies whose volumes differ by this factor.

The body `K` can be chosen in such a way that it contains the ball of radius `1 / √n`. For this the
vectors of an orthonormal basis and their negatives are added to the points.

## Main results

* `TopComb.rpow_mul_volume_convexHull_inter_ball_le`: the hull of the points of `X` in the ball.
* `TopComb.exists_convex_body_same_answers`: a body that contains the ball of radius `1 / √n`.
* `TopComb.log_div_add_one_le_mul_log`: the case of at most `n^a` questions.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2, pp. 316–317.
-/

public section

open MeasureTheory Metric Module Set Real

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The convex hull of the points of `X` in a convex set `C` contains exactly those points of `X`
that belong to `C`. -/
theorem mem_convexHull_inter_union_iff {C X Y : Set E} (hC : Convex ℝ C) (hY : Y ⊆ C) {x : E}
    (hx : x ∈ X) : x ∈ convexHull ℝ (X ∩ C ∪ Y) ↔ x ∈ C :=
  ⟨fun h ↦ convexHull_min (union_subset inter_subset_right hY) hC h,
    fun h ↦ subset_convexHull ℝ _ (Or.inl ⟨hx, h⟩)⟩

/-- An upper bound for a ratio of volumes, solved for the larger volume. -/
private theorem inv_rpow_mul_le {a s v w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (h : v ≤ a ^ s * w) :
    a⁻¹ ^ s * v ≤ w := by
  calc a⁻¹ ^ s * v ≤ a⁻¹ ^ s * (a ^ s * w) := by gcongr
    _ = (a ^ s)⁻¹ * a ^ s * w := by rw [inv_rpow ha, mul_assoc]
    _ ≤ 1 * w := by gcongr; exact inv_mul_le_one
    _ = w := one_mul w

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Set E} {N : ℕ}

/-- **The volume of the hull of the points in the ball.** If `X` has at most `N` points, then the
volume of the unit ball is at least `(n / (50 ln(N / n + 1)))^(n/2)` times the volume of the convex
hull of the points of `X` in the ball. -/
theorem rpow_mul_volume_convexHull_inter_ball_le (hX : X.Finite) (hN : X.ncard ≤ N) :
    (finrank ℝ E / (50 * log (N / finrank ℝ E + 1))) ^ ((finrank ℝ E : ℝ) / 2) *
      volume.real (convexHull ℝ (X ∩ closedBall 0 1)) ≤ volume.real (closedBall (0 : E) 1) := by
  have h := volume_convexHull_le_rpow_log_div (hX.subset inter_subset_left)
    (inter_subset_right (s := X) (t := closedBall (0 : E) 1))
    ((ncard_le_ncard inter_subset_left hX).trans hN)
  have hL : 0 ≤ log ((N : ℝ) / finrank ℝ E + 1) :=
    log_nonneg (le_add_of_nonneg_left (by positivity))
  have h1 := inv_rpow_mul_le (by positivity) measureReal_nonneg h
  rwa [inv_div] at h1

/-- **Two bodies with the same answers.** Let `X` be a set of at most `N` points of an
`n`-dimensional space, `1 ≤ n ≤ N`. There is a compact convex set `K` between the balls of radius
`1 / √n` and `1` around the origin that contains the same points of `X` as the unit ball, while the
volume of the unit ball is at least `(n / (100 ln(N / n + 1)))^(n/2)` times the volume of `K`. -/
theorem exists_convex_body_same_answers (hX : X.Finite) (hN : X.ncard ≤ N)
    (hn : 1 ≤ finrank ℝ E) (hnN : finrank ℝ E ≤ N) :
    ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧ closedBall 0 (1 / √(finrank ℝ E)) ⊆ K ∧
      K ⊆ closedBall 0 1 ∧ (∀ x ∈ X, x ∈ K ↔ x ∈ closedBall (0 : E) 1) ∧
      (finrank ℝ E / (100 * log (N / finrank ℝ E + 1))) ^ ((finrank ℝ E : ℝ) / 2) *
        volume.real K ≤ volume.real (closedBall (0 : E) 1) := by
  let b := stdOrthonormalBasis ℝ E
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, hn⟩⟩
  set Y : Set E := range b ∪ range fun i ↦ -b i with hY
  have hYf : Y.Finite := (finite_range _).union (finite_range _)
  have hYB : Y ⊆ closedBall 0 1 := by simp [hY, range_subset_iff]
  have hYc : Y.ncard ≤ 2 * finrank ℝ E := by
    refine (ncard_union_le _ _).trans ?_
    have h1 := Finite.card_range_le b
    have h2 := Finite.card_range_le fun i ↦ -b i
    rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, Nat.card_coe_set_eq] at h1 h2
    omega
  have hVf : (X ∩ closedBall 0 1 ∪ Y).Finite := (hX.subset inter_subset_left).union hYf
  have hVB : X ∩ closedBall 0 1 ∪ Y ⊆ closedBall 0 1 := union_subset inter_subset_right hYB
  refine ⟨convexHull ℝ (X ∩ closedBall 0 1 ∪ Y), convex_convexHull ℝ _,
    hVf.isCompact_convexHull (𝕜 := ℝ), ?_, convexHull_min hVB (convex_closedBall 0 1),
    fun x hx ↦ mem_convexHull_inter_union_iff (convex_closedBall 0 1) hYB hx, ?_⟩
  · have h := closedBall_subset_convexHull_orthonormalBasis b
    rw [Fintype.card_fin] at h
    exact h.trans (convexHull_mono subset_union_right)
  · have h := volume_convexHull_le_rpow_log_div (N := N + 2 * finrank ℝ E) hVf hVB
      ((ncard_union_le _ _).trans (add_le_add
        ((ncard_le_ncard inter_subset_left hX).trans hN) hYc))
    have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
    set n := finrank ℝ E
    have hx : (1 : ℝ) ≤ N / n := by
      rw [le_div_iff₀ hn0, one_mul]
      exact_mod_cast hnN
    have hL : log (((N + 2 * n : ℕ) : ℝ) / n + 1) ≤ 2 * log (N / n + 1) := by
      have h1 : ((N + 2 * n : ℕ) : ℝ) / n + 1 = N / n + 3 := by
        push_cast
        field_simp
        ring
      have h2 : log ((N : ℝ) / n + 3) ≤ log ((N / n + 1) ^ 2) :=
        log_le_log (by linarith) (by nlinarith)
      rw [log_pow] at h2
      rw [h1]
      exact_mod_cast h2
    have hL0 : 0 ≤ log ((N : ℝ) / n + 1) := log_nonneg (by linarith)
    have hL1 : 0 ≤ log (((N + 2 * n : ℕ) : ℝ) / n + 1) :=
      log_nonneg (le_add_of_nonneg_left (by positivity))
    have h3 := inv_rpow_mul_le (a := 100 * log ((N : ℝ) / n + 1) / n) (s := (n : ℝ) / 2)
      (by positivity) measureReal_nonneg (h.trans (by
        gcongr ?_ ^ _ * _
        gcongr ?_ / _
        linarith))
    rwa [inv_div] at h3

/-- **Polynomially many questions.** For `N ≤ n^a`, `n ≥ 2` and `a ≥ 1`, one has
`ln(N / n + 1) ≤ a ln n`. So the ratio of the volumes in `exists_convex_body_same_answers` is at
least `(n / (100 a ln n))^(n/2)`. -/
theorem log_div_add_one_le_mul_log {n N a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hN : N ≤ n ^ a) :
    log (N / n + 1) ≤ a * log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← log_pow]
  refine log_le_log (by positivity) ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : (N : ℝ) / n ≤ (n : ℝ) ^ c := by
    rw [div_le_iff₀ hn0, mul_comm, ← pow_succ', add_comm c 1]
    exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ c := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_add, pow_one]
  nlinarith

end TopComb
