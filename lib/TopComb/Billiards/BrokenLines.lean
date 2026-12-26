module

public import TopComb.Billiards.Reflection

/-!
# Reflected broken lines are shortest

A broken line `w 0, w 1, …, w (N + 1)` in a Euclidean space is reflected at the convex sets
`C 0, …, C (N - 1)` if its vertex `w (k + 1)` is in `C k` and the law of reflection holds there.
Then it is not longer than any other broken line with the same endpoints whose vertices are in the
same sets (`IsReflectedLine.sum_dist_le`). This is the convexity of the length: for the direction
`u k` of the segment from `w k` to `w (k + 1)` and any other points `v k` the distance of `v k` and
`v (k + 1)` is at least `⟪u k, v (k + 1) - v k⟫`, with equality for `v = w`, and the law of
reflection gives the sign of the terms that remain after a summation by parts.

In particular the length is at most the sum of the distances of the endpoints from any point `z`
that belongs to all the sets (`IsReflectedLine.sum_dist_le_of_mem`). The source is D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.4, where this is proved with a
space that is glued from copies of the space; see `TopComb.Billiards.Development`.
-/

@[expose] public section

open Set Finset
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ℕ → Set E} {N : ℕ}
  {w u : ℕ → E}

/-- The broken line with the vertices `w 0, …, w (N + 1)` and the unit directions `u 0, …, u N` is
**reflected** at the sets `C 0, …, C (N - 1)`: its segments are not degenerate, and at the vertex
`w (k + 1)` the law of reflection for the set `C k` holds. -/
structure IsReflectedLine (C : ℕ → Set E) (N : ℕ) (w u : ℕ → E) : Prop where
  /-- The directions have length one. -/
  norm_eq : ∀ k ≤ N, ‖u k‖ = 1
  /-- Consecutive vertices are different. -/
  ne : ∀ k ≤ N, w k ≠ w (k + 1)
  /-- `u k` is the direction from `w k` to `w (k + 1)`. -/
  sub_eq : ∀ k ≤ N, w (k + 1) - w k = dist (w k) (w (k + 1)) • u k
  /-- The law of reflection. -/
  reflectsAt : ∀ k < N, ReflectsAt (C k) (w (k + 1)) (u k) (u (k + 1))

namespace IsReflectedLine

/-- Summation by parts, with the law of reflection at the inner vertices. -/
theorem inner_sub_inner_le_sum (h : IsReflectedLine C N w u) {v : ℕ → E}
    (hv : ∀ k < N, v (k + 1) ∈ C k) {n : ℕ} (hn : n ≤ N) :
    ⟪u n, v (n + 1) - w (n + 1)⟫ - ⟪u 0, v 0 - w 0⟫ ≤
      ∑ k ∈ range (n + 1), ⟪u k, (v (k + 1) - v k) - (w (k + 1) - w k)⟫ := by
  induction n with
  | zero =>
    rw [zero_add, sum_range_one, ← inner_sub_right]
    exact le_of_eq (congrArg _ (by abel))
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih (by omega)
    have h2 := (h.reflectsAt n (by omega)).inner_nonneg (hv n (by omega))
    have e : v (n + 1 + 1) - v (n + 1) - (w (n + 1 + 1) - w (n + 1)) =
        (v (n + 1 + 1) - w (n + 1 + 1)) - (v (n + 1) - w (n + 1)) := by abel
    rw [e, inner_sub_right (u (n + 1)) (_ - _) (v (n + 1) - w (n + 1))]
    rw [inner_sub_left] at h2
    linarith

theorem inner_sub (h : IsReflectedLine C N w u) {k : ℕ} (hk : k ≤ N) :
    ⟪u k, w (k + 1) - w k⟫ = dist (w k) (w (k + 1)) := by
  rw [h.sub_eq k hk, inner_smul_right, real_inner_self_eq_norm_sq, h.norm_eq k hk, one_pow, mul_one]

theorem inner_le_dist (h : IsReflectedLine C N w u) {k : ℕ} (hk : k ≤ N) (x y : E) :
    ⟪u k, y - x⟫ ≤ dist x y := by
  rw [dist_comm, dist_eq_norm]
  simpa [h.norm_eq k hk] using real_inner_le_norm (u k) (y - x)

/-- **A reflected broken line has minimal length** among the broken lines with the same endpoints
and with vertices in the same sets `C 0, …, C (N - 1)`. -/
theorem sum_dist_le (h : IsReflectedLine C N w u) {v : ℕ → E} (h0 : v 0 = w 0)
    (h1 : v (N + 1) = w (N + 1)) (hv : ∀ k < N, v (k + 1) ∈ C k) :
    ∑ k ∈ range (N + 1), dist (w k) (w (k + 1)) ≤ ∑ k ∈ range (N + 1), dist (v k) (v (k + 1)) := by
  have h2 := h.inner_sub_inner_le_sum hv le_rfl
  rw [h0, h1, sub_self, sub_self, inner_zero_right, inner_zero_right, sub_zero] at h2
  rw [← sub_nonneg, ← sum_sub_distrib]
  refine h2.trans (sum_le_sum fun k hk ↦ ?_)
  have hk : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [inner_sub_right, h.inner_sub hk]
  exact sub_le_sub_right (h.inner_le_dist hk _ _) _

/-- **A reflected broken line is not longer than the way over a common point** `z` of the sets
`C 0, …, C (N - 1)`. -/
theorem sum_dist_le_of_mem (h : IsReflectedLine C N w u) {z : E} (hz : ∀ k < N, z ∈ C k) :
    ∑ k ∈ range (N + 1), dist (w k) (w (k + 1)) ≤ dist (w 0) z + dist z (w (N + 1)) := by
  have h2 := h.inner_sub_inner_le_sum (v := fun _ ↦ z) hz le_rfl
  have h3 : ∑ k ∈ range (N + 1), ⟪u k, z - z - (w (k + 1) - w k)⟫ =
      -∑ k ∈ range (N + 1), dist (w k) (w (k + 1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [sub_self, zero_sub, inner_neg_right, h.inner_sub (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  rw [h3] at h2
  have h4 := h.inner_le_dist N.zero_le (w 0) z
  have h5 := h.inner_le_dist le_rfl z (w (N + 1))
  rw [← neg_sub z, inner_neg_right] at h5
  linarith

/-- After a reflection at `C k` the next vertex is not in `C k`. -/
theorem notMem (h : IsReflectedLine C N w u) {k : ℕ} (hk : k < N) : w (k + 2) ∉ C k := by
  have h1 := (h.reflectsAt k hk).add_smul_notMem (dist_pos.2 (h.ne (k + 1) hk))
  rwa [← h.sub_eq (k + 1) hk, add_sub_cancel] at h1

/-- Consecutive reflections are at different sets. -/
theorem ne_succ (h : IsReflectedLine C N w u) {k : ℕ} (hk : k + 1 < N) : C k ≠ C (k + 1) :=
  fun e ↦ h.notMem (k.lt_succ_self.trans hk) (e ▸ (h.reflectsAt (k + 1) hk).mem)

/-- At a single convex set a broken line is reflected at most once. -/
theorem le_one_of_forall_eq (h : IsReflectedLine C N w u) (hC : ∀ k < N, C k = C 0) : N ≤ 1 := by
  by_contra! hN
  exact h.ne_succ hN (hC 1 hN).symm

/-- At every vertex the broken line is longer than the shortcut. -/
theorem dist_lt_dist_add_dist (h : IsReflectedLine C N w u) {k : ℕ} (hk : k < N) :
    dist (w k) (w (k + 2)) < dist (w k) (w (k + 1)) + dist (w (k + 1)) (w (k + 2)) := by
  set r := dist (w k) (w (k + 1)) with hr
  set s := dist (w (k + 1)) (w (k + 2)) with hs
  have hr0 : 0 < r := dist_pos.2 (h.ne k hk.le)
  have hs0 : 0 < s := dist_pos.2 (h.ne (k + 1) hk)
  have e : w (k + 2) - w k = r • u k + s • u (k + 1) := by
    rw [← h.sub_eq k hk.le, ← h.sub_eq (k + 1) hk]
    abel
  have hi : ⟪u k, u (k + 1)⟫ < 1 := (inner_lt_one_iff_real_of_norm_eq_one (h.norm_eq k hk.le)
    (h.norm_eq (k + 1) hk)).2 (h.reflectsAt k hk).ne
  rw [dist_comm, dist_eq_norm, e]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
    h.norm_eq k hk.le, h.norm_eq (k + 1) hk, mul_one, mul_one, Real.norm_of_nonneg hr0.le,
    Real.norm_of_nonneg hs0.le]
  nlinarith [mul_pos hr0 hs0]

end IsReflectedLine

end TopComb.Billiards
