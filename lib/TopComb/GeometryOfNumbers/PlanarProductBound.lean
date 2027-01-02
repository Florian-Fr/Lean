module

public import TopComb.GeometryOfNumbers.PlanarInteriorPoints

/-!
# The product bound for planar fully shifted bodies

Let `A` be a fully shifted body in the plane with the area `V` and the intercepts `p ≥ q ≥ 2`. Then
the interior of `A` has at least `V * (1 - 1 / p) * (1 - 2 / q)` integer points.

* `sum_ge_of_rotation`: a lower bound for the sum of a sequence in `[0, ∞)` with steps `-u` and
  `1 - u`;
* `sum_ceil_ge`: the sum of the numbers `⌈(1 + u) (k + δ)⌉ - 1`, `k < h`;
* `IsAntiBlocking.triangle_le_ncard_interior`: **the second bound** `(q - 2) (p - δ) / 2` for the
  number of integer points in the interior, where `δ = q - ⌈q⌉ + 1`;
* `IsFullyShifted.volume_mul_le_ncard_interior_of_planar`: **the product bound**.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 8.1 and Theorem 1.4.
-/

@[expose] public section

open Finset Function MeasureTheory

namespace TopComb.GeometryOfNumbers

/-- Let `x` be a sequence of nonnegative numbers that starts at `x 0 ≥ c ≥ 0` and whose steps are
`-u` or `1 - u`, where `u ≥ 0` and `u + c ≤ 1`. Then the mean of `x 0, …, x (N - 1)` is at least
`c / 2`. -/
theorem sum_ge_of_rotation {x : ℕ → ℝ} {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (huc : u + c ≤ 1)
    (h0 : c ≤ x 0) (hx : ∀ k, 0 ≤ x k)
    (hstep : ∀ k, x (k + 1) = x k - u ∨ x (k + 1) = x k - u + 1) (N : ℕ) :
    N * (c / 2) ≤ ∑ k ∈ range N, x k := by
  rcases hu.eq_or_lt with rfl | hu
  · have h1 (k : ℕ) : c ≤ x k := by
      induction k with
      | zero => exact h0
      | succ k ih => rcases hstep k with h | h <;> linarith
    calc (N : ℝ) * (c / 2) = ∑ _k ∈ range N, c / 2 := by simp
      _ ≤ _ := sum_le_sum fun k _ => by linarith [h1 k]
  have key (N : ℕ) : 0 ≤ ∑ k ∈ range N, (x k - c / 2) ∧
      (x 0 - x N) * (x 0 + x N + u - c) ≤ 2 * u * ∑ k ∈ range N, (x k - c / 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h1 : (x 0 - (x N - u)) * (x 0 + (x N - u) + u - c) ≤
          2 * u * (∑ k ∈ range N, (x k - c / 2) + (x N - c / 2)) := by
        nlinarith [ih.2]
      constructor
      · rcases le_or_gt (c / 2) (x N) with h2 | h2
        · linarith [ih.1]
        · have h3 : 0 ≤ (x 0 - (x N - u)) * (x 0 + (x N - u) + u - c) :=
            mul_nonneg (by linarith) (by linarith [hx N])
          exact nonneg_of_mul_nonneg_right (h3.trans h1) (by positivity)
      · rcases hstep N with h2 | h2 <;> rw [h2]
        · exact h1
        · refine le_trans ?_ h1
          nlinarith [hx N]
  have h1 := (key N).1
  rw [sum_sub_distrib] at h1
  simp only [sum_const, card_range, nsmul_eq_mul] at h1
  linarith

/-- The sum of the numbers `⌈(1 + u) (k + δ)⌉ - 1` for `k < h`. With `q = h + δ` and
`p = (1 + u) q` the bound is `(q - 2) (p - δ) / 2`. -/
theorem sum_ceil_ge {u δ : ℝ} (hu : 0 ≤ u) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h : ℕ) :
    (h + δ - 2) * ((1 + u) * (h + δ) - δ) / 2 ≤
      ∑ k ∈ range h, ((⌈(1 + u) * (k + δ)⌉ : ℝ) - 1) := by
  let w : ℕ → ℝ := fun k => (1 + u) * (k + δ)
  let x : ℕ → ℝ := fun k => ⌈w k⌉ - w k
  have hx (k : ℕ) : 0 ≤ x k := sub_nonneg.2 (Int.le_ceil _)
  have h1 : ∑ k ∈ range h, w k = (1 + u) * (h * (h - 1) / 2 + h * δ) := by
    induction h with
    | zero => simp
    | succ h ih => rw [sum_range_succ, ih]; simp only [w]; push_cast; ring
  have h2 : ∑ k ∈ range h, ((⌈(1 + u) * (k + δ)⌉ : ℝ) - 1) =
      ∑ k ∈ range h, x k + (1 + u) * (h * (h - 1) / 2 + h * δ) - h := by
    rw [← h1, ← sum_add_distrib]
    have h3 : (h : ℝ) = ∑ _k ∈ range h, (1 : ℝ) := by simp
    rw [h3]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by simp only [x, w]; ring
  have h3 : (h : ℝ) * ((1 - δ - u) / 2) - u * δ * (2 - δ) / 2 ≤ ∑ k ∈ range h, x k := by
    rcases le_or_gt (1 - δ) u with h4 | h4
    · have h5 : 0 ≤ ∑ k ∈ range h, x k := sum_nonneg fun k _ => hx k
      have h6 : (h : ℝ) * ((1 - δ - u) / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) (by linarith)
      have h7 : 0 ≤ u * δ * (2 - δ) := mul_nonneg (mul_nonneg hu hδ0.le) (by linarith)
      linarith
    · have h5 : ⌈w 0⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        simp only [w, Nat.cast_zero, zero_add, Int.cast_one, sub_self]
        exact ⟨by positivity, by nlinarith⟩
      have h6 := sum_ge_of_rotation (x := x) (u := u) (c := 1 - δ - u) hu (by linarith)
        (by linarith) (by
          simp only [x]
          rw [h5]
          simp only [w, Nat.cast_zero, zero_add, Int.cast_one]
          nlinarith) hx (fun k => ?_) h
      · have h7 : 0 ≤ u * δ * (2 - δ) := mul_nonneg (mul_nonneg hu hδ0.le) (by linarith)
        linarith
      · have hw : w (k + 1) = w k + u + 1 := by simp only [w]; push_cast; ring
        have h7 : x (k + 1) = ⌈w k + u⌉ - w k - u := by
          simp only [x]
          rw [hw, Int.ceil_add_one]; push_cast; ring
        rw [h7]
        rcases le_or_gt (w k + u) ⌈w k⌉ with h8 | h8
        · left
          have h9 : ⌈w k + u⌉ = ⌈w k⌉ :=
            le_antisymm (Int.ceil_le.2 h8) (Int.ceil_mono (by linarith))
          rw [h9]
        · right
          have h9 : ⌈w k + u⌉ = ⌈w k⌉ + 1 := by
            refine le_antisymm (Int.ceil_le.2 ?_) (Int.add_one_le_of_lt (Int.lt_ceil.2 h8))
            push_cast
            linarith [Int.le_ceil (w k)]
          rw [h9]; push_cast; simp only [x]; ring
  rw [h2]
  have h4 : (1 + u) * (h * (h - 1) / 2 + h * δ) - h +
      ((h : ℝ) * ((1 - δ - u) / 2) - u * δ * (2 - δ) / 2) =
        (h + δ - 2) * ((1 + u) * (h + δ) - δ) / 2 := by ring
  linarith

variable {A : Set (Fin 2 → ℝ)}

/-- **The second bound for the integer points in the interior** of a planar anti-blocking body with
the intercepts `p ≥ q = h + δ`, where `h` is a natural number and `0 < δ ≤ 1`. -/
theorem IsAntiBlocking.triangle_le_ncard_interior (hA : IsAntiBlocking A) {h : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq : intercept A 1 = h + δ)
    (hpq : intercept A 1 ≤ intercept A 0) :
    (intercept A 1 - 2) * (intercept A 0 - δ) / 2 ≤ (integerPoints (interior A)).ncard := by
  have hp0 := hA.intercept_pos 0
  have hq0 := hA.intercept_pos 1
  set p := intercept A 0
  set q := intercept A 1
  have hj (j : ℕ) (hj : j < h) : (j : ℝ) + 1 < q := by
    have : (j : ℝ) + 1 ≤ h := by exact_mod_cast hj
    rw [hq]; linarith
  have h1 := hA.sum_ceil_le_ncard_interior (h := h) (by linarith)
    (w := fun j => p * (1 - (j + 1) / q)) (fun j hjh => ?_) fun j hjh => ?_
  · refine le_trans ?_ h1
    have h2 := sum_ceil_ge (u := p / q - 1) (by rw [sub_nonneg, one_le_div hq0]; exact hpq)
      hδ0 hδ1 h
    rw [← hq, add_sub_cancel, div_mul_cancel₀ _ hq0.ne'] at h2
    refine h2.trans_eq ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hjh => ?_
    have h3 : ((h - 1 - j : ℕ) : ℝ) = h - 1 - j := by
      have := mem_range.1 hjh
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have h4 : p / q * (((h - 1 - j : ℕ) : ℝ) + δ) = p * (1 - (j + 1) / q) := by
      rw [h3]
      field_simp
      rw [hq]; ring
    rw [h4]
  · have h2 := (div_lt_one hq0).2 (hj j hjh)
    exact mul_pos hp0 (by linarith)
  · have h2 := (div_lt_one hq0).2 (hj j hjh)
    refine hA.mem_of_sum_div_le_one (fun i => ?_) ?_
    · fin_cases i
      · exact mul_nonneg hp0.le (by linarith)
      · change (0 : ℝ) ≤ j + 1; positivity
    · rw [Fin.sum_univ_two]
      change p * (1 - (j + 1) / q) / p + (j + 1) / q ≤ 1
      rw [mul_div_cancel_left₀ _ hp0.ne']
      linarith

/-- **The product bound** for a planar fully shifted body with the intercepts `p ≥ q ≥ 2`: the
interior has at least `V * (1 - 1 / p) * (1 - 2 / q)` integer points, where `V` is the area. -/
theorem IsFullyShifted.volume_mul_le_ncard_interior_of_planar (hA : IsFullyShifted A)
    (h2 : 2 ≤ intercept A 1) :
    volume.real A * (1 - 1 / intercept A 0) * (1 - 2 / intercept A 1) ≤
      (integerPoints (interior A)).ncard := by
  have hpq : intercept A 1 ≤ intercept A 0 := hA.antitone_intercept (by decide)
  obtain ⟨h, δ, hδ0, hδ1, hq⟩ : ∃ (h : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ intercept A 1 = h + δ := by
    have h3 : 1 ≤ ⌈intercept A 1⌉ := Int.ceil_pos.2 (by linarith)
    obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h3)
    have h4 : (h : ℝ) = ⌈intercept A 1⌉ - 1 := by
      have : ((h : ℤ) : ℝ) = ((⌈intercept A 1⌉ - 1 : ℤ) : ℝ) := by rw [hh]
      push_cast at this; exact this
    refine ⟨h, intercept A 1 - h, ?_, ?_, by ring⟩
    · rw [h4]; linarith [Int.ceil_lt_add_one (intercept A 1)]
    · rw [h4]; linarith [Int.le_ceil (intercept A 1)]
  have h3 := hA.volume_sub_le_ncard_interior hδ0 hδ1 hq
  have h4 := hA.triangle_le_ncard_interior hδ0 hδ1 hq hpq
  set p := intercept A 0
  set q := intercept A 1
  set V := volume.real A
  set I : ℝ := ((integerPoints (interior A)).ncard : ℝ)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have h5 : 0 ≤ (1 - 1 / p) * (1 - 2 / q) := by
    refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 ?_)
    · rw [div_le_one hp0]; linarith
    · rw [div_le_one hq0]; exact h2
  have h6 : (1 - 1 / p) * (1 - 2 / q) ≤ 1 := by
    have h7 : 1 - 1 / p ≤ 1 := sub_le_self _ (by positivity)
    have h8 : 1 - 2 / q ≤ 1 := sub_le_self _ (by positivity)
    have h9 : 0 ≤ 1 - 2 / q := by rw [sub_nonneg, div_le_one hq0]; exact h2
    nlinarith
  set r := (1 - 1 / p) * (1 - 2 / q) with hr
  have h7 : (1 - r) * ((q - 2) * (p - δ) / 2) + r * (V - (p + q / 2 - δ * (3 - δ) / 2)) =
      r * V + (1 - δ) * (q - 2) * (q + δ * (p - 1)) / (2 * p * q) := by
    rw [hr]
    field_simp
    ring
  have h8 : 0 ≤ (1 - δ) * (q - 2) * (q + δ * (p - 1)) / (2 * p * q) := by
    have h9 : 0 ≤ δ * (p - 1) := mul_nonneg hδ0.le (by linarith)
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by positivity)
  have h9 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h6)
  have h10 := mul_le_mul_of_nonneg_left h3 h5
  calc V * (1 - 1 / p) * (1 - 2 / q) = r * V := by rw [hr]; ring
    _ ≤ (1 - r) * I + r * I := by linarith
    _ = I := by ring

end TopComb.GeometryOfNumbers
