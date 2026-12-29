module

public import TopComb.Incidences.MaximumUnitDistances
public import TopComb.NumberTheory.SumsOfTwoSquaresLowerBound

@[expose] public section

/-!
# Few distinct distances: the square grid

* `TopComb.Incidences.minDistances_le_div_sqrt_log`: for `n ≥ 2` there are `n` points in the plane
  with at most `124 n / √(log n)` different distances. This is a theorem of P. Erdős.
* `TopComb.Incidences.card_distances_squareGrid_le`: the `s × s` grid is an example for `n = s²`.
* `TopComb.Incidences.exists_le_card_distances_squareGrid`: the bound has the right order for the
  grid.

The squares of the distances in the `s × s` grid are positive integers up to `2 (s - 1)²` that are
sums of two squares, and they include all such numbers up to `(s - 1)²`. So the bounds follow from
the bounds for the number of sums of two squares. For general `n` take `n` points of the least grid
with at least `n` points.

## References

* P. Erdős, *On sets of distances of n points*, Amer. Math. Monthly 53 (1946), 248–250.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.1.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The `s × s` grid: the points of the plane with coordinates in `{0, 1, …, s - 1}`. -/
def squareGrid (s : ℕ) : Finset ℝ² :=
  (range s ×ˢ range s).image fun q => !₂[(q.1 : ℝ), (q.2 : ℝ)]

theorem mem_squareGrid {s : ℕ} {p : ℝ²} :
    p ∈ squareGrid s ↔ ∃ a b : ℕ, a < s ∧ b < s ∧ !₂[(a : ℝ), (b : ℝ)] = p := by
  simp [squareGrid, and_assoc]

theorem card_squareGrid (s : ℕ) : #(squareGrid s) = s ^ 2 := by
  rw [squareGrid, card_image_of_injective, card_product, card_range, sq]
  intro q q' h
  have h0 : (q.1 : ℝ) = q'.1 := congrArg (fun x : ℝ² => x 0) h
  have h1 : (q.2 : ℝ) = q'.2 := congrArg (fun x : ℝ² => x 1) h
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

private theorem dist_mk (a b c d : ℝ) :
    dist (!₂[a, b] : ℝ²) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

private theorem finite_sums (x : ℝ) :
    {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ hm => Nat.le_floor hm.2.1

/-- The squares of the distances in the `s × s` grid are positive integers up to `2 (s - 1)²` that
are sums of two squares. -/
theorem card_distances_squareGrid_le_ncard {s : ℕ} {x : ℝ} (hx : 2 * ((s : ℝ) - 1) ^ 2 ≤ x) :
    #(distances (squareGrid s)) ≤
      {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (fun d hd => ?_) ((finite_sums x).image fun m : ℕ => √(m : ℝ))).trans
    (Set.ncard_image_le (finite_sums x))
  obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hd)
  obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
  obtain ⟨a, b, ha, hb, h4⟩ := mem_squareGrid.1 h1
  obtain ⟨c, d, hc, hd, h5⟩ := mem_squareGrid.1 h2
  have h6 (a c : ℕ) : (((a : ℤ) - c).natAbs : ℝ) ^ 2 = ((a : ℝ) - c) ^ 2 := by
    rw [Nat.cast_natAbs, ← Int.cast_pow, sq_abs]
    push_cast
    rfl
  have h7 {a c : ℕ} (ha : a < s) (hc : c < s) : ((a : ℝ) - c) ^ 2 ≤ ((s : ℝ) - 1) ^ 2 := by
    have ha : (a : ℝ) + 1 ≤ s := by exact_mod_cast ha
    have hc : (c : ℝ) + 1 ≤ s := by exact_mod_cast hc
    have := a.cast_nonneg (α := ℝ)
    have := c.cast_nonneg (α := ℝ)
    exact sq_le_sq' (by linarith) (by linarith)
  have h8 : dist q.1 q.2 = √((((a : ℤ) - c).natAbs ^ 2 + ((b : ℤ) - d).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [← h4, ← h5, dist_mk]
    push_cast [h6]
    rfl
  refine ⟨((a : ℤ) - c).natAbs ^ 2 + ((b : ℤ) - d).natAbs ^ 2, ⟨fun h0 => h3 ?_, ?_, _, _, rfl⟩,
    h8.symm⟩
  · rw [h0, Nat.cast_zero, Real.sqrt_zero] at h8
    exact dist_eq_zero.1 h8
  · push_cast [h6]
    linarith [h7 ha hc, h7 hb hd]

/-- The positive integers up to `(s - 1)²` that are sums of two squares are squares of distances in
the `s × s` grid. -/
theorem ncard_le_card_distances_squareGrid {s : ℕ} (hs : 1 ≤ s) :
    {m : ℕ | m ≠ 0 ∧ (m : ℝ) ≤ ((s : ℝ) - 1) ^ 2 ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard ≤
      #(distances (squareGrid s)) := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun m : ℕ => √(m : ℝ)) ?_ (fun m _ n _ h => ?_)
    (finite_toSet _)
  · rintro _ ⟨h0, h1, a, b, rfl⟩
    have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hs)
    have key {a : ℕ} (h : (a : ℝ) ^ 2 ≤ ((s : ℝ) - 1) ^ 2) : a < s := by
      have := abs_le_of_sq_le_sq h hs1
      have h2 : (a : ℝ) + 1 ≤ s := by linarith [le_abs_self (a : ℝ)]
      exact_mod_cast h2
    push_cast at h1
    have ha : a < s := key (by nlinarith [sq_nonneg (b : ℝ)])
    have hb : b < s := key (by nlinarith [sq_nonneg (a : ℝ)])
    refine mem_coe.2 (mem_image.2 ⟨(!₂[(a : ℝ), (b : ℝ)], !₂[((0 : ℕ) : ℝ), ((0 : ℕ) : ℝ)]),
      mem_offDiag.2 ⟨mem_squareGrid.2 ⟨a, b, ha, hb, rfl⟩,
        mem_squareGrid.2 ⟨0, 0, hs, hs, rfl⟩, fun h => h0 ?_⟩, ?_⟩)
    · have h2 : (a : ℝ) = (0 : ℕ) := congrArg (fun x : ℝ² => x 0) h
      have h3 : (b : ℝ) = (0 : ℕ) := congrArg (fun x : ℝ² => x 1) h
      rw [Nat.cast_inj] at h2 h3
      simp [h2, h3]
    · dsimp only
      rw [dist_mk]
      simp
  · exact Nat.cast_injective ((Real.sqrt_inj m.cast_nonneg n.cast_nonneg).1 h)

/-- If `n ≥ 2` and `(s - 1)² ≤ n`, then the `s × s` grid has at most `124 n / √(log n)` different
distances. -/
theorem card_distances_squareGrid_le_of_sq_le {s n : ℕ} (hn : 2 ≤ n)
    (h : ((s : ℝ) - 1) ^ 2 ≤ n) :
    (#(distances (squareGrid s)) : ℝ) ≤ 124 * (n / √(Real.log n)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have h1 := card_distances_squareGrid_le_ncard (s := s) (x := 2 * n) (by linarith)
  calc (#(distances (squareGrid s)) : ℝ) ≤ _ := Nat.cast_le.2 h1
    _ ≤ 62 * (2 * n / √(1 + Real.log (2 * n))) :=
        TwoSquares.ncard_sq_add_sq_le (by linarith)
    _ ≤ 62 * (2 * n / √(Real.log n)) := by
        have h2 : Real.log n ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
        gcongr
        linarith
    _ = _ := by ring

/-- **Few distances in the square grid**: for `s ≥ 2` the `n = s²` points of the `s × s` grid have
at most `124 n / √(log n)` different distances. -/
theorem card_distances_squareGrid_le {s : ℕ} (hs : 2 ≤ s) :
    (#(distances (squareGrid s)) : ℝ) ≤ 124 * ((s : ℝ) ^ 2 / √(Real.log ((s : ℝ) ^ 2))) := by
  have hs1 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h := card_distances_squareGrid_le_of_sq_le (s := s) (n := s ^ 2) (by nlinarith)
    (by push_cast; nlinarith)
  simpa only [Nat.cast_pow] using h

/-- **The number of distances in the square grid from below**: there is a constant `c > 0` such that
for `s ≥ 2` the `n = s²` points of the `s × s` grid have at least `c n / √(log n)` different
distances. -/
theorem exists_le_card_distances_squareGrid :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
      c * ((s : ℝ) ^ 2 / √(Real.log ((s : ℝ) ^ 2))) ≤ #(distances (squareGrid s)) := by
  obtain ⟨c, hc, h⟩ := TwoSquares.exists_le_ncard_sq_add_sq
  refine ⟨c / 8, by positivity, fun s hs => ?_⟩
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hx : 1 ≤ ((s : ℝ) - 1) ^ 2 := by nlinarith
  refine le_trans ?_ ((h _ hx).trans
    (Nat.cast_le.2 (ncard_le_card_distances_squareGrid (by omega : 1 ≤ s))))
  have h1 : (s : ℝ) ^ 2 / 4 ≤ ((s : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ Real.log ((s : ℝ) ^ 2) := by
    rw [Real.log_pow]
    have := Real.log_le_log two_pos hs2
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have h3 : Real.log (((s : ℝ) - 1) ^ 2) ≤ Real.log ((s : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h4 : √(1 + Real.log (((s : ℝ) - 1) ^ 2)) ≤ 2 * √(Real.log ((s : ℝ) ^ 2)) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have h5 : 0 < √(1 + Real.log (((s : ℝ) - 1) ^ 2)) :=
    Real.sqrt_pos.2 (by linarith [Real.log_nonneg hx])
  calc c / 8 * ((s : ℝ) ^ 2 / √(Real.log ((s : ℝ) ^ 2)))
      = c * ((s : ℝ) ^ 2 / 4 / (2 * √(Real.log ((s : ℝ) ^ 2)))) := by ring
    _ ≤ _ := by gcongr

/-- **Few distinct distances** (P. Erdős): for `n ≥ 2` there are `n` points in the plane with at
most `124 n / √(log n)` different distances. -/
theorem minDistances_le_div_sqrt_log {n : ℕ} (hn : 2 ≤ n) :
    (minDistances n : ℝ) ≤ 124 * (n / √(Real.log n)) := by
  have h1 : n ≤ #(squareGrid (n.sqrt + 1)) := by
    rw [card_squareGrid]
    exact (Nat.lt_succ_sqrt' n).le
  refine le_trans (Nat.cast_le.2 ((minDistances_mono h1).trans (minDistances_le _)))
    (card_distances_squareGrid_le_of_sq_le hn ?_)
  push_cast
  rw [add_sub_cancel_right]
  exact_mod_cast Nat.sqrt_le' n

end TopComb.Incidences
