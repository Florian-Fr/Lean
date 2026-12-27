module

public import TopComb.Arrangement.Levels.VertexCounts

/-!
# The average number of vertices of a level

A simple arrangement of `n ≥ d` hyperplanes in dimension `d ≥ 1` has `C(n, d)` vertices, and their
levels are between `0` and `n - d`. So a level has `C(n, d - 1) / d` vertices on the average.

## Main results

* `TopComb.AffineArrangement.IsGeneralPosition.sum_ncard_vertices_level`: the sum over all levels.
* `TopComb.AffineArrangement.IsGeneralPosition.mul_sum_ncard_vertices_level`: **the average**, in
  the form `d ∑_k V_k = (n - d + 1) C(n, d - 1)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {u : V}

/-- The level of a point is at most the number of the hyperplanes that do not contain it. -/
theorem level_add_card_zeroIndices_le (f : ι → V →ᵃ[K] K) (u v : V) :
    level f u v + (zeroIndices f v).card ≤ Fintype.card ι := by
  classical
  rw [level, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · refine Finset.disjoint_left.2 fun i hi h => ?_
    rw [below_eq_filter_signVector, Finset.mem_filter_univ, signVector, mem_zeroIndices.1 h,
      sign_zero] at hi
    exact hi.1 rfl

variable [FiniteDimensional K V]

/-- **The sum over all levels** of a simple arrangement of `n` hyperplanes in dimension `d` is
`C(n, d)`. -/
theorem IsGeneralPosition.sum_ncard_vertices_level (hf : IsGeneralPosition f) (u : V) {m : ℕ}
    (hm : Fintype.card ι < m + finrank K V) :
    ∑ k ∈ Finset.range m, {v | (zeroIndices f v).card = finrank K V ∧ level f u v = k}.ncard =
      (Fintype.card ι).choose (finrank K V) := by
  classical
  have hfin := hf.finite_vertices
  have h0 : {v | (zeroIndices f v).card = finrank K V}.ncard =
      (Fintype.card ι).choose (finrank K V) := by
    have h1 := ncard_vertex_points (f := f) (u := u) fun _ => True
    simpa only [and_true, hf.faceDim_signVector_eq_zero_iff, hf.ncard_vertices] using h1
  rw [← h0]
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise (f := level f u)
    (t := Finset.range m) fun v hv => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  · have h1 : (zeroIndices f v).card = finrank K V := by simpa using hv
    have h2 := level_add_card_zeroIndices_le f u v
    rw [Finset.mem_coe, Finset.mem_range]
    omega

/-- **The average level**: for a simple arrangement of `n ≥ d` hyperplanes in dimension `d ≥ 1`, the
numbers of the vertices of level `0, …, n - d` have the average `C(n, d - 1) / d`. -/
theorem IsGeneralPosition.mul_sum_ncard_vertices_level (hf : IsGeneralPosition f) (u : V)
    (hd : 0 < finrank K V) (hn : finrank K V ≤ Fintype.card ι) :
    finrank K V * ∑ k ∈ Finset.range (Fintype.card ι - finrank K V + 1),
      {v | (zeroIndices f v).card = finrank K V ∧ level f u v = k}.ncard =
        (Fintype.card ι - finrank K V + 1) * (Fintype.card ι).choose (finrank K V - 1) := by
  rw [hf.sum_ncard_vertices_level u (by omega)]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hd
  rw [he] at hn ⊢
  rw [mul_comm, Nat.choose_succ_right_eq, mul_comm, Nat.add_sub_cancel]
  congr 1
  omega

end TopComb.AffineArrangement
