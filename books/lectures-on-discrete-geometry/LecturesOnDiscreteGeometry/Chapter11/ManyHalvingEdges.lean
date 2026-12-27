module

public import TopComb.KSets.ManyHalvingEdges
public import TopComb.KSets.MiddleLevel

/-!
# Chapter 11: Sets with many halving edges

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.2, pp. 273–274.

An arrangement of lines in `ℝ² = EuclideanSpace ℝ (Fin 2)` is given by affine forms `f i`, the line
with the index `i` is the set `f i = 0`. The second coordinate is the height, and `IsNonvertical`
means that no line is vertical. A point `v` is a vertex if two of the lines contain it, that is, if
the set `zeroIndices f v` has two elements; for lines in general position there are no points on
more than two lines. The number `level f (up 1) v` counts the lines strictly below `v`, and the
middle level of `n` lines, `n` even, is the level `n / 2 - 1`. The number `maxHalvingFacets 2 n` is
`HFAC_2(n)`, the largest number of halving edges of `n` points in general position in the plane.
-/

public section

open Finset EuclideanSpace TopComb TopComb.AffineArrangement TopComb.KSets TopComb.Vertical

namespace LecturesOnDiscreteGeometry

/-- **Every line contains a vertex of the middle level** (p. 273). In an arrangement of `2 k + 2`
nonvertical lines in general position in the plane every line contains a vertex of level `k`, and
the number of these vertices on the line is odd. -/
theorem page_273_middle_vertices {ι : Type*} [Fintype ι] {k : ℕ} (hk : Fintype.card ι = 2 * k + 2)
    {f : ι → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hf : IsGeneralPosition f)
    (hf' : AffineArrangement.IsNonvertical f (up 1)) (i : ι) :
    (∃ v, f i v = 0 ∧ #(zeroIndices f v) = 2 ∧ level f (up 1) v = k) ∧
      Odd {v | f i v = 0 ∧ #(zeroIndices f v) = 2 ∧ level f (up 1) v = k}.ncard := by
  have h := odd_ncard_vertices_on_line hf hf' hk i
  exact ⟨Set.nonempty_of_ncard_ne_zero h.pos.ne', h⟩

/-- **The construction of lines** (pp. 273–274). For every `m ≥ 1` there are `2^m` nonvertical lines
in general position in the plane such that at least `(m + 1) 2^(m - 2)` vertices are in the middle
level, that is, the level `2^(m - 1) - 1`, and every line contains a vertex of the middle level. -/
theorem page_273_lines {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : Fin (2 ^ m) → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ,
      AffineArrangement.IsNonvertical f (up 1) ∧ IsGeneralPosition f ∧
      (m + 1) * 2 ^ m ≤
        4 * {v | #(zeroIndices f v) = 2 ∧ level f (up 1) v = 2 ^ (m - 1) - 1}.ncard ∧
      ∀ i, ∃ v, f i v = 0 ∧ #(zeroIndices f v) = 2 ∧ level f (up 1) v = 2 ^ (m - 1) - 1 := by
  obtain ⟨l, hl, h⟩ := exists_lines_ncard_meetInMiddle hm
  have hk : Fintype.card (Fin (2 ^ m)) = 2 * (2 ^ (m - 1) - 1) + 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := Nat.two_pow_pos j
    rw [Fintype.card_fin, Nat.add_sub_cancel, pow_succ]
    omega
  have h1 := isNonvertical_verticalForm (d := 1) fun i => pointOfLine (l i)
  have h2 := linesInGeneralPosition_iff_isGeneralPosition.1 hl
  refine ⟨_, h1, h2, ?_, fun i => (page_273_middle_vertices hk h2 h1 i).1⟩
  rw [ncard_meetInMiddle hl.1, hl.ncard_halvingFacets hk] at h
  linarith

/-- **Sets with `n log n` halving edges** (pp. 273–274). For every `m ≥ 1` there are `2^m` points in
general position in the plane with at least `(m + 1) 2^(m - 2)` halving edges, and for every even
`n` there are `n` points in general position in the plane with at least `(n log₂ n) / 8` halving
edges. -/
theorem page_273_halving_edges :
    (∀ m, 1 ≤ m → ∃ p : Fin (2 ^ m) → EuclideanSpace ℝ (Fin 2), InGeneralPosition p ∧
      (m + 1) * 2 ^ m ≤ 4 * (halvingFacets p).ncard) ∧
    ∀ n, Even n → ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), InGeneralPosition p ∧
      n * Real.logb 2 n ≤ 8 * (halvingFacets p).ncard := by
  refine ⟨fun m hm => ?_, fun n hn => ?_⟩
  · obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq 2 (2 ^ m)
    exact ⟨p, hp, h ▸ succ_mul_two_pow_le_maxHalvingFacets hm⟩
  · obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq 2 n
    exact ⟨p, hp, h ▸ mul_logb_le_maxHalvingFacets hn⟩

/-- **The numbers `HFAC_2(n)` are nondecreasing** (p. 274) as a function on the even numbers `n`.
For odd `n` there are no halving edges. -/
theorem page_274_monotone {m n : ℕ} (hmn : m ≤ n) (hn : Even n) :
    maxHalvingFacets 2 m ≤ maxHalvingFacets 2 n :=
  maxHalvingFacets_mono hmn (hn.add even_two)

end LecturesOnDiscreteGeometry
