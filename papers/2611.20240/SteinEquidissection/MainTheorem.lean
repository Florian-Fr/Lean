module

public import TopComb.Planar.PolyominoDissections

/-!
# Equidissections of balanced polygons

This file contains Theorem 2 of arXiv:2611.20240, the conjecture of Stein: a balanced polygon has no
dissection into an odd number of triangles of equal area. The centrally symmetric polygons, the
polyominoes and the square are special cases.

A polygon is given by its vertices `p : Fin n → EuclideanSpace ℝ (Fin 2)` in cyclic order.
`IsSimplePolygon p` means that it has no intersections with itself, `polygon p` is the boundary
curve and `filledHull (polygon p)` is the region that it bounds, with the curve. A dissection `T`
into `N` triangles is a family of `N` triples of vertices.

## Main results

* `SteinEquidissection.theorem_2`: Theorem 2.
* `SteinEquidissection.theorem_2_centrallySymmetric`, `SteinEquidissection.theorem_2_polyomino`,
  `SteinEquidissection.theorem_2_square`: the special cases from the introduction.
* `SteinEquidissection.theorem_2_axisParallel`: polygons whose sides are parallel to the axes.

## References

* D. Krachun, *A proof of Stein's equidissection conjecture*, arXiv:2611.20240.
* P. Monsky, *On dividing a square into triangles*, Amer. Math. Monthly 77 (1970), 161–164.
* S. Stein, *A generalized conjecture about cutting a polygon into triangles of equal areas*,
  Discrete Comput. Geom. 24 (2000), 141–145.
-/

@[expose] public section

open Set TauCeti TopComb TopComb.Planar

namespace SteinEquidissection

variable {n N : ℕ} {T : Fin N → Fin 3 → EuclideanSpace ℝ (Fin 2)}

/-- **Theorem 2 of arXiv:2611.20240 (Stein's conjecture).** If the region of a balanced polygon is
dissected into `N` triangles of equal area, then `N` is even. -/
theorem theorem_2 [NeZero n] {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : IsSimplePolygon p)
    (hb : IsBalanced p) (hT : IsEquidissection (filledHull (polygon p)) T) : Even N := by
  simpa using hT.even_card_of_isBalanced hp hb

/-- **Centrally symmetric polygons** (P. Monsky, 1990): if the reflection in a point `c` maps the
vertex `p i` to the vertex `p (i + k)`, for all `i`, then the region of the polygon has no
dissection into an odd number of triangles of equal area. -/
theorem theorem_2_centrallySymmetric [NeZero n] {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : IsSimplePolygon p) (k : Fin n) (c : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i, p (i + k) = (2 : ℝ) • c - p i)
    (hT : IsEquidissection (filledHull (polygon p)) T) : Even N :=
  theorem_2 hp (.of_reflection k c hc) hT

/-- **Polygons whose sides are parallel to the axes** are balanced, so their regions have no
dissection into an odd number of triangles of equal area. -/
theorem theorem_2_axisParallel [NeZero n] {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : IsSimplePolygon p) (h : ∀ i, p (i + 1) 0 = p i 0 ∨ p (i + 1) 1 = p i 1)
    (hT : IsEquidissection (filledHull (polygon p)) T) : Even N := by
  refine theorem_2 hp (.of_two_directions (a := !₂[(1 : ℝ), 0]) (b := !₂[(0 : ℝ), 1]) ?_ ?_) hT
  · rw [Submodule.disjoint_span_singleton' (by
      intro h
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)]
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ht
  · intro i
    rcases h i with h | h
    · refine .inr (Submodule.mem_span_singleton.2 ⟨p (i + 1) 1 - p i 1, ?_⟩)
      ext j
      fin_cases j <;> simp [h]
    · refine .inl (Submodule.mem_span_singleton.2 ⟨p (i + 1) 0 - p i 0, ?_⟩)
      ext j
      fin_cases j <;> simp [h]

/-- **Polyominoes** (S. Stein, 1999, for odd area; I. Praton, 2002): a finite union of squares
`[a, a + 1] × [b, b + 1]` with integers `a`, `b` has no dissection into an odd number of triangles
of equal area. The union may have holes, and it need not be connected. -/
theorem theorem_2_polyomino {C : Finset (ℤ × ℤ)}
    (hT : IsEquidissection (⋃ c ∈ C, unitSquare c) T) : Even N := by
  simpa using hT.even_card_of_polyomino

/-- **The square** (P. Monsky, 1970): the unit square has no dissection into an odd number of
triangles of equal area. -/
theorem theorem_2_square (hT : IsEquidissection {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} T) : Even N := by
  simpa using hT.even_card_of_square

end SteinEquidissection
