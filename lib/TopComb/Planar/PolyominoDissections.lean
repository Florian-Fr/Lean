module

public import TauCeti.Analysis.Normed.Module.FilledHull
public import TopComb.Planar.EqualAreaDissections

/-!
# Equidissections of squares and polyominoes

A unit square cannot be dissected into an odd number of triangles of equal area. This is the theorem
of Monsky. More generally, the same holds for polyominoes, that is, for finite unions of the squares
`[a, a + 1] × [b, b + 1]` with integers `a`, `b`. A polyomino need not be connected, and it may have
holes.

Both are cases of `TopComb.Planar.IsEquidissection.even_card_of_isPolygonDissection`, since a
polyomino is dissected into unit squares, which are balanced polygons.

## Main results

* `TopComb.Planar.IsEquidissection.even_card_of_square`: **Monsky's theorem.**
* `TopComb.Planar.IsEquidissection.even_card_of_polyomino`: the theorem for polyominoes.

## References

* P. Monsky, *On dividing a square into triangles*, Amer. Math. Monthly 77 (1970), 161–164.
* S. Stein, *Cutting a polyomino into triangles of equal areas*, Amer. Math. Monthly 106 (1999),
  255–257.
* I. Praton, *Cutting polyominos into equal-area triangles*, Amer. Math. Monthly 109 (2002),
  818–826.
-/

@[expose] public section

open Set TauCeti Metric

namespace TopComb.Planar

/-- The square `[a, a + 1] × [b, b + 1]` in the plane for a pair `c = (a, b)` of integers. -/
def unitSquare (c : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (c.1 : ℝ) (c.1 + 1) ∧ x 1 ∈ Icc (c.2 : ℝ) (c.2 + 1)}

/-- The vertices of the square, counterclockwise. -/
noncomputable def squareVertices (c : ℤ × ℤ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(c.1 : ℝ), (c.2 : ℝ)], !₂[(c.1 : ℝ) + 1, (c.2 : ℝ)], !₂[(c.1 : ℝ) + 1, (c.2 : ℝ) + 1],
    !₂[(c.1 : ℝ), (c.2 : ℝ) + 1]]

variable {c : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}

theorem unitSquare_eq_preimage (c : ℤ × ℤ) : unitSquare c =
    planeCoordinates ⁻¹' (Icc (c.1 : ℝ) (c.1 + 1) ×ˢ Icc (c.2 : ℝ) (c.2 + 1)) := rfl

theorem interior_unitSquare (c : ℤ × ℤ) : interior (unitSquare c) =
    {x | x 0 ∈ Ioo (c.1 : ℝ) (c.1 + 1) ∧ x 1 ∈ Ioo (c.2 : ℝ) (c.2 + 1)} := by
  rw [unitSquare_eq_preimage, ← planeCoordinates.coe_toHomeomorph, ← Homeomorph.preimage_interior,
    interior_prod_eq, interior_Icc, interior_Icc]
  rfl

theorem isCompact_unitSquare (c : ℤ × ℤ) : IsCompact (unitSquare c) := by
  rw [unitSquare_eq_preimage, ← planeCoordinates.coe_toHomeomorph,
    planeCoordinates.toHomeomorph.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

theorem convex_unitSquare (c : ℤ × ℤ) : Convex ℝ (unitSquare c) := by
  rw [unitSquare_eq_preimage]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
    (planeCoordinates : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)

/-- The edges of the square in terms of the coordinates. -/
theorem mem_edge_squareVertices (i : Fin 4) : x ∈ edge (squareVertices c) i ↔ x ∈ unitSquare c ∧
    ![x 1 = c.2, x 0 = c.1 + 1, x 1 = c.2 + 1, x 0 = c.1] i := by
  have hext {y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
    ext j
    fin_cases j
    exacts [h0, h1]
  rw [edge, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    fin_cases i <;> simp [squareVertices, unitSquare] <;> and_intros <;> nlinarith
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val] at h
    · refine ⟨x 0 - c.1, ⟨by linarith, by linarith⟩, (hext ?_ ?_).symm⟩ <;>
        simp [squareVertices, h] <;> ring
    · refine ⟨x 1 - c.2, ⟨by linarith, by linarith⟩, (hext ?_ ?_).symm⟩ <;>
        simp [squareVertices, h] <;> ring
    · refine ⟨c.1 + 1 - x 0, ⟨by linarith, by linarith⟩, (hext ?_ ?_).symm⟩ <;>
        simp [squareVertices, h] <;> ring
    · refine ⟨c.2 + 1 - x 1, ⟨by linarith, by linarith⟩, (hext ?_ ?_).symm⟩ <;>
        simp [squareVertices, h] <;> ring

theorem isSimplePolygon_squareVertices (c : ℤ × ℤ) : IsSimplePolygon (squareVertices c) where
  three_le := by norm_num
  injective i j h := by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    fin_cases i <;> fin_cases j <;> simp [squareVertices] at h0 h1 ⊢
  inter_subset i j hij x hx := by
    have hext {y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
      ext j
      fin_cases j
      exacts [h0, h1]
    have hi := ((mem_edge_squareVertices i).1 hx.1).2
    have hj := ((mem_edge_squareVertices j).1 hx.2).2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val, ne_eq, not_true_eq_false] at hi hj hij <;>
      first
      | exact absurd (hi.symm.trans hj) (by simp)
      | refine ⟨.inl (hext ?_ ?_), .inr (hext ?_ ?_)⟩ <;> (simp [squareVertices, *]; done)
      | refine ⟨.inr (hext ?_ ?_), .inl (hext ?_ ?_)⟩ <;> simp [squareVertices, *]

/-- The region of the polygon is the square. -/
theorem filledHull_polygon_squareVertices (c : ℤ × ℤ) :
    filledHull (polygon (squareVertices c)) = unitSquare c := by
  have hsub : polygon (squareVertices c) ⊆ unitSquare c := iUnion_subset fun i x hx =>
    ((mem_edge_squareVertices i).1 hx).1
  refine Subset.antisymm ?_ (subset_filledHull_of_frontier_subset
    (isCompact_unitSquare c).isBounded fun x hx => ?_)
  · refine (filledHull_subset_closedConvexHull ?_).trans
      (closedConvexHull_min hsub (convex_unitSquare c) (isCompact_unitSquare c).isClosed)
    exact ⟨_, mem_iUnion.2 ⟨0, left_mem_segment ℝ _ _⟩⟩
  · rw [(isCompact_unitSquare c).isClosed.frontier_eq, interior_unitSquare] at hx
    by_contra hcon
    have h (i : Fin 4) := fun h => hcon (mem_iUnion.2 ⟨i, (mem_edge_squareVertices i).2 ⟨hx.1, h⟩⟩)
    exact hx.2 ⟨⟨lt_of_le_of_ne hx.1.1.1 fun h' => h 3 h'.symm, lt_of_le_of_ne hx.1.1.2 (h 1)⟩,
      lt_of_le_of_ne hx.1.2.1 fun h' => h 0 h'.symm, lt_of_le_of_ne hx.1.2.2 (h 2)⟩

theorem isBalanced_squareVertices (c : ℤ × ℤ) : IsBalanced (squareVertices c) := by
  refine .of_reflection 2 !₂[(c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2] fun i => ?_
  ext j
  fin_cases i <;> fin_cases j <;> simp [squareVertices] <;> ring

/-- A finite union of unit squares is dissected into these squares. -/
theorem isPolygonDissection_unitSquares (C : Finset (ℤ × ℤ)) :
    IsPolygonDissection (⋃ c ∈ C, unitSquare c) fun c : C => squareVertices c where
  isSimplePolygon c := isSimplePolygon_squareVertices c
  iUnion_filledHull := by
    simp only [filledHull_polygon_squareVertices]
    exact iUnion_subtype (· ∈ C) fun c => unitSquare c
  disjoint_interior c d hcd := by
    simp only [filledHull_polygon_squareVertices, interior_unitSquare]
    rw [disjoint_left]
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨h5, h6⟩, h7, h8⟩
    refine hcd (Subtype.ext (Prod.ext ?_ ?_))
    · have h9 : ((c : ℤ × ℤ).1 : ℝ) < (d : ℤ × ℤ).1 + 1 := h1.trans h6
      have h10 : ((d : ℤ × ℤ).1 : ℝ) < (c : ℤ × ℤ).1 + 1 := h5.trans h2
      norm_cast at h9 h10
      omega
    · have h9 : ((c : ℤ × ℤ).2 : ℝ) < (d : ℤ × ℤ).2 + 1 := h3.trans h8
      have h10 : ((d : ℤ × ℤ).2 : ℝ) < (c : ℤ × ℤ).2 + 1 := h7.trans h4
      norm_cast at h9 h10
      omega

variable {ι : Type*} [Fintype ι] {T : ι → Fin 3 → EuclideanSpace ℝ (Fin 2)}

/-- **Equidissections of polyominoes are even** (S. Stein for odd area, I. Praton in general): if a
finite union of squares `[a, a + 1] × [b, b + 1]` with integers `a`, `b` is dissected into triangles
of equal area, then the number of triangles is even. -/
theorem IsEquidissection.even_card_of_polyomino {C : Finset (ℤ × ℤ)}
    (hT : IsEquidissection (⋃ c ∈ C, unitSquare c) T) : Even (Fintype.card ι) :=
  hT.even_card_of_isPolygonDissection (isPolygonDissection_unitSquares C) fun c =>
    isBalanced_squareVertices c

/-- **Monsky's theorem**: a square cannot be dissected into an odd number of triangles of equal
area. -/
theorem IsEquidissection.even_card_of_square
    (hT : IsEquidissection {x | ∀ i, x i ∈ Icc (0 : ℝ) 1} T) : Even (Fintype.card ι) := by
  refine even_card_of_polyomino (C := {(0, 0)}) (T := T) ?_
  have h : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      ⋃ c ∈ ({(0, 0)} : Finset (ℤ × ℤ)), unitSquare c := by
    ext x
    simp [unitSquare, Fin.forall_fin_two]
  rwa [← h]

end TopComb.Planar
