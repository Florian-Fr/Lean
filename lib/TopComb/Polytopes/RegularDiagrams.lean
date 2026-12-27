module

public import TopComb.Polytopes.NonregularSubdivision
public import TopComb.Polytopes.PolarPairing
public import TopComb.Polytopes.SchlegelCriteria

/-!
# A regular diagram that is not a Schlegel diagram

* `TopComb.GeometricPolyhedralComplex.not_isSchlegel_of_two_cells`: **a criterion for diagrams that
  are not Schlegel diagrams.** If two cells contain the points `u` and `v` of the relative interior,
  and each cell contains two points of the relative boundary, then the linear relations between
  these points can determine two different quotients `f v / f u` for a Schlegel function `f`.
* `TopComb.Polytopes.squareDiagram`: a subdivision of the square with the vertices `(0, 0)`,
  `(4, 0)`, `(4, 4)`, `(0, 4)` into two quadrilaterals and two triangles, with two further vertices
  `(1, 1)` and `(3, 2)` in the interior.
* `TopComb.Polytopes.isDiagram_squareDiagram`, `TopComb.Polytopes.isRegular_squareDiagram`,
  `TopComb.Polytopes.not_isSchlegel_squareDiagram`: **this complex is a `2`-diagram and a regular
  subdivision of the square, and it is not a Schlegel diagram.**
* `TopComb.Polytopes.not_isDiagram_faceComplex`: the complex of all faces of a polytope of positive
  dimension is not a diagram, although it is a regular subdivision.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Proposition 5.9 and Exercise 5.7.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Subdivisions

namespace TopComb

/-- An affine function maps a combination with the sum of the coefficients `1` to the combination
of the values. -/
theorem affineMap_combination {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E →ᵃ[ℝ] ℝ)
    {r s t : ℝ} (h : r + s + t = 1) (x y z : E) :
    ℓ (r • x + s • y + t • z) = r * ℓ x + s * ℓ y + t * ℓ z := by
  have h1 : ∀ x, ℓ x = ℓ.linear x + ℓ 0 := fun x => by
    have := ℓ.map_vadd 0 x
    simpa using this
  rw [h1, h1 x, h1 y, h1 z]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination (-ℓ 0) * h

/-- A convex set contains the convex combinations of three of its points. -/
theorem combination_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : r + s + t = 1)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) : r • x + s • y + t • z ∈ C := by
  have h3 := hC.sum_mem (t := Finset.univ) (w := ![r, s, t]) (z := ![x, y, z]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three] using h3
  · intro l _
    fin_cases l <;> assumption
  · simpa [Fin.sum_univ_three] using h
  · intro l _
    fin_cases l <;> assumption

namespace GeometricPolyhedralComplex

/-- **Two cells exclude Schlegel functions.** Let the cell `B` contain the points `u`, `v` and `a`,
`b`, and let the cell `T` contain `u`, `v` and `a'`, `b'`, where `u` lies in the relative interior
of the underlying set and `a`, `b`, `a'`, `b'` do not. A Schlegel function `f` is affine on each
cell and vanishes at `a`, `b`, `a'`, `b'`. If `v = r u + s a + t b = r' u + s' a' + t' b'`, then
`f v = r f u = r' f u`; for `r ≠ r'` this contradicts `f u < 0`. -/
theorem not_isSchlegel_of_two_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : GeometricPolyhedralComplex E} {B T : Set E} {u v a b a' b' : E}
    {r s t r' s' t' : ℝ} (hB : B ∈ Γ.cells) (hT : T ∈ Γ.cells) (huB : u ∈ B) (hvB : v ∈ B)
    (haB : a ∈ B) (hbB : b ∈ B) (huT : u ∈ T) (hvT : v ∈ T) (haT : a' ∈ T) (hbT : b' ∈ T)
    (hu : u ∈ intrinsicInterior ℝ (⋃₀ Γ.cells)) (ha : a ∉ intrinsicInterior ℝ (⋃₀ Γ.cells))
    (hb : b ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)) (ha' : a' ∉ intrinsicInterior ℝ (⋃₀ Γ.cells))
    (hb' : b' ∉ intrinsicInterior ℝ (⋃₀ Γ.cells)) (h1 : r + s + t = 1) (h1' : r' + s' + t' = 1)
    (hv : v = r • u + s • a + t • b) (hv' : v = r' • u + s' • a' + t' • b') (hr : r ≠ r') :
    ¬ Γ.IsSchlegel := by
  intro h
  obtain ⟨-, -, -, f, hf⟩ := isSchlegel_iff_exists_function.1 h
  have key : ∀ {C : Set E} {a b : E} {r s t : ℝ}, C ∈ Γ.cells → u ∈ C → v ∈ C → a ∈ C → b ∈ C →
      a ∉ intrinsicInterior ℝ (⋃₀ Γ.cells) → b ∉ intrinsicInterior ℝ (⋃₀ Γ.cells) →
      r + s + t = 1 → v = r • u + s • a + t • b → f v = r * f u := by
    intro C a b r s t hC huC hvC haC hbC ha hb h1 hv
    obtain ⟨ℓ, hℓ⟩ := hf.exists_affineMap C hC
    have e : ∀ x ∈ C, ℓ x = f x := fun x hx => (hℓ x ⟨C, hC, hx⟩).2.2 hx
    have e1 := affineMap_combination ℓ h1 u a b
    rw [← hv, e v hvC, e u huC, e a haC, e b hbC, (hf.eq_zero_iff a ⟨C, hC, haC⟩).2 ha,
      (hf.eq_zero_iff b ⟨C, hC, hbC⟩).2 hb] at e1
    linarith
  have h2 := key hB huB hvB haB hbB ha hb h1 hv
  have h3 := key hT huT hvT haT hbT ha' hb' h1' hv'
  have h4 : f u ≠ 0 := fun h0 => (hf.eq_zero_iff u ⟨B, hB, huB⟩).1 h0 hu
  exact hr (mul_right_cancel₀ h4 (h2.symm.trans h3))

end GeometricPolyhedralComplex

namespace Polytopes

/-- The complex of all faces of a polytope of positive dimension is not a diagram. -/
theorem not_isDiagram_faceComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (d : ℕ) :
    ¬ (faceComplex hP).IsDiagram d := by
  intro h
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have h1 : ⋃₀ (faceComplex hP).cells = P := sUnion_cells_faceComplex hP
  have h2 := h.affineDim_eq
  rw [h1] at h2
  exact h.sUnion_notMem (h2 ▸ hd) (h1.symm ▸ ⟨isFace_self P, hne⟩)

/-! ### The diagram -/

/-- The integer coordinates of the six points. -/
def squareCoords : Fin 6 → ℤ × ℤ := ![(0, 0), (4, 0), (4, 4), (0, 4), (1, 1), (3, 2)]

/-- The corners `(0, 0)`, `(4, 0)`, `(4, 4)`, `(0, 4)` of a square and the points `(1, 1)` and
`(3, 2)`. -/
noncomputable def squarePoint (i : Fin 6) : Plane :=
  !₂[((squareCoords i).1 : ℝ), ((squareCoords i).2 : ℝ)]

/-- The vertices of the two quadrilaterals and of the two triangles. -/
def squareCellVertices : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 4, 5}, {2, 3, 4, 5}, {0, 3, 4}, {1, 2, 5}]

/-- The value of an integral affine function at one of the six points. -/
private def value (s : ℤ × ℤ × ℤ) (i : Fin 6) : ℤ :=
  s.1 * (squareCoords i).1 + s.2.1 * (squareCoords i).2 + s.2.2

private theorem planeAffineMap_squarePoint (s : ℤ × ℤ × ℤ) (i : Fin 6) :
    planeAffineMap s.1 s.2.1 s.2.2 (squarePoint i) = (value s i : ℝ) := by
  rw [planeAffineMap_apply, value]
  push_cast
  rfl

/-- The heights `(4 - y) (x - 2 y + 1)` of the points `(x, y)`: the values at the six points are
`4, 20, 0, 0, 0, 0`. -/
noncomputable def squareHeight (x : Plane) : ℝ := (4 - x 1) * (x 0 - 2 * x 1 + 1)

private def heightValue (i : Fin 6) : ℤ :=
  (4 - (squareCoords i).2) * ((squareCoords i).1 - 2 * (squareCoords i).2 + 1)

private theorem squareHeight_squarePoint (i : Fin 6) :
    squareHeight (squarePoint i) = (heightValue i : ℝ) := by
  rw [squareHeight, heightValue]
  push_cast
  rfl

/-- **The square diagram**: the regular subdivision for the heights
`TopComb.Polytopes.squareHeight`. -/
noncomputable def squareDiagram : GeometricPolyhedralComplex Plane :=
  lowerComplex (isPolytope_liftedPolytope (finite_range squarePoint) squareHeight)

/-- **The square diagram is a regular subdivision.** -/
theorem isRegular_squareDiagram : squareDiagram.IsRegular :=
  GeometricPolyhedralComplex.isRegular_lowerComplex _

/-- The coefficients of the affine functions of the four cells. -/
private def support : Fin 4 → ℤ × ℤ × ℤ := ![(4, -8, 4), (0, 0, 0), (-3, -1, 4), (10, -5, -20)]

private theorem support_spec : ∀ j i, value (support j) i ≤ heightValue i ∧
    (value (support j) i = heightValue i ↔ i ∈ squareCellVertices j) := by
  decide +kernel

/-- The two quadrilaterals and the two triangles as subsets of the plane. -/
noncomputable def squareCell (j : Fin 4) : Set Plane :=
  convexHull ℝ (squarePoint '' (squareCellVertices j : Set (Fin 6)))

theorem squarePoint_mem {j : Fin 4} {i : Fin 6} (h : i ∈ squareCellVertices j) :
    squarePoint i ∈ squareCell j := subset_convexHull ℝ _ ⟨i, h, rfl⟩

/-- The two quadrilaterals and the two triangles are cells of the diagram. -/
theorem squareCell_mem (j : Fin 4) : squareCell j ∈ squareDiagram.cells := by
  have h1 : ∀ v ∈ range squarePoint, planeAffineMap (support j).1 (support j).2.1 (support j).2.2 v
      ≤ squareHeight v := by
    rintro _ ⟨i, rfl⟩
    rw [planeAffineMap_squarePoint, squareHeight_squarePoint]
    exact_mod_cast (support_spec j i).1
  refine (mem_cells_lowerComplex_iff _).2 ⟨?_, _, fun p hp => le_of_mem_liftedPolytope h1 hp, ?_⟩
  · refine Set.Nonempty.convexHull (Set.Nonempty.image _ (Finset.coe_nonempty.2 ?_))
    exact (by decide : ∀ j, (squareCellVertices j).Nonempty) j
  · rw [setOf_mem_liftedPolytope (finite_range _) h1, squareCell]
    refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [planeAffineMap_squarePoint, squareHeight_squarePoint]
      exact_mod_cast (support_spec j i).2.2 hi
    · rintro ⟨⟨i, rfl⟩, h⟩
      rw [planeAffineMap_squarePoint, squareHeight_squarePoint] at h
      exact ⟨i, (support_spec j i).2.1 (by exact_mod_cast h), rfl⟩

private theorem nonneg_of_mem_hull {T : Set (Fin 6)} (σ : ℤ × ℤ × ℤ)
    (h : ∀ i ∈ T, 0 ≤ value σ i) {x : Plane} (hx : x ∈ convexHull ℝ (squarePoint '' T)) :
    0 ≤ planeAffineMap σ.1 σ.2.1 σ.2.2 x := by
  have h1 : convexHull ℝ (squarePoint '' T) ⊆ planeAffineMap σ.1 σ.2.1 σ.2.2 ⁻¹' Ici 0 := by
    refine convexHull_min ?_ ((convex_Ici 0).affine_preimage _)
    rintro _ ⟨i, hi, rfl⟩
    rw [mem_preimage, planeAffineMap_squarePoint]
    exact Set.mem_Ici.2 (by exact_mod_cast h i hi)
  exact h1 hx

private theorem mem_squareCell (j : Fin 4) (i k l : Fin 6) (hi : i ∈ squareCellVertices j)
    (hk : k ∈ squareCellVertices j) (hl : l ∈ squareCellVertices j) {r s t : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : r + s + t = 1) {x : Plane}
    (h0 : r * (squareCoords i).1 + s * (squareCoords k).1 + t * (squareCoords l).1 = x 0)
    (h1 : r * (squareCoords i).2 + s * (squareCoords k).2 + t * (squareCoords l).2 = x 1) :
    x ∈ squareCell j := by
  have h2 : x = r • squarePoint i + s • squarePoint k + t • squarePoint l := by
    ext m
    fin_cases m
    · exact h0.symm
    · exact h1.symm
  rw [h2]
  exact combination_mem (convex_convexHull ℝ _) hr hs ht hsum (squarePoint_mem hi)
    (squarePoint_mem hk) (squarePoint_mem hl)

/-- The four cells cover the square. -/
private theorem exists_mem_squareCell {x : Plane} (h0 : 0 ≤ x 0) (h0' : x 0 ≤ 4) (h1 : 0 ≤ x 1)
    (h1' : x 1 ≤ 4) : ∃ j, x ∈ squareCell j := by
  have cL : x 0 ≤ x 1 → 3 * x 0 + x 1 ≤ 4 → ∃ j, x ∈ squareCell j := fun a b =>
    ⟨2, mem_squareCell 2 0 3 4 (by decide) (by decide) (by decide)
      (r := (4 - 3 * x 0 - x 1) / 4) (s := (x 1 - x 0) / 4) (t := x 0)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]) (by norm_num [squareCoords])⟩
  have cR : 8 ≤ 2 * x 0 + x 1 → 4 ≤ 2 * x 0 - x 1 → ∃ j, x ∈ squareCell j := fun a b =>
    ⟨3, mem_squareCell 3 1 2 5 (by decide) (by decide) (by decide)
      (r := (2 * x 0 - x 1 - 4) / 4) (s := (2 * x 0 + x 1 - 8) / 4) (t := 4 - x 0)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]; ring) (by norm_num [squareCoords]; ring)⟩
  have cB₁ : 3 * x 1 ≤ 2 * x 0 → 2 * x 0 + x 1 ≤ 8 → ∃ j, x ∈ squareCell j := fun a b =>
    ⟨0, mem_squareCell 0 0 1 5 (by decide) (by decide) (by decide)
      (r := (8 - x 1 - 2 * x 0) / 8) (s := (2 * x 0 - 3 * x 1) / 8) (t := x 1 / 2)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]; ring) (by norm_num [squareCoords])⟩
  have cB₂ : x 1 ≤ x 0 → 2 * x 0 ≤ 3 * x 1 → 2 * x 1 ≤ x 0 + 1 → ∃ j, x ∈ squareCell j :=
    fun a b c => ⟨0, mem_squareCell 0 0 5 4 (by decide) (by decide) (by decide)
      (r := 1 + x 0 - 2 * x 1) (s := x 0 - x 1) (t := 3 * x 1 - 2 * x 0)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]; ring) (by norm_num [squareCoords]; ring)⟩
  have cT₁ : 12 ≤ 2 * x 0 + 3 * x 1 → 2 * x 0 - x 1 ≤ 4 → ∃ j, x ∈ squareCell j := fun a b =>
    ⟨1, mem_squareCell 1 3 2 5 (by decide) (by decide) (by decide)
      (r := (4 + x 1 - 2 * x 0) / 8) (s := (2 * x 0 - 12 + 3 * x 1) / 8) (t := (4 - x 1) / 2)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]; ring) (by norm_num [squareCoords]; ring)⟩
  have cT₂ : 4 ≤ 3 * x 0 + x 1 → 2 * x 0 + 3 * x 1 ≤ 12 → x 0 + 1 ≤ 2 * x 1 →
      ∃ j, x ∈ squareCell j := fun a b c =>
    ⟨1, mem_squareCell 1 3 5 4 (by decide) (by decide) (by decide)
      (r := (2 * x 1 - x 0 - 1) / 7) (s := (3 * x 0 + x 1 - 4) / 7)
      (t := (12 - 2 * x 0 - 3 * x 1) / 7)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [squareCoords]; ring) (by norm_num [squareCoords]; ring)⟩
  rcases le_total (2 * x 1) (x 0 + 1) with a | a
  · rcases le_total (x 0) (x 1) with b | b
    · exact cL b (by linarith)
    · rcases le_total (2 * x 0) (3 * x 1) with c | c
      · exact cB₂ b c a
      · rcases le_total (2 * x 0 + x 1) 8 with e | e
        · exact cB₁ c e
        · exact cR e (by linarith)
  · rcases le_total (3 * x 0 + x 1) 4 with b | b
    · exact cL (by linarith) b
    · rcases le_total (2 * x 0 + 3 * x 1) 12 with c | c
      · exact cT₂ b c a
      · rcases le_total (2 * x 0 - x 1) 4 with e | e
        · exact cT₁ c e
        · exact cR (by linarith) e

/-- The underlying set of the square diagram. -/
theorem sUnion_cells_squareDiagram :
    ⋃₀ squareDiagram.cells = {x | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rw [squareDiagram, sUnion_cells_lowerComplex, fst_image_liftedPolytope, ← image_univ]
    intro x hx
    have e1 := nonneg_of_mem_hull (1, 0, 0) (fun i _ => by revert i; decide +kernel) hx
    have e2 := nonneg_of_mem_hull (-1, 0, 4) (fun i _ => by revert i; decide +kernel) hx
    have e3 := nonneg_of_mem_hull (0, 1, 0) (fun i _ => by revert i; decide +kernel) hx
    have e4 := nonneg_of_mem_hull (0, -1, 4) (fun i _ => by revert i; decide +kernel) hx
    simp only [planeAffineMap_apply] at e1 e2 e3 e4
    push_cast at e1 e2 e3 e4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨j, hj⟩ := exists_mem_squareCell hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    exact ⟨_, squareCell_mem j, hj⟩

private theorem squarePoint_mem_sUnion (i : Fin 6) : squarePoint i ∈ ⋃₀ squareDiagram.cells := by
  have h : ∃ j, i ∈ squareCellVertices j := by
    revert i
    decide
  exact ⟨_, squareCell_mem h.choose, squarePoint_mem h.choose_spec⟩

private theorem finite_cells : squareDiagram.cells.Finite := finite_cells_lowerComplex _

private theorem convex_sUnion : Convex ℝ (⋃₀ squareDiagram.cells) := isRegular_squareDiagram.convex

private theorem isOpen_square : IsOpen {x : Plane | 0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 4} := by
  have h : ∀ i, Continuous fun x : Plane => x i := fun i => by fun_prop
  exact (isOpen_lt continuous_const (h 0)).inter ((isOpen_lt (h 0) continuous_const).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt (h 1) continuous_const)))

/-- The relative interior of the square. -/
theorem mem_intrinsicInterior_square {x : Plane} :
    x ∈ intrinsicInterior ℝ (⋃₀ squareDiagram.cells) ↔
      0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 4 := by
  have hP := GeometricPolyhedralComplex.isPolytope_sUnion finite_cells convex_sUnion
  constructor
  · intro hx
    have hxQ := intrinsicInterior_subset hx
    have hxQ' := sUnion_cells_squareDiagram.subset hxQ
    -- a valid inequality that is an equality at `x` is an equality at all points
    have key : ∀ (a b c : ℝ), (∀ z ∈ ⋃₀ squareDiagram.cells, planeAffineMap a b c z ≤ 0) →
        planeAffineMap a b c x = 0 → ∀ i, planeAffineMap a b c (squarePoint i) = 0 := by
      intro a b c h h0 i
      have h1 := (mem_intrinsicInterior_iff hP hxQ).1 hx _ (isFace_setOf_affineMap_eq_zero _ h)
        ⟨hxQ, h0⟩
      exact (h1.symm.subset (squarePoint_mem_sUnion i)).2
    have hle : ∀ z ∈ ⋃₀ squareDiagram.cells, 0 ≤ z 0 ∧ z 0 ≤ 4 ∧ 0 ≤ z 1 ∧ z 1 ≤ 4 :=
      fun z hz => sUnion_cells_squareDiagram.subset hz
    refine ⟨hxQ'.1.lt_of_ne fun h => ?_, hxQ'.2.1.lt_of_ne fun h => ?_,
      hxQ'.2.2.1.lt_of_ne fun h => ?_, hxQ'.2.2.2.lt_of_ne fun h => ?_⟩
    · have := key (-1) 0 0 (fun z hz => by
        have := hle z hz
        rw [planeAffineMap_apply]
        linarith) (by rw [planeAffineMap_apply, ← h]; ring) 1
      norm_num [planeAffineMap_apply, squarePoint, squareCoords] at this
    · have := key 1 0 (-4) (fun z hz => by
        have := hle z hz
        rw [planeAffineMap_apply]
        linarith) (by rw [planeAffineMap_apply, h]; ring) 0
      norm_num [planeAffineMap_apply, squarePoint, squareCoords] at this
    · have := key 0 (-1) 0 (fun z hz => by
        have := hle z hz
        rw [planeAffineMap_apply]
        linarith) (by rw [planeAffineMap_apply, ← h]; ring) 2
      norm_num [planeAffineMap_apply, squarePoint, squareCoords] at this
    · have := key 0 1 (-4) (fun z hz => by
        have := hle z hz
        rw [planeAffineMap_apply]
        linarith) (by rw [planeAffineMap_apply, h]; ring) 0
      norm_num [planeAffineMap_apply, squarePoint, squareCoords] at this
  · intro hx
    refine interior_subset_intrinsicInterior (mem_interior.2
      ⟨{x : Plane | 0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 4}, fun z hz => ?_, isOpen_square, hx⟩)
    rw [sUnion_cells_squareDiagram]
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

/-- The coefficients of the edges of the square in the boundary of the four cells. -/
private def edge : Fin 4 → ℤ × ℤ × ℤ := ![(0, -1, 0), (0, 1, -4), (-1, 0, 0), (1, 0, -4)]

/-- Every cell meets the boundary of the square in an edge. -/
private theorem squareCell_inter (j : Fin 4) :
    squareCell j ∩ (⋃₀ squareDiagram.cells \ intrinsicInterior ℝ (⋃₀ squareDiagram.cells)) =
      {x ∈ ⋃₀ squareDiagram.cells |
        planeAffineMap (edge j).1 (edge j).2.1 (edge j).2.2 x = 0} := by
  ext x
  have hsub : x ∈ squareCell j → x ∈ ⋃₀ squareDiagram.cells := fun h => ⟨_, squareCell_mem j, h⟩
  have h1 : x ∈ squareCell j ∩ (⋃₀ squareDiagram.cells \
      intrinsicInterior ℝ (⋃₀ squareDiagram.cells)) ↔ x ∈ ⋃₀ squareDiagram.cells ∧
        x ∈ squareCell j ∧ (x 0 = 0 ∨ x 0 = 4 ∨ x 1 = 0 ∨ x 1 = 4) := by
    rw [mem_inter_iff, mem_sdiff, mem_intrinsicInterior_square]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h1, ?_⟩
      obtain ⟨e1, e2, e3, e4⟩ := sUnion_cells_squareDiagram.subset h2
      by_contra! h
      exact h3 ⟨e1.lt_of_ne h.1.symm, e2.lt_of_ne h.2.1, e3.lt_of_ne h.2.2.1.symm,
        e4.lt_of_ne h.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h1, fun ⟨e1, e2, e3, e4⟩ => ?_⟩
      rcases h3 with h | h | h | h <;> linarith
  rw [h1]
  refine and_congr_right fun hx => ?_
  obtain ⟨e1, e2, e3, e4⟩ := sUnion_cells_squareDiagram.subset hx
  fin_cases j
  · constructor
    · rintro ⟨h, h'⟩
      have i1 := nonneg_of_mem_hull (1, -1, 0) (by decide +kernel) h
      have i2 := nonneg_of_mem_hull (-2, -1, 8) (by decide +kernel) h
      have i3 := nonneg_of_mem_hull (1, -2, 1) (by decide +kernel) h
      simp only [planeAffineMap_apply] at i1 i2 i3
      push_cast at i1 i2 i3
      norm_num [edge, planeAffineMap_apply]
      rcases h' with h' | h' | h' | h' <;> linarith
    · intro h
      norm_num [edge, planeAffineMap_apply] at h
      exact ⟨mem_squareCell 0 0 1 5 (by decide) (by decide) (by decide)
        (r := (4 - x 0) / 4) (s := x 0 / 4) (t := 0) (by linarith) (by linarith) le_rfl (by ring)
        (by norm_num [squareCoords]) (by norm_num [squareCoords, h]), .inr (.inr (.inl h))⟩
  · constructor
    · rintro ⟨h, h'⟩
      have i1 := nonneg_of_mem_hull (3, 1, -4) (by decide +kernel) h
      have i2 := nonneg_of_mem_hull (-2, 1, 4) (by decide +kernel) h
      have i3 := nonneg_of_mem_hull (-1, 2, -1) (by decide +kernel) h
      simp only [planeAffineMap_apply] at i1 i2 i3
      push_cast at i1 i2 i3
      norm_num [edge, planeAffineMap_apply]
      rcases h' with h' | h' | h' | h' <;> linarith
    · intro h
      norm_num [edge, planeAffineMap_apply] at h
      have h' : x 1 = 4 := by linarith
      exact ⟨mem_squareCell 1 3 2 5 (by decide) (by decide) (by decide)
        (r := (4 - x 0) / 4) (s := x 0 / 4) (t := 0) (by linarith) (by linarith) le_rfl (by ring)
        (by norm_num [squareCoords]) (by norm_num [squareCoords, h']), .inr (.inr (.inr h'))⟩
  · constructor
    · rintro ⟨h, h'⟩
      have i1 := nonneg_of_mem_hull (-1, 1, 0) (by decide +kernel) h
      have i2 := nonneg_of_mem_hull (-3, -1, 4) (by decide +kernel) h
      simp only [planeAffineMap_apply] at i1 i2
      push_cast at i1 i2
      norm_num [edge, planeAffineMap_apply]
      rcases h' with h' | h' | h' | h' <;> linarith
    · intro h
      norm_num [edge, planeAffineMap_apply] at h
      exact ⟨mem_squareCell 2 0 3 4 (by decide) (by decide) (by decide)
        (r := (4 - x 1) / 4) (s := x 1 / 4) (t := 0) (by linarith) (by linarith) le_rfl (by ring)
        (by norm_num [squareCoords, h]) (by norm_num [squareCoords]), .inl h⟩
  · constructor
    · rintro ⟨h, h'⟩
      have i1 := nonneg_of_mem_hull (2, 1, -8) (by decide +kernel) h
      have i2 := nonneg_of_mem_hull (2, -1, -4) (by decide +kernel) h
      simp only [planeAffineMap_apply] at i1 i2
      push_cast at i1 i2
      norm_num [edge, planeAffineMap_apply]
      rcases h' with h' | h' | h' | h' <;> linarith
    · intro h
      norm_num [edge, planeAffineMap_apply] at h
      have h' : x 0 = 4 := by linarith
      exact ⟨mem_squareCell 3 1 2 5 (by decide) (by decide) (by decide)
        (r := (4 - x 1) / 4) (s := x 1 / 4) (t := 0) (by linarith) (by linarith) le_rfl (by ring)
        (by norm_num [squareCoords, h']) (by norm_num [squareCoords]), .inr (.inl h')⟩

/-- **The square diagram is a `2`-diagram.** -/
theorem isDiagram_squareDiagram : squareDiagram.IsDiagram 2 := by
  have hP := GeometricPolyhedralComplex.isPolytope_sUnion finite_cells convex_sUnion
  refine GeometricPolyhedralComplex.isDiagram_of_forall_exists finite_cells
    ⟨_, squareCell_mem 0⟩ convex_sUnion ?_ fun C hC => ?_
  · have h1 : (interior (⋃₀ squareDiagram.cells)).Nonempty := by
      refine ⟨squarePoint 4, mem_interior.2
        ⟨{x : Plane | 0 < x 0 ∧ x 0 < 4 ∧ 0 < x 1 ∧ x 1 < 4}, fun z hz => ?_, isOpen_square, ?_⟩⟩
      · rw [sUnion_cells_squareDiagram]
        exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
      · norm_num [squarePoint, squareCoords]
    rw [affineDim_eq_finrank h1]
    simp
  · obtain ⟨x, hx⟩ := (squareDiagram.nonempty hC).intrinsicInterior
      (GeometricPolyhedralComplex.convex_of_mem hC)
    have hxQ : x ∈ ⋃₀ squareDiagram.cells := ⟨C, hC, intrinsicInterior_subset hx⟩
    obtain ⟨e1, e2, e3, e4⟩ := sUnion_cells_squareDiagram.subset hxQ
    obtain ⟨j, hj⟩ := exists_mem_squareCell e1 e2 e3 e4
    refine ⟨_, squareCell_mem j, GeometricPolyhedralComplex.subset_of_mem_intrinsicInterior hC
      (squareCell_mem j) hx hj, ?_⟩
    rw [squareCell_inter]
    refine isFace_setOf_affineMap_eq_zero _ fun z hz => ?_
    obtain ⟨e1, e2, e3, e4⟩ := sUnion_cells_squareDiagram.subset hz
    fin_cases j <;> norm_num [edge, planeAffineMap_apply] <;> linarith

/-- **The square diagram is not a Schlegel diagram.** The points `(1, 1)` and `(3, 2)` lie in the
two quadrilaterals. A Schlegel function `f` would satisfy `f (3, 2) = 2 f (1, 1)` by the lower one
and `f (3, 2) = (2 / 3) f (1, 1)` by the upper one. -/
theorem not_isSchlegel_squareDiagram : ¬ squareDiagram.IsSchlegel := by
  refine GeometricPolyhedralComplex.not_isSchlegel_of_two_cells (squareCell_mem 0)
    (squareCell_mem 1) (u := squarePoint 4) (v := squarePoint 5) (a := squarePoint 0)
    (b := squarePoint 1) (a' := squarePoint 3) (b' := squarePoint 2) (r := 2) (s := -5 / 4)
    (t := 1 / 4) (r' := 2 / 3) (s' := -1 / 4) (t' := 7 / 12)
    (squarePoint_mem (by decide)) (squarePoint_mem (by decide)) (squarePoint_mem (by decide))
    (squarePoint_mem (by decide)) (squarePoint_mem (by decide)) (squarePoint_mem (by decide))
    (squarePoint_mem (by decide)) (squarePoint_mem (by decide)) ?_ ?_ ?_ ?_ ?_ (by norm_num)
    (by norm_num) ?_ ?_ (by norm_num)
  any_goals
    rw [mem_intrinsicInterior_square]
    norm_num [squarePoint, squareCoords]
  all_goals
    ext m
    fin_cases m <;> norm_num [squarePoint, squareCoords]

end Polytopes

end TopComb
