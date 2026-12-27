module

public import TopComb.Polytopes.RegularComplexes
public import TopComb.Subdivisions.ConvexPolygon

/-!
# A triangulation of a triangle that is not regular

* `TopComb.GeometricPolyhedralComplex.not_isRegular_of_cyclic`: **a criterion for complexes that are
  not regular.** Let `x₁ x₂ x₃` and `y₁ y₂ y₃` be the vertices of two homothetic triangles, and let
  the complex have cells that contain `x₁, x₂, y₁` but not `y₂`, and `x₂, x₃, y₂` but not `y₃`, and
  `x₃, x₁, y₃` but not `y₁`. Then the complex is not regular, since heights would satisfy a cyclic
  chain of strict inequalities.
* `TopComb.Polytopes.twistedTriangulation`: a triangulation of the triangle with the vertices
  `(0, 0)`, `(4, 0)`, `(0, 4)` by seven triangles, with three further vertices `(1, 2)`, `(1, 1)`,
  `(2, 1)` in the interior.
* `TopComb.Polytopes.not_isRegular_twistedTriangulation`: **this triangulation is not regular.**
* `TopComb.Subdivisions.exists_isTriangulation_not_isRegular`: hence a configuration of six points
  in the plane has a triangulation that is not regular.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Subdivisions

namespace TopComb.GeometricPolyhedralComplex

/-- **A cyclic chain of inequalities excludes regularity.** The hypotheses `h₁` and `h₂` say that
the triangles `x₁ x₂ x₃` and `y₁ y₂ y₃` are homothetic. If the function `f` defines the subdivision,
then `f x₂ + c * f y₁ < f x₁ + c * f y₂` by the first cell, and similarly for the other cells; the
sum of the three inequalities is impossible. -/
theorem not_isRegular_of_cyclic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : GeometricPolyhedralComplex E} {x₁ x₂ x₃ y₁ y₂ y₃ : E} {c : ℝ}
    (hc : 0 < c) (h₁ : x₂ - x₁ = c • (y₂ - y₁)) (h₂ : x₃ - x₂ = c • (y₃ - y₂))
    {P₁ P₂ P₃ : Set E} (hP₁ : P₁ ∈ Γ.cells) (hP₂ : P₂ ∈ Γ.cells) (hP₃ : P₃ ∈ Γ.cells)
    (h11 : x₁ ∈ P₁) (h12 : x₂ ∈ P₁) (h13 : y₁ ∈ P₁) (h14 : y₂ ∉ P₁)
    (h21 : x₂ ∈ P₂) (h22 : x₃ ∈ P₂) (h23 : y₂ ∈ P₂) (h24 : y₃ ∉ P₂)
    (h31 : x₃ ∈ P₃) (h32 : x₁ ∈ P₃) (h33 : y₃ ∈ P₃) (h34 : y₁ ∉ P₃) : ¬ Γ.IsRegular := by
  intro h
  obtain ⟨f, hf⟩ := (isRegular_iff_exists_function h.finite h.convex).1 h
  have h₃ : x₁ - x₃ = c • (y₁ - y₃) := by
    have h4 : x₁ - x₃ = -((x₂ - x₁) + (x₃ - x₂)) := by abel
    rw [h4, h₁, h₂, ← smul_add, ← smul_neg]
    congr 1
    abel
  have key : ∀ {P : Set E} {x x' y y' : E}, P ∈ Γ.cells → x' - x = c • (y' - y) → x ∈ P → x' ∈ P →
      y ∈ P → y' ∉ P → y' ∈ ⋃₀ Γ.cells → f x' + c * f y < f x + c * f y' := by
    intro P x x' y y' hP hrel hx hx' hy hy' hyΓ
    obtain ⟨ℓ, hℓ⟩ := hf P hP
    have e1 := (hℓ x ⟨P, hP, hx⟩).2.2 hx
    have e2 := (hℓ x' ⟨P, hP, hx'⟩).2.2 hx'
    have e3 := (hℓ y ⟨P, hP, hy⟩).2.2 hy
    have e4 : ℓ y' < f y' := (hℓ y' hyΓ).1.lt_of_ne fun h => hy' ((hℓ y' hyΓ).2.1 h)
    have e5 : ℓ x' - ℓ x = c * (ℓ y' - ℓ y) := by
      have h1 := ℓ.linear_apply_vsub x' x
      have h2 := ℓ.linear_apply_vsub y' y
      simp only [vsub_eq_sub] at h1 h2
      rw [← h1, ← h2, hrel, map_smul, smul_eq_mul]
    have e6 := mul_lt_mul_of_pos_left e4 hc
    rw [e1, e2, e3] at e5
    linarith
  have i1 := key hP₁ h₁ h11 h12 h13 h14 ⟨_, hP₂, h23⟩
  have i2 := key hP₂ h₂ h21 h22 h23 h24 ⟨_, hP₃, h33⟩
  have i3 := key hP₃ h₃ h31 h32 h33 h34 ⟨_, hP₁, h13⟩
  linarith

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

/-! ### Triangles in the plane -/

/-- Three points of the plane with a nonzero orientation span a triangle. -/
theorem affineIndependent_of_orient_ne_zero {p : Fin 3 → Plane}
    (h : orient (p 0) (p 1) (p 2) ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw'
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw'
  have h0 := congrArg (fun z : Plane => z 0) hw'
  have h1 := congrArg (fun z : Plane => z 1) hw'
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at h0 h1 hw
  rw [orient_apply] at h
  have e2 : w 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : w 2 * _ = 0)).resolve_right h
    linear_combination (p 1 0 - p 0 0) * h1 - (p 1 1 - p 0 1) * h0 -
      ((p 1 0 - p 0 0) * p 0 1 - (p 1 1 - p 0 1) * p 0 0) * hw
  have e1 : w 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : w 1 * _ = 0)).resolve_right h
    linear_combination (p 2 1 - p 0 1) * h0 - (p 2 0 - p 0 0) * h1 -
      ((p 2 1 - p 0 1) * p 0 0 - (p 2 0 - p 0 0) * p 0 1) * hw
  have e0 : w 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The affine function `x ↦ a x₀ + b x₁ + c` on the plane. -/
noncomputable def planeAffineMap (a b c : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  (a • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap +
    b • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap).toAffineMap + AffineMap.const ℝ Plane c

@[simp] theorem planeAffineMap_apply (a b c : ℝ) (x : Plane) :
    planeAffineMap a b c x = a * x 0 + b * x 1 + c := rfl

/-! ### The triangulation -/

/-- The integer coordinates of the six points. -/
def twistedCoords : Fin 6 → ℤ × ℤ := ![(0, 0), (4, 0), (0, 4), (1, 2), (1, 1), (2, 1)]

/-- The six points `(0, 0)`, `(4, 0)`, `(0, 4)` and `(1, 2)`, `(1, 1)`, `(2, 1)` of the plane. -/
noncomputable def twistedPoint (i : Fin 6) : Plane :=
  !₂[((twistedCoords i).1 : ℝ), ((twistedCoords i).2 : ℝ)]

/-- The vertices of the seven triangles. -/
def twistedTriangle : Fin 7 → Finset (Fin 6) :=
  ![{3, 4, 5}, {0, 1, 4}, {1, 4, 5}, {1, 2, 5}, {2, 3, 5}, {0, 2, 3}, {0, 3, 4}]

/-- The coefficients of affine functions that separate the triangles. -/
private def separator : Fin 7 → Fin 7 → ℤ × ℤ × ℤ :=
  ![![(0, 0, 0), (1, 3, -4), (0, 1, -1), (-3, -2, 8), (-1, -1, 3), (2, -1, 0), (1, 0, -1)],
    ![(0, -1, 1), (0, 0, 0), (-1, -3, 4), (-1, -2, 4), (-1, -3, 5), (2, -1, 0), (1, -1, 0)],
    ![(0, -1, 1), (1, 3, -4), (0, 0, 0), (-1, -2, 4), (-1, -3, 5), (2, -1, 0), (1, 0, -1)],
    ![(1, 1, -3), (1, 3, -4), (1, 2, -4), (0, 0, 0), (3, 2, -8), (2, 1, -4), (3, 2, -7)],
    ![(1, 1, -3), (1, 3, -4), (0, 1, -1), (-3, -2, 8), (0, 0, 0), (2, 1, -4), (3, 2, -7)],
    ![(-1, 0, 1), (-1, 1, 0), (-2, 1, 1), (-3, -2, 8), (-2, -1, 4), (0, 0, 0), (-2, 1, 0)],
    ![(-1, 0, 1), (-1, 1, 0), (-2, 1, 1), (-3, -2, 8), (-1, -1, 3), (2, -1, 0), (0, 0, 0)]]

/-- The value of an integral affine function at one of the six points. -/
private def value (s : ℤ × ℤ × ℤ) (i : Fin 6) : ℤ :=
  s.1 * (twistedCoords i).1 + s.2.1 * (twistedCoords i).2 + s.2.2

private theorem planeAffineMap_twistedPoint (s : ℤ × ℤ × ℤ) (i : Fin 6) :
    planeAffineMap s.1 s.2.1 s.2.2 (twistedPoint i) = (value s i : ℝ) := by
  rw [planeAffineMap_apply, value]
  push_cast
  rfl

private theorem separator_spec : ∀ s t, s ≠ t →
    (∀ i ∈ twistedTriangle s, 0 ≤ value (separator s t) i) ∧
    (∀ i ∈ twistedTriangle t, value (separator s t) i ≤ 0) ∧
    ∀ i ∈ twistedTriangle s, value (separator s t) i = 0 → i ∈ twistedTriangle t := by
  decide +kernel

/-- The seven triangles as subsets of the plane. -/
noncomputable def twistedCell (s : Fin 7) : Set Plane :=
  convexHull ℝ (twistedPoint '' (twistedTriangle s : Set (Fin 6)))

private theorem isPolytope_twistedCell (s : Fin 7) : IsPolytope (twistedCell s) := by
  classical
  refine ⟨(twistedTriangle s).image twistedPoint, ?_⟩
  rw [Finset.coe_image, twistedCell]

private theorem isFace_twistedCell_inter (s t : Fin 7) :
    IsFace (twistedCell s) (twistedCell s ∩ twistedCell t) := by
  rcases eq_or_ne s t with rfl | hst
  · rw [inter_self]
    exact isFace_self _
  · obtain ⟨h0, h1, h2⟩ := separator_spec s t hst
    set σ := separator s t
    have h := convexHull_inter_of_separated
      (S := twistedPoint '' (twistedTriangle s : Set (Fin 6)))
      (T := twistedPoint '' (twistedTriangle t : Set (Fin 6)))
      ((Finset.finite_toSet _).image _) (planeAffineMap σ.1 σ.2.1 σ.2.2) ?_ ?_ ?_
    · rw [twistedCell, twistedCell, h.1]
      exact h.2
    · rintro _ ⟨i, hi, rfl⟩
      rw [planeAffineMap_twistedPoint]
      exact_mod_cast h0 i hi
    · rintro _ ⟨i, hi, rfl⟩
      rw [planeAffineMap_twistedPoint]
      exact_mod_cast h1 i hi
    · rintro _ ⟨i, hi, rfl⟩ h
      rw [planeAffineMap_twistedPoint] at h
      exact ⟨i, h2 i hi (by exact_mod_cast h), rfl⟩

/-- **The twisted triangulation** of the triangle with the vertices `(0, 0)`, `(4, 0)`, `(0, 4)`:
the seven triangles with all their edges and vertices. -/
noncomputable def twistedTriangulation : GeometricPolyhedralComplex Plane :=
  .generated (range twistedCell) (by rintro _ ⟨s, rfl⟩; exact isPolytope_twistedCell s)
    (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact isFace_twistedCell_inter s t)

theorem finite_cells_twistedTriangulation : twistedTriangulation.cells.Finite :=
  GeometricPolyhedralComplex.finite_cells_generated (finite_range _)

private theorem twistedCell_nonempty (s : Fin 7) : (twistedCell s).Nonempty := by
  refine Set.Nonempty.convexHull (Set.Nonempty.image _ (Finset.coe_nonempty.2 ?_))
  revert s
  decide

theorem twistedCell_mem (s : Fin 7) : twistedCell s ∈ twistedTriangulation.cells :=
  GeometricPolyhedralComplex.mem_cells_generated_of_mem ⟨s, rfl⟩ (twistedCell_nonempty s)

theorem twistedPoint_mem {s : Fin 7} {i : Fin 6} (h : i ∈ twistedTriangle s) :
    twistedPoint i ∈ twistedCell s :=
  subset_convexHull ℝ _ ⟨i, h, rfl⟩

private theorem mem_twistedCell {s : Fin 7} (i j k : Fin 6) (h : twistedTriangle s = {i, j, k})
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w = 1) {x : Plane}
    (h0 : u * (twistedCoords i).1 + v * (twistedCoords j).1 + w * (twistedCoords k).1 = x 0)
    (h1 : u * (twistedCoords i).2 + v * (twistedCoords j).2 + w * (twistedCoords k).2 = x 1) :
    x ∈ twistedCell s := by
  have h2 : x = u • twistedPoint i + v • twistedPoint j + w • twistedPoint k := by
    ext l
    fin_cases l
    · exact h0.symm
    · exact h1.symm
  rw [h2, twistedCell, h]
  have h3 := (convex_convexHull ℝ (twistedPoint '' (({i, j, k} : Finset (Fin 6)) :
    Set (Fin 6)))).sum_mem (t := Finset.univ) (w := ![u, v, w])
    (z := ![twistedPoint i, twistedPoint j, twistedPoint k]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three] using h3
  · intro l _
    fin_cases l
    · exact hu
    · exact hv
    · exact hw
  · simpa [Fin.sum_univ_three] using hsum
  · intro l _
    fin_cases l
    · exact subset_convexHull ℝ _ ⟨i, by simp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨j, by simp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨k, by simp, rfl⟩

/-- The seven triangles cover the large triangle. -/
private theorem exists_mem_twistedCell {x : Plane} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1)
    (h2 : x 0 + x 1 ≤ 4) : ∃ s, x ∈ twistedCell s := by
  have c0 : 1 ≤ x 0 → 1 ≤ x 1 → x 0 + x 1 ≤ 3 → ∃ s, x ∈ twistedCell s := fun a b c =>
    ⟨0, mem_twistedCell 3 4 5 rfl (u := x 1 - 1) (v := 3 - x 0 - x 1) (w := x 0 - 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]; ring) (by norm_num [twistedCoords]; ring)⟩
  have c1 : x 1 ≤ x 0 → x 0 + 3 * x 1 ≤ 4 → ∃ s, x ∈ twistedCell s := fun a b =>
    ⟨1, mem_twistedCell 0 1 4 rfl (u := (4 - x 0 - 3 * x 1) / 4) (v := (x 0 - x 1) / 4) (w := x 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]) (by norm_num [twistedCoords])⟩
  have c2 : x 1 ≤ 1 → 4 ≤ x 0 + 3 * x 1 → x 0 + 2 * x 1 ≤ 4 → ∃ s, x ∈ twistedCell s :=
    fun a b c => ⟨2, mem_twistedCell 1 4 5 rfl (u := 1 - x 1) (v := 4 - x 0 - 2 * x 1)
      (w := x 0 + 3 * x 1 - 4) (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]; ring) (by norm_num [twistedCoords]; ring)⟩
  have c3 : 8 ≤ 3 * x 0 + 2 * x 1 → 4 ≤ x 0 + 2 * x 1 → ∃ s, x ∈ twistedCell s := fun a b =>
    ⟨3, mem_twistedCell 1 2 5 rfl (u := (3 * x 0 + 2 * x 1 - 8) / 4)
      (v := (x 0 + 2 * x 1 - 4) / 4) (w := 4 - x 0 - x 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]; ring) (by norm_num [twistedCoords]; ring)⟩
  have c4 : 3 ≤ x 0 + x 1 → 3 * x 0 + 2 * x 1 ≤ 8 → 4 ≤ 2 * x 0 + x 1 → ∃ s, x ∈ twistedCell s :=
    fun a b c => ⟨4, mem_twistedCell 2 3 5 rfl (u := x 0 + x 1 - 3) (v := 8 - 3 * x 0 - 2 * x 1)
      (w := 2 * x 0 + x 1 - 4) (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]; ring) (by norm_num [twistedCoords]; ring)⟩
  have c5 : 2 * x 0 ≤ x 1 → 2 * x 0 + x 1 ≤ 4 → ∃ s, x ∈ twistedCell s := fun a b =>
    ⟨5, mem_twistedCell 0 2 3 rfl (u := (4 - 2 * x 0 - x 1) / 4) (v := (x 1 - 2 * x 0) / 4)
      (w := x 0) (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]) (by norm_num [twistedCoords]; ring)⟩
  have c6 : x 0 ≤ 1 → x 0 ≤ x 1 → x 1 ≤ 2 * x 0 → ∃ s, x ∈ twistedCell s := fun a b c =>
    ⟨6, mem_twistedCell 0 3 4 rfl (u := 1 - x 0) (v := x 1 - x 0) (w := 2 * x 0 - x 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by norm_num [twistedCoords]; ring) (by norm_num [twistedCoords]; ring)⟩
  rcases le_total (x 0 + x 1) 3 with a | a
  · rcases le_total (x 1) 1 with b | b
    · rcases le_total 4 (x 0 + 3 * x 1) with c | c
      · exact c2 b c (by linarith)
      · rcases le_total (x 1) (x 0) with d | d
        · exact c1 d c
        · rcases le_total (x 1) (2 * x 0) with e | e
          · exact c6 (by linarith) d e
          · exact c5 e (by linarith)
    · rcases le_total 1 (x 0) with c | c
      · exact c0 c b a
      · rcases le_total (x 1) (2 * x 0) with e | e
        · exact c6 c (by linarith) e
        · exact c5 e (by linarith)
  · rcases le_total 8 (3 * x 0 + 2 * x 1) with b | b
    · rcases le_total 4 (x 0 + 2 * x 1) with c | c
      · exact c3 b c
      · rcases le_total 4 (x 0 + 3 * x 1) with d | d
        · exact c2 (by linarith) d c
        · exact c1 (by linarith) d
    · rcases le_total 4 (2 * x 0 + x 1) with c | c
      · exact c4 a b c
      · rcases le_total (x 1) (2 * x 0) with e | e
        · exact c6 (by linarith) (by linarith) e
        · exact c5 e c

private theorem le_of_mem_twistedHull {T : Finset (Fin 6)} (σ : ℤ × ℤ × ℤ)
    (h : ∀ i ∈ T, 0 ≤ value σ i) {x : Plane}
    (hx : x ∈ convexHull ℝ (twistedPoint '' (T : Set (Fin 6)))) :
    0 ≤ planeAffineMap σ.1 σ.2.1 σ.2.2 x := by
  have h1 : convexHull ℝ (twistedPoint '' (T : Set (Fin 6))) ⊆
      planeAffineMap σ.1 σ.2.1 σ.2.2 ⁻¹' Ici 0 := by
    refine convexHull_min ?_ ((convex_Ici 0).affine_preimage _)
    rintro _ ⟨i, hi, rfl⟩
    rw [mem_preimage, planeAffineMap_twistedPoint]
    exact Set.mem_Ici.2 (by exact_mod_cast h i hi)
  exact h1 hx

/-- **The twisted triangulation subdivides the triangle** with the vertices `(0, 0)`, `(4, 0)`,
`(0, 4)`. -/
theorem sUnion_cells_twistedTriangulation :
    ⋃₀ twistedTriangulation.cells =
      convexHull ℝ {twistedPoint 0, twistedPoint 1, twistedPoint 2} := by
  have h3 : ({twistedPoint 0, twistedPoint 1, twistedPoint 2} : Set Plane) =
      twistedPoint '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
    simp [image_insert_eq]
  rw [h3, twistedTriangulation, GeometricPolyhedralComplex.sUnion_cells_generated]
  have hle : ∀ x ∈ convexHull ℝ (twistedPoint '' (univ : Set (Fin 6))),
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 4 := by
    intro x hx
    rw [← Finset.coe_univ] at hx
    have e1 := le_of_mem_twistedHull (1, 0, 0) (by decide +kernel) hx
    have e2 := le_of_mem_twistedHull (0, 1, 0) (by decide +kernel) hx
    have e3 := le_of_mem_twistedHull (-1, -1, 4) (by decide +kernel) hx
    simp only [planeAffineMap_apply] at e1 e2 e3
    push_cast at e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith⟩
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro x ⟨_, ⟨s, rfl⟩, hx⟩
    obtain ⟨e1, e2, e3⟩ := hle x (convexHull_mono (image_mono (subset_univ _)) hx)
    have h4 : x = ((4 - x 0 - x 1) / 4) • twistedPoint 0 + (x 0 / 4) • twistedPoint 1 +
        (x 1 / 4) • twistedPoint 2 := by
      ext l
      fin_cases l
      · simp [twistedPoint, twistedCoords]
      · simp [twistedPoint, twistedCoords]
    rw [← h3, h4]
    have hc := convex_convexHull ℝ ({twistedPoint 0, twistedPoint 1, twistedPoint 2} : Set Plane)
    have h5 := hc.sum_mem (t := Finset.univ) (w := ![(4 - x 0 - x 1) / 4, x 0 / 4, x 1 / 4])
      (z := ![twistedPoint 0, twistedPoint 1, twistedPoint 2]) ?_ ?_ ?_
    · simpa [Fin.sum_univ_three] using h5
    · intro l _
      fin_cases l
      · exact div_nonneg (by linarith) (by norm_num)
      · exact div_nonneg e1 (by norm_num)
      · exact div_nonneg e2 (by norm_num)
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      ring
    · intro l _
      fin_cases l <;> exact subset_convexHull ℝ _ (by simp)
  · obtain ⟨e1, e2, e3⟩ := hle x (convexHull_mono (image_mono (subset_univ _)) hx)
    obtain ⟨s, hs⟩ := exists_mem_twistedCell e1 e2 e3
    exact ⟨_, ⟨s, rfl⟩, hs⟩

/-- The cells of the twisted triangulation are simplices. -/
theorem isSimplex_of_mem_twistedTriangulation {P : Set Plane}
    (hP : P ∈ twistedTriangulation.cells) : IsSimplex P := by
  classical
  obtain ⟨-, _, ⟨s, rfl⟩, hF⟩ := GeometricPolyhedralComplex.mem_cells_generated.1 hP
  refine IsSimplex.of_isFace ?_ hF
  obtain ⟨i, j, k, hs, hD⟩ : ∃ i j k, twistedTriangle s = {i, j, k} ∧
      ((twistedCoords j).1 - (twistedCoords i).1) * ((twistedCoords k).2 - (twistedCoords i).2) -
      ((twistedCoords j).2 - (twistedCoords i).2) * ((twistedCoords k).1 - (twistedCoords i).1) ≠
        0 := by
    clear hF
    revert s
    decide +kernel
  have h := affineIndependent_of_orient_ne_zero
    (p := ![twistedPoint i, twistedPoint j, twistedPoint k]) (by
      change orient (twistedPoint i) (twistedPoint j) (twistedPoint k) ≠ 0
      rw [orient_apply]
      change ((twistedCoords j).1 - (twistedCoords i).1 : ℝ) *
        ((twistedCoords k).2 - (twistedCoords i).2) - ((twistedCoords j).2 - (twistedCoords i).2) *
          ((twistedCoords k).1 - (twistedCoords i).1) ≠ 0
      exact_mod_cast hD)
  refine isSimplex_iff_exists.2 ⟨{twistedPoint i, twistedPoint j, twistedPoint k}, ?_, ?_⟩
  · have h1 := h.range
    have h2 : range ![twistedPoint i, twistedPoint j, twistedPoint k] =
        (({twistedPoint i, twistedPoint j, twistedPoint k} : Finset Plane) : Set Plane) := by
      rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
      simp
    rwa [h2] at h1
  · rw [twistedCell, hs]
    simp [image_insert_eq]

/-- The points of the configuration are the vertices of the twisted triangulation. -/
theorem vertices_twistedTriangulation : twistedTriangulation.vertices = range twistedPoint := by
  classical
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨-, _, ⟨s, rfl⟩, hF⟩ := GeometricPolyhedralComplex.mem_cells_generated.1
      (GeometricPolyhedralComplex.mem_vertices_iff.1 hx)
    exact image_subset_range _ _ (extremePoints_convexHull_subset
      ((isFace_singleton_iff (isPolytope_twistedCell s)).1 hF))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨s, σ, h0, h1⟩ : ∃ (s : Fin 7) (σ : ℤ × ℤ × ℤ),
        (∀ j ∈ twistedTriangle s, 0 ≤ value σ j) ∧
        ∀ j, j ∈ ({i} : Finset (Fin 6)) ↔ j ∈ twistedTriangle s ∧ value σ j = 0 := by
      refine ⟨![1, 1, 3, 0, 0, 0] i, ![(1, 1, 0), (-1, -1, 4), (0, -1, 4), (0, -1, 2), (1, 1, -2),
        (-1, 0, 2)] i, ?_⟩
      revert i
      decide +kernel
    have h2 : IsCellFace twistedPoint (twistedTriangle s) {i} := by
      refine ⟨planeAffineMap σ.1 σ.2.1 σ.2.2, fun j hj => ?_, fun j => (h1 j).trans ?_⟩
      · rw [planeAffineMap_twistedPoint]
        exact_mod_cast h0 j hj
      · rw [planeAffineMap_twistedPoint, Int.cast_eq_zero]
    have h3 := h2.isFace_convexHull
    rw [Finset.coe_singleton, image_singleton, convexHull_singleton] at h3
    exact GeometricPolyhedralComplex.mem_vertices_iff.2
      (GeometricPolyhedralComplex.mem_cells_generated.2 ⟨singleton_nonempty _, _, ⟨s, rfl⟩, h3⟩)

/-- **The twisted triangulation is not regular.** -/
theorem not_isRegular_twistedTriangulation : ¬ twistedTriangulation.IsRegular := by
  have hnot : ∀ (s : Fin 7) (i : Fin 6) (σ : ℤ × ℤ × ℤ), (∀ j ∈ twistedTriangle s, 0 ≤ value σ j) →
      value σ i < 0 → twistedPoint i ∉ twistedCell s := by
    intro s i σ h hi hmem
    have h1 := le_of_mem_twistedHull σ h hmem
    rw [planeAffineMap_twistedPoint] at h1
    have h2 : 0 ≤ value σ i := by exact_mod_cast h1
    omega
  have hrel : ∀ i j k l : Fin 6,
      (twistedCoords i).1 - (twistedCoords j).1 = 4 * ((twistedCoords k).1 - (twistedCoords l).1) →
      (twistedCoords i).2 - (twistedCoords j).2 = 4 * ((twistedCoords k).2 - (twistedCoords l).2) →
      twistedPoint i - twistedPoint j = (4 : ℝ) • (twistedPoint k - twistedPoint l) := by
    intro i j k l h0 h1
    ext m
    fin_cases m
    · change ((twistedCoords i).1 - (twistedCoords j).1 : ℝ) =
        4 * ((twistedCoords k).1 - (twistedCoords l).1)
      exact_mod_cast h0
    · change ((twistedCoords i).2 - (twistedCoords j).2 : ℝ) =
        4 * ((twistedCoords k).2 - (twistedCoords l).2)
      exact_mod_cast h1
  exact GeometricPolyhedralComplex.not_isRegular_of_cyclic (c := 4) (by norm_num)
    (hrel 1 0 5 4 (by decide +kernel) (by decide +kernel))
    (hrel 2 1 3 5 (by decide +kernel) (by decide +kernel))
    (twistedCell_mem 1) (twistedCell_mem 3) (twistedCell_mem 5)
    (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide))
    (hnot 1 5 (-1, -3, 4) (by decide +kernel) (by decide +kernel))
    (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide))
    (hnot 3 3 (3, 2, -8) (by decide +kernel) (by decide +kernel))
    (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide)) (twistedPoint_mem (by decide))
    (hnot 5 4 (-2, 1, 0) (by decide +kernel) (by decide +kernel))

end TopComb.Polytopes

namespace TopComb.Subdivisions

/-- **A point configuration with a triangulation that is not regular**: the vertices of two
homothetic triangles in the plane. -/
theorem exists_isTriangulation_not_isRegular :
    ∃ S : Subdivision twistedPoint, S.IsTriangulation ∧ ¬ S.IsRegular := by
  have hs : convexHull ℝ (range twistedPoint) ⊆ ⋃₀ twistedTriangulation.cells := by
    refine convexHull_min ?_ ?_
    · rw [← vertices_twistedTriangulation]
      exact GeometricPolyhedralComplex.vertices_subset_sUnion
    · rw [sUnion_cells_twistedTriangulation]
      exact convex_convexHull ℝ _
  have hinj : Function.Injective twistedPoint := by
    intro i j h
    have h0 : ((twistedCoords i).1 : ℝ) = (twistedCoords j).1 := congrArg (fun z : Plane => z 0) h
    have h1 : ((twistedCoords i).2 : ℝ) = (twistedCoords j).2 := congrArg (fun z : Plane => z 1) h
    have h2 : twistedCoords i = twistedCoords j :=
      Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
    clear h h0 h1
    revert i j
    decide +kernel
  refine ⟨Subdivision.ofComplex _ _ vertices_twistedTriangulation.subset hs,
    (Subdivision.isTriangulation_ofComplex_iff hinj vertices_twistedTriangulation.symm.subset).2
      fun _ hP => isSimplex_of_mem_twistedTriangulation hP, ?_⟩
  rw [Subdivision.isRegular_iff_toComplex, Subdivision.toComplex_ofComplex]
  exact not_isRegular_twistedTriangulation

end TopComb.Subdivisions
