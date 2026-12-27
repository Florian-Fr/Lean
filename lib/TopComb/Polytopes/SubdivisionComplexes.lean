module

public import TopComb.Polytopes.ComplexFacePosets
public import TopComb.Polytopes.ProjectiveEquivalence
public import TopComb.Polytopes.SimplexFaces
public import TopComb.Subdivisions.Regular

/-!
# Subdivisions of point configurations as polyhedral complexes

A subdivision `S : TopComb.Subdivisions.Subdivision a` of a finite point configuration `a : ι → E`
is given by its cells, which are sets of labels. This file translates between such subdivisions and
polyhedral complexes that subdivide a polytope.

* `TopComb.Subdivisions.Subdivision.toComplex`: **the convex hulls of the cells form a polyhedral
  complex** with the underlying set `conv (range a)`
  (`TopComb.Subdivisions.Subdivision.sUnion_cells_toComplex`). The poset of its cells is the poset
  of the cells of `S` (`TopComb.Subdivisions.Subdivision.cellsOrderIso`).
* `TopComb.Subdivisions.Subdivision.ofComplex`: a complex with the underlying set `conv (range a)`
  whose vertices are points of the configuration gives a subdivision of `a`: the cell of a polytope
  `P` consists of all labels `i` with `a i ∈ P`. Then
  `TopComb.Subdivisions.Subdivision.toComplex_ofComplex` recovers the complex.
* `TopComb.Subdivisions.exists_toComplex_eq`: **every finite polyhedral complex with a convex
  underlying set comes from a subdivision of the family of its vertices.**
* `TopComb.Subdivisions.Subdivision.isTriangulation_ofComplex_iff`: triangulations correspond to
  complexes of simplices.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.1.
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ι → E}
  {C D : Finset ι}

/-! ### Faces of cells -/

/-- The points of the convex hull of a cell at which a nonnegative affine function vanishes are the
points of the convex hull of the labels at which it vanishes. -/
theorem sep_convexHull_image (ℓ : E →ᵃ[ℝ] ℝ) (h : ∀ i ∈ C, 0 ≤ ℓ (a i)) {F : Finset ι}
    (hF : ∀ i, i ∈ F ↔ i ∈ C ∧ ℓ (a i) = 0) :
    {x ∈ convexHull ℝ (a '' (C : Set ι)) | ℓ x = 0} = convexHull ℝ (a '' (F : Set ι)) := by
  ext x
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨w, hw, hwC⟩ := mem_convexHull_image_iff.1 hx
    refine mem_convexHull_image_iff.2 ⟨w, hw, fun i hi => (hF i).2 ⟨hwC i hi, ?_⟩⟩
    rw [hw.affineMap_eq ℓ] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      by_cases hj : w j = 0
      · rw [hj, zero_mul]
      · exact mul_nonneg (hw.nonneg j) (h j (hwC j hj))).1 h0 i (Finset.mem_univ i)
    exact (mul_eq_zero.1 h1).resolve_left hi
  · intro hx
    obtain ⟨w, hw, hwF⟩ := mem_convexHull_image_iff.1 hx
    refine ⟨mem_convexHull_image_iff.2 ⟨w, hw, fun i hi => ((hF i).1 (hwF i hi)).1⟩, ?_⟩
    rw [hw.affineMap_eq ℓ]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    · rw [((hF i).1 (hwF i hi)).2, mul_zero]

variable [FiniteDimensional ℝ E]

/-- The convex hull of a face of a cell is a face of the convex hull of the cell. -/
theorem IsCellFace.isFace_convexHull {F : Finset ι} (h : IsCellFace a C F) :
    IsFace (convexHull ℝ (a '' (C : Set ι))) (convexHull ℝ (a '' (F : Set ι))) := by
  obtain ⟨ℓ, h0, hF⟩ := h
  rw [← sep_convexHull_image ℓ h0 hF]
  have h1 : ∀ x ∈ convexHull ℝ (a '' (C : Set ι)), 0 ≤ ℓ x :=
    convexHull_min (t := ℓ ⁻¹' Ici 0) (by rintro _ ⟨i, hi, rfl⟩; exact h0 i hi)
      ((convex_Ici (0 : ℝ)).affine_preimage ℓ)
  simpa using isFace_setOf_affineMap_eq_zero (-ℓ) fun x hx => neg_nonpos.2 (h1 x hx)

/-- **The nonempty faces of the convex hull of a cell are the convex hulls of its nonempty faces.**
-/
theorem isFace_convexHull_image_iff {K : Set E} (hne : K.Nonempty) :
    IsFace (convexHull ℝ (a '' (C : Set ι))) K ↔
      ∃ F : Finset ι, IsCellFace a C F ∧ F.Nonempty ∧ K = convexHull ℝ (a '' (F : Set ι)) := by
  classical
  constructor
  · intro hK
    obtain ⟨g, hg, rfl⟩ := exists_affineMap_of_isFace hK
    have h0 : ∀ i ∈ C, 0 ≤ (-g) (a i) := fun i hi =>
      neg_nonneg.2 (hg _ (subset_convexHull ℝ _ (mem_image_of_mem a hi)))
    have hF : ∀ i, i ∈ C.filter (fun i => (-g) (a i) = 0) ↔ i ∈ C ∧ (-g) (a i) = 0 := fun i =>
      Finset.mem_filter
    have h1 := sep_convexHull_image (-g) h0 hF
    simp only [FunLike.coe_neg, Pi.neg_apply, neg_eq_zero] at h1
    refine ⟨_, ⟨-g, h0, hF⟩, ?_, ?_⟩
    · rw [h1, convexHull_nonempty_iff, image_nonempty, Finset.coe_nonempty] at hne
      simpa using hne
    · simpa using h1
  · rintro ⟨F, hF, -, rfl⟩
    exact hF.isFace_convexHull

namespace Subdivision

variable {S : Subdivision a}

/-- If the convex hull of a cell is contained in the convex hull of another cell, then the cell is
contained in the other cell. -/
theorem convexHull_subset_convexHull_iff (hC : C ∈ S.cells) (hD : D ∈ S.cells) :
    convexHull ℝ (a '' (C : Set ι)) ⊆ convexHull ℝ (a '' (D : Set ι)) ↔ C ⊆ D := by
  refine ⟨fun h => ?_, fun h => convexHull_mono (image_mono (Finset.coe_subset.2 h))⟩
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
  obtain ⟨w', hw', hwD⟩ := mem_convexHull_image_iff.1
    (h (mem_convexHull_image_iff.2 ⟨w, hw, fun i hi => (hwC i).1 hi⟩))
  exact subset_of_isRep hC hD hw hwC hw' hwD

/-- Every point of the convex hull of a cell lies in the relative interior of the convex hull of a
face of the cell. -/
theorem exists_mem_intrinsicInterior (hC : C ∈ S.cells) {x : E}
    (hx : x ∈ convexHull ℝ (a '' (C : Set ι))) :
    ∃ F ∈ S.cells, IsCellFace a C F ∧
      x ∈ intrinsicInterior ℝ (convexHull ℝ (a '' (F : Set ι))) := by
  obtain ⟨F, w, hF, hw, hwF⟩ := exists_carrier hx
  obtain ⟨i, hi⟩ := hw.exists_ne_zero
  exact ⟨F, S.mem_of_isCellFace hC hF ⟨i, (hwF i).1 hi⟩, hF,
    mem_intrinsicInterior_convexHull_iff.2 ⟨w, hw, hwF⟩⟩

/-- **The polyhedral complex of a subdivision**: the convex hulls of the cells. -/
def toComplex (S : Subdivision a) : GeometricPolyhedralComplex E where
  cells := (fun C : Finset ι => convexHull ℝ (a '' (C : Set ι))) '' S.cells
  nonempty := by
    rintro _ ⟨C, hC, rfl⟩
    exact ((S.nonempty hC).to_set.image a).convexHull
  isPolytope := by
    rintro _ ⟨C, -, rfl⟩
    exact isPolytope_convexHull_image a C
  mem_of_isFace := by
    rintro _ K ⟨C, hC, rfl⟩ hK hne
    obtain ⟨F, hF, hFne, rfl⟩ := (isFace_convexHull_image_iff hne).1 hK
    exact ⟨F, S.mem_of_isCellFace hC hF hFne, rfl⟩
  isFace_inter := by
    rintro _ _ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
    have hP := isPolytope_convexHull_image a C
    refine hP.isFace_iff_convex_and_isExtreme.2
      ⟨(convex_convexHull ℝ _).inter (convex_convexHull ℝ _), inter_subset_left, ?_⟩
    rintro x hx y hy z ⟨hzC, hzD⟩ hz
    -- the cell that contains `z` in its relative interior is a face of both cells
    obtain ⟨F, hF, hFC, hzF⟩ := exists_mem_intrinsicInterior hC hzC
    obtain ⟨w, hw, hwF⟩ := mem_intrinsicInterior_convexHull_iff.1 hzF
    obtain ⟨w', hw', hwD⟩ := mem_convexHull_image_iff.1 hzD
    have hFD := (isCellFace_of_isRep hF hD hw hwF hw' hwD).subset
    have h := (hP.isFace_iff_convex_and_isExtreme.1 hFC.isFace_convexHull).2.2 hx hy
      (intrinsicInterior_subset hzF) hz
    exact ⟨hx, convexHull_mono (image_mono (Finset.coe_subset.2 hFD)) h⟩

theorem mem_cells_toComplex {P : Set E} :
    P ∈ S.toComplex.cells ↔ ∃ C ∈ S.cells, convexHull ℝ (a '' (C : Set ι)) = P := Iff.rfl

theorem convexHull_mem_toComplex (hC : C ∈ S.cells) :
    convexHull ℝ (a '' (C : Set ι)) ∈ S.toComplex.cells := ⟨C, hC, rfl⟩

theorem finite_cells_toComplex (S : Subdivision a) : S.toComplex.cells.Finite :=
  (Set.toFinite S.cells).image _

/-- **The underlying set of the complex of a subdivision** is the convex hull of the configuration.
-/
theorem sUnion_cells_toComplex (S : Subdivision a) :
    ⋃₀ S.toComplex.cells = convexHull ℝ (range a) := by
  refine (sUnion_subset ?_).antisymm fun x hx => ?_
  · rintro _ ⟨C, -, rfl⟩
    exact convexHull_mono (image_subset_range a _)
  · obtain ⟨C, hC, hx⟩ := S.exists_mem hx
    exact ⟨_, ⟨C, hC, rfl⟩, hx⟩

/-- **The poset of cells of a subdivision is the poset of cells of its complex.** -/
noncomputable def cellsOrderIso (S : Subdivision a) : S.cells ≃o S.toComplex.cells where
  toEquiv := Equiv.ofBijective
    (fun C => ⟨convexHull ℝ (a '' (C.1 : Set ι)), convexHull_mem_toComplex C.2⟩)
    ⟨fun C D h => Subtype.ext (((convexHull_subset_convexHull_iff C.2 D.2).1
        (congrArg Subtype.val h).subset).antisymm ((convexHull_subset_convexHull_iff D.2 C.2).1
          (congrArg Subtype.val h).symm.subset)),
      fun ⟨_, C, hC, h⟩ => ⟨⟨C, hC⟩, Subtype.ext h⟩⟩
  map_rel_iff' {C D} := convexHull_subset_convexHull_iff C.2 D.2

@[simp] theorem coe_cellsOrderIso (S : Subdivision a) (C : S.cells) :
    (S.cellsOrderIso C).1 = convexHull ℝ (a '' (C.1 : Set ι)) := rfl

/-- A refinement of subdivisions gives a subdivision of complexes. -/
theorem isSubdivision_toComplex {T : Subdivision a} (h : S ≤ T) :
    GeometricPolyhedralComplex.IsSubdivision S.toComplex T.toComplex := by
  refine ⟨S.sUnion_cells_toComplex.trans T.sUnion_cells_toComplex.symm, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨D, hD, hCD⟩ := h C hC
  exact ⟨_, ⟨D, hD, rfl⟩, convexHull_mono (image_mono (Finset.coe_subset.2 hCD))⟩

/-- The vertices of the complex of a subdivision are points of the configuration. -/
theorem vertices_toComplex_subset (S : Subdivision a) : S.toComplex.vertices ⊆ range a := by
  refine iUnion₂_subset ?_
  rintro _ ⟨C, -, rfl⟩
  exact extremePoints_convexHull_subset.trans (image_subset_range a _)

/-- The cells of the complex of a triangulation are simplices. -/
theorem IsTriangulation.isSimplex (h : S.IsTriangulation) {P : Set E}
    (hP : P ∈ S.toComplex.cells) : IsSimplex P := by
  classical
  obtain ⟨C, hC, rfl⟩ := hP
  refine isSimplex_iff_exists.2 ⟨C.image a, ?_, by rw [Finset.coe_image]⟩
  have := (h C hC).range
  rwa [show range (fun i : C => a i) = (C.image a : Finset E) by
    rw [Finset.coe_image, image_eq_range]; rfl] at this

/-! ### The subdivision of a complex -/

open scoped Classical in
/-- The labels of the points in a polytope. -/
noncomputable def labelsIn (a : ι → E) (P : Set E) : Finset ι := Finset.univ.filter fun i => a i ∈ P

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp] theorem mem_labelsIn {P : Set E} {i : ι} : i ∈ labelsIn a P ↔ a i ∈ P := by
  simp [labelsIn]

variable {Γ : GeometricPolyhedralComplex E}

/-- If the vertices of a complex are points of the configuration, then every cell is the convex hull
of the points of the configuration that it contains. -/
theorem convexHull_labelsIn (hv : Γ.vertices ⊆ range a) {P : Set E} (hP : P ∈ Γ.cells) :
    convexHull ℝ (a '' (labelsIn a P : Set ι)) = P := by
  refine (convexHull_min ?_ (Γ.isPolytope hP).convex).antisymm ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact mem_labelsIn.1 hi
  · conv_lhs => rw [← GeometricPolyhedralComplex.convexHull_vertices_inter hP]
    refine convexHull_mono ?_
    rintro x ⟨hx, hxP⟩
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨i, mem_labelsIn.2 hxP, rfl⟩

/-- **The subdivision of a point configuration given by a polyhedral complex** whose vertices are
points of the configuration and which covers the convex hull of the configuration. -/
noncomputable def ofComplex (Γ : GeometricPolyhedralComplex E) (a : ι → E)
    (hv : Γ.vertices ⊆ range a) (hs : convexHull ℝ (range a) ⊆ ⋃₀ Γ.cells) : Subdivision a where
  cells := labelsIn a '' Γ.cells
  nonempty := by
    rintro _ ⟨P, hP, rfl⟩
    have := Γ.nonempty hP
    rwa [← convexHull_labelsIn hv hP, convexHull_nonempty_iff, image_nonempty,
      Finset.coe_nonempty] at this
  mem_of_isCellFace := by
    rintro _ F ⟨P, hP, rfl⟩ hF hne
    have h1 := hF.isFace_convexHull
    rw [convexHull_labelsIn hv hP] at h1
    refine ⟨_, Γ.mem_of_isFace hP h1 ((hne.to_set.image a).convexHull), ?_⟩
    obtain ⟨ℓ, h0, hF⟩ := hF
    rw [← sep_convexHull_image ℓ h0 hF, convexHull_labelsIn hv hP]
    ext i
    rw [mem_labelsIn, hF, mem_labelsIn]
    rfl
  exists_mem hx := by
    obtain ⟨P, hP, hxP⟩ := hs hx
    exact ⟨_, ⟨P, hP, rfl⟩, (convexHull_labelsIn hv hP).symm ▸ hxP⟩
  disjoint := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ hne
    rw [convexHull_labelsIn hv hP, convexHull_labelsIn hv hQ]
    refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [GeometricPolyhedralComplex.eq_of_mem_intrinsicInterior hP hQ hx hx']

variable {hv : Γ.vertices ⊆ range a} {hs : convexHull ℝ (range a) ⊆ ⋃₀ Γ.cells}

theorem mem_cells_ofComplex : C ∈ (ofComplex Γ a hv hs).cells ↔ ∃ P ∈ Γ.cells, labelsIn a P = C :=
  Iff.rfl

/-- **The complex of the subdivision given by a complex is the complex itself.** -/
theorem toComplex_ofComplex : (ofComplex Γ a hv hs).toComplex = Γ := by
  ext P
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    change convexHull ℝ (a '' (labelsIn a Q : Set ι)) ∈ _
    rwa [convexHull_labelsIn hv hQ]
  · exact fun hP => ⟨_, ⟨P, hP, rfl⟩, convexHull_labelsIn hv hP⟩

/-- If the points of the configuration are the vertices of the complex, each with one label, then
the subdivision is a triangulation if and only if all cells of the complex are simplices. -/
theorem isTriangulation_ofComplex_iff (ha : Function.Injective a) (hv' : range a ⊆ Γ.vertices) :
    (ofComplex Γ a hv hs).IsTriangulation ↔ ∀ P ∈ Γ.cells, IsSimplex P := by
  refine ⟨fun h P hP => h.isSimplex (P := P) ?_, ?_⟩
  · rwa [toComplex_ofComplex]
  rintro h _ ⟨P, hP, rfl⟩
  have hmem : ∀ i : labelsIn a P, a i ∈ P.extremePoints ℝ := fun i => by
    rw [← GeometricPolyhedralComplex.vertices_inter hP]
    exact ⟨hv' (mem_range_self _), mem_labelsIn.1 i.2⟩
  exact (h P hP).2.comp_embedding ⟨fun i : labelsIn a P => (⟨a i, hmem i⟩ : P.extremePoints ℝ),
    fun i j hij => Subtype.ext (ha (congrArg Subtype.val hij))⟩

end Subdivision

/-- **Every finite polyhedral complex with a convex underlying set comes from a subdivision of the
family of its vertices.** -/
theorem exists_toComplex_eq {Γ : GeometricPolyhedralComplex E} [Fintype Γ.vertices]
    (hconv : Convex ℝ (⋃₀ Γ.cells)) :
    ∃ S : Subdivision (fun v : Γ.vertices => (v : E)), S.toComplex = Γ := by
  have h : range (fun v : Γ.vertices => (v : E)) = Γ.vertices := Subtype.range_coe
  exact ⟨.ofComplex Γ _ h.symm.subset
    (h.symm ▸ (GeometricPolyhedralComplex.convexHull_vertices hconv).subset),
    Subdivision.toComplex_ofComplex⟩

end TopComb.Subdivisions
