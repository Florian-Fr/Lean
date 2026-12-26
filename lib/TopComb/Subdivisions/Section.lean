module

public import TopComb.Subdivisions.Regular

/-!
# The coordinates of a triangulation

Let `T` be a triangulation of a point configuration `a : ι → E`. Every point `x` of the convex hull
of the configuration has exactly one representation as a convex combination of the points of a cell.
The weights of this representation are the coordinates of `x` with respect to `T`.

* `Subdivision.coords T x`: these coordinates, a point of `ι → ℝ`; `isRep_coords`,
  `exists_mem_cells_coords`, `coords_eq` characterize them.
* `continuousOn_coords`: they are continuous on the convex hull. In other words `coords T` is a
  continuous section, over the convex hull, of the linear map of the standard simplex onto it; its
  image is the subcomplex of the simplex given by `T`.
* `lowerHull_le_coords`, `le_regularSubdivision_iff_coords`: the function that interpolates the
  heights linearly on the cells of `T` is at least the lower hull, and they agree if and only if `T`
  refines the regular subdivision.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset
open Set (range)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ι → E} {w h : ι → ℝ} {x : E} {C : Finset ι}

namespace Subdivision

open scoped Classical in
/-- The coordinates of a point with respect to a triangulation: the weights of the representation by
the points of a cell. Outside of the convex hull of the configuration they are `0`. -/
noncomputable def coords (S : Subdivision a) (x : E) : ι → ℝ :=
  if h : ∃ w, IsRep a w x ∧ ∃ C ∈ S.cells, ∀ i, w i ≠ 0 → i ∈ C then h.choose else 0

variable (S : Subdivision a) {T : Subdivision a}

private theorem coords_spec (hx : x ∈ convexHull ℝ (range a)) :
    IsRep a (S.coords x) x ∧ ∃ C ∈ S.cells, ∀ i, S.coords x i ≠ 0 → i ∈ C := by
  have h : ∃ w, IsRep a w x ∧ ∃ C ∈ S.cells, ∀ i, w i ≠ 0 → i ∈ C := by
    obtain ⟨C, hC, w, hw, hwC⟩ := S.exists_isRep hx
    exact ⟨w, hw, C, hC, hwC⟩
  rw [coords, dite_eq_left h]
  exact h.choose_spec

theorem isRep_coords (hx : x ∈ convexHull ℝ (range a)) : IsRep a (S.coords x) x :=
  (S.coords_spec hx).1

theorem exists_mem_cells_coords (hx : x ∈ convexHull ℝ (range a)) :
    ∃ C ∈ S.cells, ∀ i, S.coords x i ≠ 0 → i ∈ C :=
  (S.coords_spec hx).2

variable {S} [FiniteDimensional ℝ E]

theorem coords_eq (hT : T.IsTriangulation) (hC : C ∈ T.cells) (hw : IsRep a w x)
    (hwC : ∀ i, w i ≠ 0 → i ∈ C) : T.coords x = w := by
  have hx := mem_convexHull_range_iff.2 ⟨w, hw⟩
  obtain ⟨D, hD, hxD⟩ := T.exists_mem_cells_coords hx
  exact hT.isRep_unique hD hC (T.isRep_coords hx) hxD hw hwC

/-- **The coordinates of a triangulation are continuous on the convex hull of the configuration.**
-/
theorem continuousOn_coords (hT : T.IsTriangulation) :
    ContinuousOn T.coords (convexHull ℝ (range a)) := by
  -- the image of the coordinates is compact, and the inverse map is the restriction of a linear map
  let π : (ι → ℝ) → E := fun w => ∑ i, w i • a i
  have hπ : Continuous π := by fun_prop
  let Z : Set (ι → ℝ) := {w | IsRep a w (π w)} ∩ ⋃ C ∈ T.cells, {w | ∀ i, i ∉ C → w i = 0}
  have hZ : IsCompact Z := by
    refine isCompact_Icc.of_isClosed_subset (IsClosed.inter ?_ ?_) fun _ hw => hw.1.mem_Icc
    · exact (isClosed_isRep a).preimage (f := fun w => (π w, w)) (by fun_prop)
    · refine (Set.toFinite T.cells).isClosed_biUnion fun C _ => ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨π '' (Z ∩ K), ((hZ.inter_right hK).image hπ).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hxK, hx⟩
    have hr := T.isRep_coords hx
    obtain ⟨C, hC, hxC⟩ := T.exists_mem_cells_coords hx
    refine ⟨⟨T.coords x, ⟨⟨?_, ?_⟩, hxK⟩, hr.sum_smul⟩, hx⟩
    · have : π (T.coords x) = x := hr.sum_smul
      rwa [Set.mem_ofPred_eq, this]
    · exact Set.mem_iUnion₂.2 ⟨C, hC, fun i hi => not_not.1 (mt (hxC i) hi)⟩
  · rintro ⟨⟨w, ⟨⟨hw, hwZ⟩, hwK⟩, rfl⟩, hx⟩
    obtain ⟨C, hC, hwC⟩ := Set.mem_iUnion₂.1 hwZ
    refine ⟨?_, hx⟩
    rw [Set.mem_preimage, coords_eq hT hC hw fun i hi => not_not.1 fun h => hi (hwC i h)]
    exact hwK

omit [FiniteDimensional ℝ E] in
theorem lowerHull_le_coords (S : Subdivision a) (h : ι → ℝ) (hx : x ∈ convexHull ℝ (range a)) :
    lowerHull a h x ≤ ∑ i, S.coords x i * h i :=
  lowerHull_le (S.isRep_coords hx)

/-- A triangulation refines the regular subdivision for the heights `h` if and only if the linear
interpolation of the heights on its cells is the lower hull. -/
theorem le_regularSubdivision_iff_coords (hT : T.IsTriangulation) :
    T ≤ regularSubdivision a h ↔
      ∀ x ∈ convexHull ℝ (range a), ∑ i, T.coords x i * h i = lowerHull a h x := by
  rw [le_regularSubdivision_iff]
  constructor
  · intro H x hx
    obtain ⟨C, hC, hxC⟩ := T.exists_mem_cells_coords hx
    exact H C hC x _ (T.isRep_coords hx) hxC
  · intro H C hC x w hw hwC
    rw [← coords_eq hT hC hw hwC, H x (mem_convexHull_range_iff.2 ⟨w, hw⟩)]

end Subdivision

end TopComb.Subdivisions
