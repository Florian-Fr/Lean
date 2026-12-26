module

public import TopComb.Subdivisions.Representation

/-!
# Polyhedral subdivisions of a point configuration

A **polyhedral subdivision** of a finite point configuration `a : ι → E` is a set of nonempty sets
of labels, the cells, such that

* every nonempty face of a cell is a cell,
* the convex hulls of the cells cover the convex hull of the configuration,
* the relative interiors of the convex hulls of two different cells are disjoint.

Cells are sets of labels and not sets of points: a point of the configuration may lie in the convex
hull of a cell without belonging to the cell.

* `Subdivision a`: the subdivisions, ordered by refinement: `S ≤ T` if every cell of `S` is
  contained in a cell of `T`.
* `Subdivision.isCellFace_of_subset`: a cell that is contained in a cell is a face of it.
* `Subdivision.subset_of_isRep`: if a point of the relative interior of a cell `C` lies in the
  convex hull of a cell `D`, then `C ⊆ D`.
* `Subdivision.IsTriangulation`: the points of every cell are affinely independent.
* `Subdivision.IsTriangulation.isMin`: triangulations are minimal.
* `Subdivision.IsTriangulation.isRep_unique`: with respect to a triangulation every point has
  exactly one representation by the points of a cell.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open Finset
open Set (range mem_image_of_mem)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polyhedral subdivision of the point configuration `a`. -/
@[ext]
structure Subdivision (a : ι → E) where
  /-- The cells of the subdivision, as sets of labels. -/
  cells : Set (Finset ι)
  nonempty {C : Finset ι} : C ∈ cells → C.Nonempty
  mem_of_isCellFace {C F : Finset ι} : C ∈ cells → IsCellFace a C F → F.Nonempty → F ∈ cells
  exists_mem {x : E} : x ∈ convexHull ℝ (range a) →
    ∃ C ∈ cells, x ∈ convexHull ℝ (a '' (C : Set ι))
  disjoint {C D : Finset ι} : C ∈ cells → D ∈ cells → C ≠ D →
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (a '' (C : Set ι))))
      (intrinsicInterior ℝ (convexHull ℝ (a '' (D : Set ι))))

variable {a : ι → E} {w w' : ι → ℝ} {x : E} {C D F : Finset ι}

namespace Subdivision

/-- Every point of the convex hull of the configuration has a representation by points of a cell. -/
theorem exists_isRep (S : Subdivision a) (hx : x ∈ convexHull ℝ (range a)) :
    ∃ C ∈ S.cells, ∃ w, IsRep a w x ∧ ∀ i, w i ≠ 0 → i ∈ C := by
  obtain ⟨C, hC, hxC⟩ := S.exists_mem hx
  exact ⟨C, hC, mem_convexHull_image_iff.1 hxC⟩

variable [FiniteDimensional ℝ E] {S T U : Subdivision a}

theorem eq_of_pos (hC : C ∈ S.cells) (hD : D ∈ S.cells) (hw : IsRep a w x)
    (hwC : ∀ i, w i ≠ 0 ↔ i ∈ C) (hw' : IsRep a w' x) (hwD : ∀ i, w' i ≠ 0 ↔ i ∈ D) : C = D := by
  by_contra h
  exact Set.disjoint_left.1 (S.disjoint hC hD h)
    (mem_intrinsicInterior_convexHull_iff.2 ⟨w, hw, hwC⟩)
    (mem_intrinsicInterior_convexHull_iff.2 ⟨w', hw', hwD⟩)

/-- If a point of the relative interior of a cell `C` lies in the convex hull of a cell `D`, then
`C` is a face of `D`. -/
theorem isCellFace_of_isRep (hC : C ∈ S.cells) (hD : D ∈ S.cells) (hw : IsRep a w x)
    (hwC : ∀ i, w i ≠ 0 ↔ i ∈ C) (hw' : IsRep a w' x) (hwD : ∀ i, w' i ≠ 0 → i ∈ D) :
    IsCellFace a D C := by
  obtain ⟨F, v, hF, hv, hvF⟩ := exists_carrier (mem_convexHull_image_iff.2 ⟨w', hw', hwD⟩)
  have hne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hv.exists_ne_zero
    exact ⟨i, (hvF i).1 hi⟩
  rwa [eq_of_pos hC (S.mem_of_isCellFace hD hF hne) hw hwC hv hvF]

theorem subset_of_isRep (hC : C ∈ S.cells) (hD : D ∈ S.cells) (hw : IsRep a w x)
    (hwC : ∀ i, w i ≠ 0 ↔ i ∈ C) (hw' : IsRep a w' x) (hwD : ∀ i, w' i ≠ 0 → i ∈ D) : C ⊆ D :=
  (isCellFace_of_isRep hC hD hw hwC hw' hwD).subset

/-- A cell that is contained in another cell is a face of it. -/
theorem isCellFace_of_subset (hC : C ∈ S.cells) (hD : D ∈ S.cells) (h : C ⊆ D) :
    IsCellFace a D C := by
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
  exact isCellFace_of_isRep hC hD hw hwC hw fun i hi => h ((hwC i).1 hi)

omit [FiniteDimensional ℝ E] in
theorem exists_maximal (hC : C ∈ S.cells) : ∃ D, C ⊆ D ∧ Maximal (· ∈ S.cells) D :=
  (Set.toFinite S.cells).exists_le_maximal hC

private theorem cells_subset (h : ∀ C ∈ S.cells, ∃ D ∈ T.cells, C ⊆ D)
    (h' : ∀ C ∈ T.cells, ∃ D ∈ S.cells, C ⊆ D) : S.cells ⊆ T.cells := by
  intro C hC
  obtain ⟨D, hCD, hD⟩ := exists_maximal hC
  obtain ⟨D₁, hD₁, h₁⟩ := h D hD.prop
  obtain ⟨D₂, hD₂, h₂⟩ := h' D₁ hD₁
  have : D₁ = D := (h₂.trans (hD.le_of_ge hD₂ (h₁.trans h₂))).antisymm h₁
  subst this
  exact T.mem_of_isCellFace hD₁ (isCellFace_of_subset hC hD.prop hCD) (S.nonempty hC)

/-- The refinement order: `S ≤ T` if every cell of `S` is contained in a cell of `T`. -/
instance : PartialOrder (Subdivision a) where
  le S T := ∀ C ∈ S.cells, ∃ D ∈ T.cells, C ⊆ D
  le_refl _ C hC := ⟨C, hC, subset_rfl⟩
  le_trans _ _ _ h h' C hC := by
    obtain ⟨D, hD, hCD⟩ := h C hC
    obtain ⟨F, hF, hDF⟩ := h' D hD
    exact ⟨F, hF, hCD.trans hDF⟩
  le_antisymm S T h h' := by
    exact Subdivision.ext ((cells_subset h h').antisymm (cells_subset h' h))

theorem le_iff : S ≤ T ↔ ∀ C ∈ S.cells, ∃ D ∈ T.cells, C ⊆ D := Iff.rfl

instance : Finite (Subdivision a) :=
  Finite.of_injective Subdivision.cells fun _ _ => Subdivision.ext

/-! ### Triangulations -/

omit [FiniteDimensional ℝ E] in
/-- A triangulation is a subdivision in which the points of every cell are affinely independent. -/
def IsTriangulation (S : Subdivision a) : Prop :=
  ∀ C ∈ S.cells, AffineIndependent ℝ fun i : C => a i

end Subdivision

/-- Two representations of a point by affinely independent points agree. -/
theorem IsRep.eq_of_affineIndependent {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ι → V} {x : V}
    (hC : AffineIndependent ℝ fun i : C => a i) (hw : IsRep a w x) (hwC : ∀ i, w i ≠ 0 → i ∈ C)
    (hw' : IsRep a w' x) (hwC' : ∀ i, w' i ≠ 0 → i ∈ C) : w = w' := by
  have h0 : ∀ i ∉ C, w i = 0 := fun i hi => not_not.1 (mt (hwC i) hi)
  have h0' : ∀ i ∉ C, w' i = 0 := fun i hi => not_not.1 (mt (hwC' i) hi)
  have := affineIndependent_iff.1 hC univ (fun i => w i - w' i)
    ((sum_attach_cell (fun i => w i - w' i) fun i hi => by simp [h0 i hi, h0' i hi]).trans
      (by simp [hw.sum_eq, hw'.sum_eq]))
    ((sum_attach_cell (fun i => (w i - w' i) • a i) fun i hi => by simp [h0 i hi, h0' i hi]).trans
      (by simp [sub_smul, hw.sum_smul, hw'.sum_smul]))
  ext i
  by_cases hi : i ∈ C
  · exact sub_eq_zero.1 (this ⟨i, hi⟩ (mem_univ _))
  · rw [h0 i hi, h0' i hi]

omit [Fintype ι] in
/-- Every subset of an affinely independent set of points is a face. -/
theorem isCellFace_of_affineIndependent
    (hC : AffineIndependent ℝ fun i : C => a i) (h : F ⊆ C) : IsCellFace a C F := by
  classical
  have hinj : Function.Injective fun i : C => a i := hC.injective
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hC.range
  let b : AffineBasis t ℝ E := ⟨fun p => p, ht, by rw [Subtype.range_coe]; exact hspan⟩
  have hbt (i : C) : a i ∈ t := hst ⟨i, rfl⟩
  have hb (i j : C) : b.coord ⟨a i, hbt i⟩ (a j) = if i = j then 1 else 0 := by
    have := b.coord_apply ⟨a i, hbt i⟩ ⟨a j, hbt j⟩
    rw [show b ⟨a j, hbt j⟩ = a j from rfl] at this
    simpa [hinj.eq_iff] using this
  have happ (z : E) (s : Finset C) : (∑ j ∈ s, b.coord ⟨a j, hbt j⟩) z =
      ∑ j ∈ s, b.coord ⟨a j, hbt j⟩ z := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [sum_insert hj, sum_insert hj, add_apply, ih]
  have hval (i : C) : (∑ j ∈ univ.filter (fun j : C => (j : ι) ∉ F), b.coord ⟨a j, hbt j⟩) (a i) =
      if (i : ι) ∈ F then 0 else 1 := by
    rw [happ]
    simp_rw [hb]
    simp
  refine ⟨∑ j ∈ univ.filter (fun j : C => (j : ι) ∉ F), b.coord ⟨a j, hbt j⟩, fun i hi => ?_,
      fun i => ?_⟩
  · rw [hval ⟨i, hi⟩]; split_ifs <;> simp
  · constructor
    · intro hi
      exact ⟨h hi, by rw [hval ⟨i, h hi⟩]; simp [hi]⟩
    · rintro ⟨hi, h0⟩
      by_contra hF
      rw [hval ⟨i, hi⟩] at h0
      simp [hF] at h0

namespace Subdivision

variable [FiniteDimensional ℝ E] {S T U : Subdivision a}

omit [Fintype ι] in
omit [FiniteDimensional ℝ E] in
/-- The cells of a triangulation form a simplicial complex: they are closed under nonempty subsets.
-/
theorem IsTriangulation.mem_of_subset (hS : S.IsTriangulation) (hC : C ∈ S.cells) (h : F ⊆ C)
    (hF : F.Nonempty) : F ∈ S.cells :=
  S.mem_of_isCellFace hC (isCellFace_of_affineIndependent (hS C hC) h) hF

/-- A representation by points of a cell of a triangulation is unique, even if the cells differ. -/
theorem IsTriangulation.isRep_unique (hS : S.IsTriangulation) (hC : C ∈ S.cells) (hD : D ∈ S.cells)
    (hw : IsRep a w x) (hwC : ∀ i, w i ≠ 0 → i ∈ C) (hw' : IsRep a w' x)
    (hwD : ∀ i, w' i ≠ 0 → i ∈ D) : w = w' := by
  classical
  have key {v : ι → ℝ} {B : Finset ι} (hB : B ∈ S.cells) (hv : IsRep a v x)
      (hvB : ∀ i, v i ≠ 0 → i ∈ B) : ∃ F ∈ S.cells, ∀ i, v i ≠ 0 ↔ i ∈ F := by
    refine ⟨({i | v i ≠ 0} : Finset ι), hS.mem_of_subset hB (fun i hi => hvB i (by simpa using hi)) ?_,
      by simp⟩
    obtain ⟨i, hi⟩ := hv.exists_ne_zero
    exact ⟨i, by simpa using hi⟩
  obtain ⟨F, hF, hwF⟩ := key hC hw hwC
  obtain ⟨G, hG, hwG⟩ := key hD hw' hwD
  obtain rfl := eq_of_pos hF hG hw hwF hw' hwG
  exact hw.eq_of_affineIndependent (hS F hF) (fun i => (hwF i).1) hw' fun i => (hwG i).1

/-- A refinement of a triangulation is the triangulation itself. -/
theorem IsTriangulation.isMin (hS : S.IsTriangulation) : IsMin S := by
  intro T hT C hC
  -- a point of the relative interior of `C` lies in a cell of `T`, which lies in a cell of `S`
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
  obtain ⟨D, hD, w', hw', hwD⟩ := T.exists_isRep (mem_convexHull_range_iff.2 ⟨w, hw⟩)
  obtain ⟨F, hF, hDF⟩ := hT D hD
  obtain rfl := hS.isRep_unique hC hF hw (fun i => (hwC i).1) hw' fun i hi => hDF (hwD i hi)
  exact ⟨D, hD, fun i hi => hwD i ((hwC i).2 hi)⟩

/-- A refinement of a triangulation is a triangulation. -/
theorem IsTriangulation.eq_of_le (hS : S.IsTriangulation) (h : T ≤ S) : T = S :=
  hS.isMin.eq_of_le h

end Subdivision

section Vertices

variable [FiniteDimensional ℝ E] {S T : Subdivision a}

/-- A label that belongs to some cell belongs to every cell whose convex hull contains its point. -/
theorem Subdivision.mem_of_mem_convexHull (hC : C ∈ S.cells) (hD : D ∈ S.cells) {i : ι} (hi : i ∈ C)
    (hiD : a i ∈ convexHull ℝ (a '' (D : Set ι))) : i ∈ D := by
  classical
  have hs : ∀ j, (Pi.single i 1 : ι → ℝ) j ≠ 0 → j ∈ C := fun j hj => by
    by_cases h : j = i
    · exact h ▸ hi
    · simp [h] at hj
  obtain ⟨F, w, hF, hw, hwF⟩ := exists_carrier (mem_convexHull_image_iff.2 ⟨_, isRep_single a i, hs⟩)
  have hiF : i ∈ F := hF.mem_of_isRep hw (fun j => (hwF j).1) (isRep_single a i) hs i (by simp)
  obtain ⟨v, hv, hvD⟩ := mem_convexHull_image_iff.1 hiD
  exact subset_of_isRep (S.mem_of_isCellFace hC hF ⟨i, hiF⟩) hD hw hwF hv hvD hiF

/-- A vertex of a subdivision is a vertex of each refinement. -/
theorem Subdivision.singleton_mem_of_le (h : S ≤ T) {i : ι} (hi : {i} ∈ T.cells) : {i} ∈ S.cells := by
  classical
  obtain ⟨C, hC, hiC⟩ := S.exists_mem (subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨F, w, hF, hw, hwF⟩ := exists_carrier hiC
  have hne : F.Nonempty := by
    obtain ⟨j, hj⟩ := hw.exists_ne_zero
    exact ⟨j, (hwF j).1 hj⟩
  have hFS := S.mem_of_isCellFace hC hF hne
  obtain ⟨D, hD, hFD⟩ := h F hFS
  have hs : ∀ j, (Pi.single i 1 : ι → ℝ) j ≠ 0 ↔ j ∈ ({i} : Finset ι) := fun j => by
    by_cases h : j = i
    · simp [h]
    · simp [h]
  have hface := isCellFace_of_isRep hi hD (isRep_single a i) hs hw fun j hj => hFD ((hwF j).1 hj)
  have hFi : F ⊆ {i} := fun j hj => hface.mem_of_isRep (isRep_single a i) (fun k => (hs k).1) hw
    (fun j hj => hFD ((hwF j).1 hj)) j ((hwF j).2 hj)
  rwa [← (Finset.subset_singleton_iff.1 hFi).resolve_left hne.ne_empty]

end Vertices

end TopComb.Subdivisions
