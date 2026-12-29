module

public import Mathlib.Topology.Connected.LocallyConnected
public import TopComb.Arrangement.FaceCounts.SetArrangements

@[expose] public section

/-!
# Cells of arrangements of sets and the faces on their boundaries

The faces of an arrangement of sets `A i` in a topological space are the components of the classes
of points that lie in the same sets (`TopComb.SetArrangement`). The *cells* are the faces that are
disjoint from all sets `A i`, that is, the components of the complement of the union. The
*complexity* of a cell is the number of the faces that are contained in its boundary. The *zone* of
a set `G` consists of the faces that are contained in the closure of a cell that meets `G`.

In the plane the vertices are the faces with one point and the edges are the other faces that are no
cells.

## Main definitions

* `TopComb.SetArrangement.cells A`
* `TopComb.SetArrangement.boundaryFaces A C`, `TopComb.SetArrangement.boundaryVertices A C`,
  `TopComb.SetArrangement.boundaryEdges A C`
* `TopComb.SetArrangement.zone A G`

## Main results

* `TopComb.SetArrangement.mem_cells_iff`: the cells are the components of the complement.
* `TopComb.SetArrangement.mem_boundaryFaces_iff`: a face is on the boundary of a cell `C` if and
  only if it is contained in the closure of `C` and different from `C`.
* `TopComb.SetArrangement.boundaryFaces_image`: homeomorphisms preserve these notions.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.2 and 6.4.
-/

open Set

namespace TopComb.SetArrangement

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : ι → Set X} {x : X}
  {C F : Set X}

/-- **The cells of an arrangement**: the faces that are disjoint from all sets. -/
def cells (A : ι → Set X) : Set (Set X) := {C ∈ faces A | ∀ i, Disjoint C (A i)}

/-- **The faces on the boundary of `C`**: the faces that are contained in the frontier of `C`. The
number of these faces is the complexity of the cell `C`. -/
def boundaryFaces (A : ι → Set X) (C : Set X) : Set (Set X) := {F ∈ faces A | F ⊆ frontier C}

/-- The vertices on the boundary of `C`: the faces on the boundary that have only one point. -/
def boundaryVertices (A : ι → Set X) (C : Set X) : Set (Set X) :=
  {F ∈ boundaryFaces A C | F.Subsingleton}

/-- The edges on the boundary of `C`: the faces on the boundary that have more than one point. -/
def boundaryEdges (A : ι → Set X) (C : Set X) : Set (Set X) :=
  {F ∈ boundaryFaces A C | F.Nontrivial}

/-- **The zone of `G`**: the faces that are contained in the closure of a cell that meets `G`. -/
def zone (A : ι → Set X) (G : Set X) : Set (Set X) :=
  {F ∈ faces A | ∃ C ∈ cells A, (C ∩ G).Nonempty ∧ F ⊆ closure C}

theorem nonempty_of_mem_faces (hF : F ∈ faces A) : F.Nonempty := by
  obtain ⟨x, rfl⟩ := hF
  exact ⟨x, mem_face_self⟩

theorem eq_face_of_mem (hF : F ∈ faces A) (hx : x ∈ F) : F = face A x := by
  obtain ⟨y, rfl⟩ := hF
  exact (face_eq hx).symm

/-- Faces with a common point are equal. -/
theorem eq_of_mem_of_mem (hF : F ∈ faces A) (hC : C ∈ faces A) (h : x ∈ F) (h' : x ∈ C) :
    F = C := (eq_face_of_mem hF h).trans (eq_face_of_mem hC h').symm

omit [TopologicalSpace X] in
theorem membershipClass_of_notMem (hx : x ∉ ⋃ i, A i) : membershipClass A x = (⋃ i, A i)ᶜ := by
  simp only [mem_iUnion, not_exists] at hx
  ext y
  simp only [membershipClass, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  exact forall_congr' fun i => iff_false_right (hx i)

/-- **The cells are the connected components of the complement** of the union of the sets. -/
theorem mem_cells_iff :
    C ∈ cells A ↔ ∃ x ∈ (⋃ i, A i)ᶜ, C = connectedComponentIn (⋃ i, A i)ᶜ x := by
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    have hx : x ∉ ⋃ i, A i := by
      simp only [mem_iUnion, not_exists]
      exact fun i hi => disjoint_left.1 (h i) mem_face_self hi
    exact ⟨x, hx, by rw [face, membershipClass_of_notMem hx]⟩
  · rintro ⟨x, hx, rfl⟩
    have h : connectedComponentIn (⋃ i, A i)ᶜ x = face A x := by
      rw [face, membershipClass_of_notMem hx]
    refine ⟨⟨x, h.symm⟩, fun i => disjoint_left.2 fun y hy hyi => ?_⟩
    exact connectedComponentIn_subset _ _ hy (mem_iUnion.2 ⟨i, hyi⟩)

theorem face_mem_cells (hx : x ∉ ⋃ i, A i) : face A x ∈ cells A :=
  mem_cells_iff.2 ⟨x, hx, by rw [face, membershipClass_of_notMem hx]⟩

theorem disjoint_iUnion_of_mem_cells (hC : C ∈ cells A) : Disjoint C (⋃ i, A i) :=
  disjoint_iUnion_right.2 hC.2

/-- A face that is no cell is contained in the union of the sets. -/
theorem subset_iUnion_of_notMem_cells (hF : F ∈ faces A) (h : F ∉ cells A) : F ⊆ ⋃ i, A i := by
  intro x hx
  by_contra hx'
  exact h (eq_face_of_mem hF hx ▸ face_mem_cells hx')

section Closed

variable [Finite ι] [LocallyConnectedSpace X]

theorem isOpen_of_mem_cells (hA : ∀ i, IsClosed (A i)) (hC : C ∈ cells A) : IsOpen C := by
  obtain ⟨x, -, rfl⟩ := mem_cells_iff.1 hC
  exact (isClosed_iUnion_of_finite hA).isOpen_compl.connectedComponentIn

/-- **The faces on the boundary of a cell `C`** are the faces in the closure that are different from
`C`. -/
theorem mem_boundaryFaces_iff (hA : ∀ i, IsClosed (A i)) (hC : C ∈ cells A) (hF : F ∈ faces A) :
    F ∈ boundaryFaces A C ↔ F ≠ C ∧ F ⊆ closure C := by
  rw [boundaryFaces, mem_ofPred_eq, and_iff_right hF, (isOpen_of_mem_cells hA hC).frontier_eq]
  constructor
  · intro h
    refine ⟨?_, h.trans sdiff_subset⟩
    rintro rfl
    obtain ⟨x, hx⟩ := nonempty_of_mem_faces hF
    exact (h hx).2 hx
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h2 hx, fun h => h1 (eq_of_mem_of_mem hF hC.1 hx h)⟩

/-- The faces on the boundary of a cell are no cells. -/
theorem notMem_cells_of_mem_boundaryFaces (hA : ∀ i, IsClosed (A i)) (hC : C ∈ cells A)
    (hF : F ∈ boundaryFaces A C) : F ∉ cells A := by
  intro h
  have h1 := (mem_boundaryFaces_iff hA hC hF.1).1 hF
  obtain ⟨x, hx⟩ := nonempty_of_mem_faces hF.1
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h1.2 hx) F (isOpen_of_mem_cells hA h) hx
  exact h1.1 (eq_of_mem_of_mem hF.1 hC.1 hy hy')

/-- **The zone of a point** `x` that lies in none of the sets consists of the cell of `x` and the
faces on the boundary of this cell. -/
theorem zone_singleton (hA : ∀ i, IsClosed (A i)) (hx : x ∉ ⋃ i, A i) :
    zone A {x} = insert (face A x) (boundaryFaces A (face A x)) := by
  have hC := face_mem_cells hx
  ext F
  rw [mem_insert_iff]
  constructor
  · rintro ⟨hF, C, hC', ⟨y, hy, rfl⟩, h⟩
    rw [eq_face_of_mem hC'.1 hy] at h
    by_cases h' : F = face A y
    exacts [Or.inl h', Or.inr ((mem_boundaryFaces_iff hA hC hF).2 ⟨h', h⟩)]
  · have h1 : (face A x ∩ {x}).Nonempty := ⟨x, mem_face_self, rfl⟩
    rintro (rfl | hF)
    exacts [⟨hC.1, _, hC, h1, subset_closure⟩,
      ⟨hF.1, _, hC, h1, ((mem_boundaryFaces_iff hA hC hF.1).1 hF).2⟩]

end Closed

/-! ### Homeomorphisms -/

theorem membershipClass_image (h : X ≃ₜ Y) (A : ι → Set X) (x : X) :
    membershipClass (fun i => h '' A i) (h x) = h '' membershipClass A x := by
  ext y
  obtain ⟨y, rfl⟩ := h.surjective y
  simp [membershipClass, h.injective.mem_set_image]

theorem face_image (h : X ≃ₜ Y) (A : ι → Set X) (x : X) :
    face (fun i => h '' A i) (h x) = h '' face A x := by
  rw [face, membershipClass_image, face,
    h.image_connectedComponentIn (mem_membershipClass_self (A := A))]

theorem faces_image (h : X ≃ₜ Y) (A : ι → Set X) :
    faces (fun i => h '' A i) = (fun F => h '' F) '' faces A := by
  rw [faces, faces, ← range_comp, ← h.surjective.range_comp]
  exact congrArg range (funext fun x => face_image h A x)

theorem cells_image (h : X ≃ₜ Y) (A : ι → Set X) :
    cells (fun i => h '' A i) = (fun F => h '' F) '' cells A := by
  ext C
  rw [cells, mem_ofPred_eq, faces_image]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, h1⟩
    exact ⟨F, ⟨hF, fun i => (disjoint_image_iff h.injective).1 (h1 i)⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, hF.1, rfl⟩, fun i => (disjoint_image_iff h.injective).2 (hF.2 i)⟩

theorem boundaryFaces_image (h : X ≃ₜ Y) (A : ι → Set X) (C : Set X) :
    boundaryFaces (fun i => h '' A i) (h '' C) = (fun F => h '' F) '' boundaryFaces A C := by
  ext F
  rw [boundaryFaces, mem_ofPred_eq, faces_image, ← h.image_frontier]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, h1⟩
    exact ⟨F, ⟨hF, (image_subset_image_iff h.injective).1 h1⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, hF.1, rfl⟩, image_mono hF.2⟩

theorem boundaryVertices_image (h : X ≃ₜ Y) (A : ι → Set X) (C : Set X) :
    boundaryVertices (fun i => h '' A i) (h '' C) =
      (fun F => h '' F) '' boundaryVertices A C := by
  ext F
  rw [boundaryVertices, mem_ofPred_eq, boundaryFaces_image]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, h1⟩
    exact ⟨F, ⟨hF, (h.injective.subsingleton_image_iff).1 h1⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, hF.1, rfl⟩, hF.2.image _⟩

theorem boundaryEdges_image (h : X ≃ₜ Y) (A : ι → Set X) (C : Set X) :
    boundaryEdges (fun i => h '' A i) (h '' C) = (fun F => h '' F) '' boundaryEdges A C := by
  ext F
  rw [boundaryEdges, mem_ofPred_eq, boundaryFaces_image]
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, h1⟩
    exact ⟨F, ⟨hF, nontrivial_of_image _ _ h1⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, hF.1, rfl⟩, hF.2.image h.injective⟩

end TopComb.SetArrangement
