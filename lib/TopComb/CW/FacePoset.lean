module

public import TopComb.CW.Cells
public import TopComb.CW.Regular

/-!
# The face poset of a CW complex

The *face poset* `FacePoset X` of a CW complex `X` is the set of its closed cells, ordered by
inclusion. The cells are nonempty, and a cell is determined by its closure, so the elements
correspond to the cells (`FacePoset.cellEquiv`). Below a closed cell there are only finitely many
others, as a closed cell is compact.

A continuous map that sends closed cells onto closed cells induces a map of the face posets that
preserves the order (`FacePoset.map`).

If the complex is regular, every closed cell is the union of the open cells of the elements below
it, and `x ∈ F` if and only if the closed cell whose interior contains `x` is a face of `F`
(`FacePoset.mem_iff_carrier_le`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open Topology.RelCWComplex

namespace TopComb.CW

/-- **The face poset** of a CW complex: the closed cells, ordered by inclusion. -/
abbrev FacePoset (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  {S : Set X // S ∈ closedCells X}

namespace FacePoset

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The closed cell of a cell, as an element of the face poset. -/
def mk {n : ℕ} (i : Cell X n) : FacePoset X := ⟨closedCell n i, n, i, rfl⟩

/-- The dimension of a closed cell. -/
def dim (F : FacePoset X) : ℕ := F.2.choose

/-- The cell with a given closure. -/
def cell (F : FacePoset X) : Cell X F.dim := F.2.choose_spec.choose

@[simp]
theorem closedCell_cell (F : FacePoset X) : closedCell F.dim F.cell = F.1 :=
  F.2.choose_spec.choose_spec

@[simp]
theorem mk_cell (F : FacePoset X) : mk F.cell = F := Subtype.ext F.closedCell_cell

theorem le_iff {F G : FacePoset X} : F ≤ G ↔ F.1 ⊆ G.1 := Iff.rfl

variable [T2Space X]

theorem cell_mk {n : ℕ} (i : Cell X n) :
    (⟨(mk i).dim, (mk i).cell⟩ : Σ n, Cell X n) = ⟨n, i⟩ :=
  closedCell_injective (mk i).closedCell_cell

@[simp]
theorem dim_mk {n : ℕ} (i : Cell X n) : (mk i).dim = n := congrArg Sigma.fst (cell_mk i)

variable (X) in
/-- The elements of the face poset correspond to the cells. -/
def cellEquiv : (Σ n, Cell X n) ≃ FacePoset X where
  toFun p := mk p.2
  invFun F := ⟨F.dim, F.cell⟩
  left_inv p := cell_mk p.2
  right_inv := mk_cell

theorem dim_lt_of_lt {F G : FacePoset X} (h : F < G) : F.dim < G.dim :=
  dim_lt_of_closedCell_ssubset (p := ⟨F.dim, F.cell⟩) (q := ⟨G.dim, G.cell⟩)
    (by simpa using (show F.1 ⊂ G.1 from h))

theorem subset_cellFrontier_of_lt {F G : FacePoset X} (h : F < G) :
    F.1 ⊆ cellFrontier G.dim G.cell := by
  have := closedCell_subset_cellFrontier_of_ssubset (p := ⟨F.dim, F.cell⟩) (q := ⟨G.dim, G.cell⟩)
    (by simpa using (show F.1 ⊂ G.1 from h))
  simpa using this

instance : WellFoundedLT (FacePoset X) :=
  ⟨Subrelation.wf (fun h => dim_lt_of_lt h) (measure dim).wf |>.apply⟩

/-- A closed cell contains only finitely many closed cells. -/
theorem finite_Iic (F : FacePoset X) : (Iic F).Finite := by
  have h := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact
    (C := (univ : Set X)) (isCompact_closedCell (n := F.dim) (i := F.cell))
  refine (h.image (cellEquiv X)).subset fun G hG => ⟨⟨G.dim, G.cell⟩, ?_, G.mk_cell⟩
  refine ⟨map G.dim G.cell 0, ?_, map_zero_mem_openCell _ _⟩
  rw [closedCell_cell]
  exact hG (G.closedCell_cell ▸ map_zero_mem_closedCell _ _)

/-- The complex is finite if and only if the face poset is finite. -/
theorem finite_iff : RelCWComplex.Finite (univ : Set X) ↔ Finite (FacePoset X) := by
  rw [RelCWComplex.finite_iff_finite_cells]
  exact (cellEquiv X).finite_iff

/-! ### Functoriality -/

section Map

variable {Y Z : Type*} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  [TopologicalSpace Z] [CWComplex (univ : Set Z)]

omit [T2Space X] in
/-- A map that sends closed cells onto closed cells preserves the order of the face posets. -/
def map (f : X → Y) (hf : ∀ S ∈ closedCells X, f '' S ∈ closedCells Y) :
    FacePoset X →o FacePoset Y where
  toFun F := ⟨f '' F.1, hf _ F.2⟩
  monotone' _ _ h := image_mono h

omit [T2Space X] in
theorem map_id (h : ∀ S ∈ closedCells X, id '' S ∈ closedCells X) :
    map (id : X → X) h = OrderHom.id :=
  OrderHom.ext _ _ (funext fun F => Subtype.ext (image_id F.1))

omit [T2Space X] in
theorem map_comp (f : X → Y) (g : Y → Z) (hf : ∀ S ∈ closedCells X, f '' S ∈ closedCells Y)
    (hg : ∀ S ∈ closedCells Y, g '' S ∈ closedCells Z)
    (h : ∀ S ∈ closedCells X, (g ∘ f) '' S ∈ closedCells Z) :
    map (g ∘ f) h = (map g hg).comp (map f hf) :=
  OrderHom.ext _ _ (funext fun F => Subtype.ext (image_comp g f F.1))

end Map

/-! ### The carrier of a point -/

theorem exists_mem_openCell_cell (x : X) :
    ∃ F : FacePoset X, x ∈ openCell F.dim F.cell := by
  obtain ⟨p, hp⟩ := exists_cell_mem_openCell (C := univ) (mem_univ x)
  refine ⟨mk p.2, ?_⟩
  have h (q : Σ n, Cell X n) (hq : q = p) : x ∈ openCell q.1 q.2 := hq ▸ hp
  exact h _ (cell_mk p.2)

/-- The closed cell whose interior contains the point `x`. -/
def carrier (x : X) : FacePoset X := (exists_mem_openCell_cell x).choose

theorem mem_openCell_carrier (x : X) : x ∈ openCell (carrier x).dim (carrier x).cell :=
  (exists_mem_openCell_cell x).choose_spec

theorem carrier_eq_of_mem {F : FacePoset X} {x : X} (hx : x ∈ openCell F.dim F.cell) :
    carrier x = F := by
  have h := eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, mem_openCell_carrier x, hx⟩)
  exact (cellEquiv X).symm.injective h

theorem mem_carrier (x : X) : x ∈ (carrier x).1 :=
  (carrier x).closedCell_cell ▸ openCell_subset_closedCell _ _ (mem_openCell_carrier x)

/-- In a regular complex the closed cells that contain `x` are those above the carrier of `x`. -/
theorem mem_iff_carrier_le [IsRegularCW (univ : Set X)] {F : FacePoset X} {x : X} :
    x ∈ F.1 ↔ carrier x ≤ F := by
  refine ⟨fun h => ?_, fun h => h (mem_carrier x)⟩
  have := closedCell_subset_closedCell_of_mem (mem_openCell_carrier x)
    (F.closedCell_cell.symm ▸ h)
  rwa [closedCell_cell, closedCell_cell] at this

end FacePoset

end TopComb.CW
