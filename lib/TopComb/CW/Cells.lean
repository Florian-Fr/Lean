module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Order.Preorder.Finite
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

@[expose] public section

/-!
# Cells, vertices and facets of a CW complex

Vocabulary for a CW structure on a whole space `X` (Mathlib's `CWComplex univ`): `CW.Cell`,
`CW.Vertex` (0-cells), `CW.closedCells`, `CW.Facet` (inclusion-maximal closed cells, also in a
nonpure complex), the characteristic maps, and finiteness and compactness for finite complexes.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Cells.lean`
(general part).
-/

/-!
# Closed cells and strong regularity

Cells are the actual mathlib CW cells. A facet is an inclusion-maximal
closed cell, even in a nonpure complex. A vertex is a zero-cell.
-/

noncomputable section
open Set Topology Metric
namespace TopComb.CW

variable (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Cell (n : ℕ) := RelCWComplex.cell (univ : Set X) n
abbrev Vertex := Cell X 0
def closedCells : Set (Set X) := {S | ∃ n, ∃ i : Cell X n, RelCWComplex.closedCell n i = S}
abbrev Facet := {S // Maximal (· ∈ closedCells X) S}
abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

variable {X}

def characteristic {n : ℕ} (i : Cell X n) (t : Disk n) : X := RelCWComplex.map n i t
def point (v : Vertex X) : X := RelCWComplex.map 0 v ![]

theorem singleton_vertex (v : Vertex X) : RelCWComplex.closedCell 0 v = {point v} :=
  RelCWComplex.closedCell_zero_eq_singleton

theorem point_inj : Function.Injective (point (X := X)) := by
  intro v w h
  apply RelCWComplex.closedCell_zero_injective (univ : Set X)
  rw [singleton_vertex, singleton_vertex, h]

variable {τ : C(X, X)}

variable [T2Space X]

variable [RelCWComplex.Finite (univ : Set X)]

omit [T2Space X] in
theorem finite_cells : (closedCells X).Finite := by
  have : Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp inferInstance
  apply (finite_range fun k : Σ n, Cell X n => RelCWComplex.closedCell k.1 k.2).subset
  rintro _ ⟨n,i,rfl⟩
  exact ⟨⟨n,i⟩, rfl⟩

instance finiteFacet : Finite (Facet X) :=
  (show {S | Maximal (· ∈ closedCells X) S}.Finite from finite_cells.subset (fun _ hs => hs.1)).to_subtype

instance finiteVertex : Finite (Vertex X) := RelCWComplex.FiniteType.finite_cell 0

omit [T2Space X] in
theorem facet_cover (x : X) : ∃ i : Facet X, x ∈ i.val := by
  have hx : x ∈ ⋃ (n : ℕ) (i : Cell X n), RelCWComplex.openCell n i := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
  obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp hx
  obtain ⟨S, hS, hm⟩ := finite_cells.exists_le_maximal (show RelCWComplex.closedCell n i ∈ closedCells X from ⟨_, i, rfl⟩)
  exact ⟨⟨S, hm⟩, hS (RelCWComplex.openCell_subset_closedCell n i hi)⟩

omit [RelCWComplex.Finite (univ : Set X)] [T2Space X] in
theorem compact_facet (i : Facet X) : IsCompact i.val := by
  obtain ⟨n, j, hj⟩ := i.property.1
  rw [← hj]
  exact RelCWComplex.isCompact_closedCell

omit [T2Space X] in
theorem compact : CompactSpace X := by
  apply isCompact_univ_iff.mp
  have he : ⋃ i : Facet X, i.val = univ := iUnion_eq_univ_iff.mpr facet_cover
  rw [← he]
  exact isCompact_iUnion compact_facet

end TopComb.CW
