module

public import NeuralCodes.CellGrid
public import NeuralCodes.CellCones
public import NeuralCodes.ListModel

/-!
# A primitive recursive list of generators for the presentation complex

Each row lists either the endpoints of a grid edge or a cone triangle.
Encoding the disjoint sum of grid points and cells gives natural number labels.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.PresentationComplex Finset

variable {n : ℕ}

def cells (p : Input n) : List (List U) :=
  edges (topCount (rels p)) ++ (coneList p).flatMap triangles

theorem cells_prim : Primrec (cells (n := n)) :=
  Primrec.list_append.comp (edges_prim.comp topCount_prim)
    (Primrec.list_flatMap coneList_prim (triangles_prim.comp₂ .right))

theorem mem_cells (p : Input n) (m : Finset U) :
    (∃ l ∈ cells p, l.toFinset = m) ↔ m ∈ maxFaces (rels p) := by
  simp only [cells, List.mem_append, or_and_right, exists_or, mem_edges, List.mem_flatMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l, ⟨s, hs, hl⟩, rfl⟩
    exact ⟨s, (mem_coneList p s).mp hs, (mem_triangles s _).mp ⟨l, hl, rfl⟩⟩
  rintro ⟨s, hs, h⟩
  obtain ⟨l, hl, rfl⟩ := (mem_triangles s m).mpr h
  exact ⟨l, ⟨s, (mem_coneList p s).mpr hs, hl⟩, rfl⟩

def label : U ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩

/-- A finite list of edges and triangles of the presentation complex. -/
def rows (p : Input n) : Rows := (cells p).map (List.map label)

theorem rows_prim : Primrec (rows (n := n)) :=
  Primrec.list_map cells_prim
    (Primrec.list_map Primrec.snd (Primrec.encode.comp₂ .right)).to₂

theorem mem_rows (p : Input n) (σ : Finset ℕ) :
    σ ∈ wordSet (rows p) ↔ ∃ m ∈ maxFaces (rels p), m.image label = σ := by
  simp only [wordSet, rows, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, (mem_cells p _).mp ⟨u, hu, rfl⟩, by ext; simp⟩
  rintro ⟨m, hm, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (mem_cells p m).mpr hm
  exact ⟨_, ⟨u, hu, rfl⟩, by ext; simp⟩

theorem rows_sparse (p : Input n) : sparseLists 3 (rows p) := by
  intro σ h
  obtain ⟨m, hm, rfl⟩ := (mem_rows p σ).mp h
  refine card_image_le.trans ?_
  rcases hm with ⟨u, v, -, -, -, rfl⟩ | ⟨s, -, i, -, rfl⟩
  · exact card_le_two.trans (by decide)
  exact card_le_three

theorem rows_complex (p : Input n) :
    listComplex (rows p) = (genPre (maxFaces (rels p))).map label := by
  let F := ((cells p).map List.toFinset).toFinset
  have hF : (F : Set (Finset U)) = maxFaces (rels p) := by
    ext m
    simpa only [F, mem_coe, List.mem_toFinset, List.mem_map] using mem_cells p m
  have hw : wordSet (rows p) = F.image (Finset.image label) := by
    ext σ
    rw [mem_rows, mem_image]
    simp only [← mem_coe (s := F), hF]
  rw [listComplex, hw, downClosure_image, hF]
  rfl

end NeuralCodes.Cells
