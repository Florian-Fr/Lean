module

public import TopComb.Polytopes.StarsAndLinks
public import TopComb.Shelling.SimplicialCells

/-!
# Lecture 8: stars and links

G. M. Ziegler, *Lectures on Polytopes*, Section 8.1, p. 237.

For polyhedral complexes the star and the link are complexes of polytopes. For Lemma 8.7 a
simplicial complex is a family of finite sets that contains the subsets of its members, with the
empty set.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb

namespace LecturesOnPolytopes

section Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Stars and links** (p. 237). The star of the vertex `v` consists of the cells that contain `v`,
and their faces; the link consists of the cells of the star that do not contain `v`. -/
theorem page_237_star_link (Γ : GeometricPolyhedralComplex E) (v : E) (F : Set E) :
    (F ∈ (Γ.star {v}).cells ↔ F ∈ Γ.cells ∧ ∃ P ∈ Γ.cells, v ∈ P ∧ F ⊆ P) ∧
      (F ∈ (Γ.link {v}).cells ↔ F ∈ (Γ.star {v}).cells ∧ v ∉ F) := by
  simp only [GeometricPolyhedralComplex.mem_link, GeometricPolyhedralComplex.mem_star,
    singleton_subset_iff, and_self]

/-- **Stars and links in pure complexes** (p. 237). If the complex is pure of dimension `d`, then
the star of a vertex is pure of dimension `d` and its link is pure of dimension `d - 1`. -/
theorem page_237_pure [FiniteDimensional ℝ E] {Γ : GeometricPolyhedralComplex E} {d : ℕ}
    (h : Γ.IsPureOfDim d) (v : E) :
    (Γ.star {v}).IsPureOfDim d ∧ (Γ.link {v}).IsPureOfDim (d - 1) :=
  ⟨h.star _, h.link _⟩

end Polyhedral

variable {ι : Type*} [DecidableEq ι] {K : Set (Finset ι)} {l : List (Finset ι)}

/-- **Lemma 8.7** (p. 237), stars. Let `l` be a shelling of the simplicial complex `K`. The facets
that contain the vertex `v`, in the order of `l`, are a shelling of the star of `v`. -/
theorem lemma_8_7_star (hK : IsLowerSet K) (h : IsShelling K l) (v : ι) :
    IsShelling (star K {v}) (l.filter fun F => v ∈ F) := by
  simpa only [Finset.singleton_subset_iff] using h.star_filter_finset hK {v}

/-- **Lemma 8.7** (p. 237), links. The sets `F \ {v}` for the facets `F` that contain the vertex
`v`, in the order of `l`, are a shelling of the link of `v`. -/
theorem lemma_8_7_link (hK : IsLowerSet K) (h : IsShelling K l) (v : ι) :
    IsShelling (link K {v}) ((l.filter fun F => v ∈ F).map (·.erase v)) := by
  have h1 := h.link_map hK {v}
  simp only [Finset.singleton_subset_iff, Finset.sdiff_singleton_eq_erase] at h1
  have h2 : {τ : Finset ι | Disjoint τ {v} ∧ τ ∪ {v} ∈ K} = link K {v} :=
    ext fun τ => (mem_link_singleton_iff hK).symm
  rwa [h2] at h1

end LecturesOnPolytopes
