module

public import TopComb.Polytope.PolyhedralComplex
public import TopComb.Polytopes.Facets

/-!
# Stars and links in polyhedral complexes

* `TopComb.GeometricPolyhedralComplex.star Γ G`: the **star** of the cell `G` in the complex `Γ`:
  the cells that contain `G`, and their faces.
* `TopComb.GeometricPolyhedralComplex.link Γ G`: the **link**: the cells of the star that do not
  contain `G`.
* `TopComb.GeometricPolyhedralComplex.IsPureOfDim Γ d`: every cell lies in a cell of dimension `d`.
* `TopComb.GeometricPolyhedralComplex.IsPureOfDim.star`,
  `TopComb.GeometricPolyhedralComplex.IsPureOfDim.link`: **stars in a pure complex of dimension `d`
  are pure of dimension `d`, and links are pure of dimension `d - 1`.**

For the star and the link in a poset of cells, and their shellings in simplicial complexes, see
`TopComb.CellShelling.star`, `TopComb.CellShelling.link` and
`TopComb.CellShelling.IsShelling.link_map`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **star** of the cell `G`: the cells of `Γ` that contain `G`, and their faces. -/
def star (Γ : GeometricPolyhedralComplex E) (G : Set E) : GeometricPolyhedralComplex E where
  cells := {F | F ∈ Γ.cells ∧ ∃ P ∈ Γ.cells, G ⊆ P ∧ F ⊆ P}
  nonempty h := Γ.nonempty h.1
  isPolytope h := Γ.isPolytope h.1
  mem_of_isFace := fun ⟨h, P, hP, hGP, hFP⟩ hF hne =>
    ⟨Γ.mem_of_isFace h hF hne, P, hP, hGP, hF.subset.trans hFP⟩
  isFace_inter h h' := Γ.isFace_inter h.1 h'.1

/-- The **link** of the cell `G`: the cells of the star that do not contain `G`. -/
def link (Γ : GeometricPolyhedralComplex E) (G : Set E) : GeometricPolyhedralComplex E where
  cells := {F | F ∈ (Γ.star G).cells ∧ ¬G ⊆ F}
  nonempty h := (Γ.star G).nonempty h.1
  isPolytope h := (Γ.star G).isPolytope h.1
  mem_of_isFace := fun ⟨h, hG⟩ hF hne =>
    ⟨(Γ.star G).mem_of_isFace h hF hne, fun h' => hG (h'.trans hF.subset)⟩
  isFace_inter h h' := (Γ.star G).isFace_inter h.1 h'.1

/-- The complex is **pure of dimension `d`**: every cell lies in a cell of dimension `d`. -/
def IsPureOfDim (Γ : GeometricPolyhedralComplex E) (d : ℕ) : Prop :=
  ∀ P ∈ Γ.cells, ∃ Q ∈ Γ.cells, P ⊆ Q ∧ affineDim Q = d

variable {Γ : GeometricPolyhedralComplex E} {F G Q : Set E} {d : ℕ}

theorem mem_star : F ∈ (Γ.star G).cells ↔ F ∈ Γ.cells ∧ ∃ P ∈ Γ.cells, G ⊆ P ∧ F ⊆ P := Iff.rfl

theorem mem_link : F ∈ (Γ.link G).cells ↔ F ∈ (Γ.star G).cells ∧ ¬G ⊆ F := Iff.rfl

/-- **Stars in pure complexes are pure of the same dimension.** -/
theorem IsPureOfDim.star (h : Γ.IsPureOfDim d) (G : Set E) : (Γ.star G).IsPureOfDim d := by
  rintro F ⟨-, P, hP, hGP, hFP⟩
  obtain ⟨Q, hQ, hPQ, hd⟩ := h P hP
  exact ⟨Q, ⟨hQ, Q, hQ, hGP.trans hPQ, Subset.rfl⟩, hFP.trans hPQ, hd⟩

/-- **Links in a pure complex of dimension `d` are pure of dimension `d - 1`.** -/
theorem IsPureOfDim.link [FiniteDimensional ℝ E] (h : Γ.IsPureOfDim d) (G : Set E) :
    (Γ.link G).IsPureOfDim (d - 1) := by
  rintro F ⟨hF, hGF⟩
  obtain ⟨P, hP, hGP, hFP⟩ := hF.2
  obtain ⟨Q, hQ, hPQ, hd⟩ := h P hP
  have hFQ := hFP.trans hPQ
  obtain ⟨x, hxG, hxF⟩ := not_subset.1 hGF
  -- a facet of `Q` that contains `F` but not `x`
  obtain ⟨H, hH, hFH, hxH⟩ := exists_isFacet_notMem (Γ.isPolytope hQ)
    (inter_eq_right.2 hFQ ▸ Γ.isFace_inter hQ hF.1) (Γ.nonempty hF.1) (hPQ (hGP hxG)) hxF
  refine ⟨H, ⟨⟨Γ.mem_of_isFace hQ hH.1 hH.2.1, Q, hQ, hGP.trans hPQ, hH.1.subset⟩,
    fun h' => hxH (h' hxG)⟩, hFH, ?_⟩
  have := hH.2.2.2
  omega

end TopComb.GeometricPolyhedralComplex
