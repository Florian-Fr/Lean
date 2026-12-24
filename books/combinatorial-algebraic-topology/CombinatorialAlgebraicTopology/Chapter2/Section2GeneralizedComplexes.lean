module

public import TopComb.Trisp.GeneralizedSpace

/-!
# Chapter 2, Section 2: Generalized simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.2, p. 27.

A generalized simplicial complex with vertex set `V` is `GeneralizedComplex V`: a set of cells with
the face relation and the vertex sets of the cells. Its space `K.Space` is glued from the simplices
of the cells; `GeneralizedComplex.cellPoint σ` is the characteristic map of the cell `σ`.
-/

@[expose] public section

open TopComb TopComb.GeneralizedComplex Convexity

namespace CombinatorialAlgebraicTopology

universe u

variable {V : Type u} (K : GeneralizedComplex V)

/-- **Definition 2.41** (p. 27), the cells are simplices: the faces of a cell `τ`, with the face
relation, are the nonempty subsets of the vertex set of `τ`, with inclusion. -/
theorem definition_2_41 (τ : K.Cell) :
    ∃ e : Set.Iic τ ≃o {s : Finset V // s.Nonempty ∧ s ⊆ K.vert τ},
      ∀ σ, (e σ : Finset V) = K.vert σ.1 := ⟨K.facesOrderIso τ, fun _ => rfl⟩

/-- **Definition 2.41** (p. 27), the space: it is covered by the simplices of the cells, every
characteristic map is continuous and injective, the characteristic map of a face `σ` of `τ` is the
restriction of the one of `τ`, and a map out of the space is continuous if it is continuous on every
cell. -/
theorem definition_2_41_space :
    (∀ z : K.Space, ∃ σ t, cellPoint (K := K) σ t = z) ∧
    (∀ σ : K.Cell, Continuous (cellPoint σ) ∧ Function.Injective (cellPoint σ)) ∧
    (∀ {σ τ : K.Cell} (h : σ ≤ τ) (t : StdSimplex ℝ (K.vert σ)),
      cellPoint τ (t.map (Set.inclusion (K.vert_mono h))) = cellPoint σ t) ∧
    ∀ {Z : Type*} [TopologicalSpace Z] (g : K.Space → Z),
      Continuous g ↔ ∀ σ : K.Cell, Continuous fun t => g (cellPoint σ t) := by
  refine ⟨fun z => ?_, fun σ => ⟨continuous_cellPoint σ, injective_cellPoint σ⟩,
    fun h t => cellPoint_map h t,
    fun g => ⟨fun h σ => h.comp (continuous_cellPoint σ), fun h => ?_⟩⟩
  · obtain ⟨⟨σ, t⟩, rfl⟩ := Quot.exists_rep z
    exact ⟨σ, t, rfl⟩
  · exact continuous_coinduced_dom.mpr (continuous_sigma h)

/-- The text after **Definition 2.41** (p. 27): the complex with two vertices and two edges
connecting these vertices is not isomorphic to an abstract simplicial complex. -/
theorem definition_2_41_example {W : Type} (L : AbstractSimplicialComplex W) :
    IsEmpty (twoEdges.Iso (GeneralizedComplex.ofComplex L)) := isEmpty_iso_twoEdges L

end CombinatorialAlgebraicTopology
