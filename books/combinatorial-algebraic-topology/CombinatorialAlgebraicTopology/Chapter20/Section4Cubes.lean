module

public import CombinatorialAlgebraicTopology.Chapter20.Section4
public import TopComb.HomPlus.CircularCubes

/-!
# Chapter 20, Section 4: the two descriptions of `Φ_{m,n,g}`

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 20.4.1, p. 358.

The complex `Φ_{m,n,g}` is given by its cubes with the facet relation in `definition_20_13`, and by
the partially ordered set `CircularCell m n g` of its cells in Proposition 20.17. Here the two
descriptions are compared.
-/

@[expose] public section

open TopComb.TorusFront TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

/-- **Definition 20.13** (p. 358): the cells of `Φ_{m,n,g}` in the two descriptions are the same
collections of sets, for `n ≥ 2` and `g ≥ 1`, and `m ≥ 2` or `g < n`. The dimensions agree, and the
facets of a cell `d` are the cells `c ≤ d` with the dimension one less. The circle has `n = k + 1`
points. -/
theorem definition_20_13_cells {k m g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ k) :
    ∃ e : CircularCell m (k + 1) g ≃ definition_20_13 m (k + 1) g,
      (∀ c, (e c).1 = c.sets ∧ cubeDim (e c).1 = c.dim) ∧
      ∀ c d, IsCubeFacet (e c).1 (e d).1 ↔ c ≤ d ∧ c.dim + 1 = d.dim :=
  ⟨circularCellEquiv hk hg h, fun _ => ⟨rfl, rfl⟩, isCubeFacet_circularCellEquiv_iff hk hg h⟩

end CombinatorialAlgebraicTopology
