module

public import TopComb.Hom.Bridge
public import TopComb.Hom.EdgeNeighborhood
public import TopComb.Hom.Fold
public import TopComb.Nerve.Polyhedron

/-!
# Folds and neighbourhood complexes for the spaces of Hom complexes

The space `Hom(r, s)` is homeomorphic to the realization of the order complex of the poset of its
cells. This file states some results on order complexes for the spaces themselves.

* `HomComplex.HomSp.nonempty_homotopyEquiv_of_foldRetraction`: a fold of `s`, or more generally a
  `FoldRetraction` onto `s'`, gives a homotopy equivalence `Hom(r, s') ≃ Hom(r, s)`.
* `HomComplex.HomSp.nonempty_homotopyEquiv_neighborhood`: for a symmetric relation `s` the space
  `Hom(K₂, s)` is homotopy equivalent to the neighbourhood complex of `s`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 18.22, p. 323;
  Proposition 18.3, p. 310.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.HomComplex.HomSp

variable {V W W' : Type} [Fintype W] [Fintype W'] {s : W → W → Prop} {s' : W' → W' → Prop}

/-- **Folds in the second argument.** If `s'` is a fold of `s`, or more generally if there is a
`FoldRetraction` of `s` onto `s'`, then `Hom(r, s')` and `Hom(r, s)` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_foldRetraction [Finite V] (r : V → V → Prop) {i : s' →r s}
    {f : s →r s'} (h : FoldRetraction i f) : Nonempty (HomSp r s' ≃ₕ HomSp r s) := by
  classical
  have e := (h.closureRetraction_map r).homotopyRetraction.homotopyEquiv
  exact ⟨((realizationHomeomorph r s').symm.toHomotopyEquiv.trans e.symm).trans
    (realizationHomeomorph r s).toHomotopyEquiv⟩

/-- **Edges and the neighbourhood complex.** For a symmetric relation `s` on a finite set the space
`Hom(K₂, s)` is homotopy equivalent to the neighbourhood complex of `s`. -/
theorem nonempty_homotopyEquiv_neighborhood (s : W → W → Prop) [Std.Symm s] :
    Nonempty (HomSp (⊤ : SimpleGraph (Fin 2)).Adj s ≃ₕ Nerve.Poly (relNeighborhoodPre s)) := by
  obtain ⟨e⟩ := (HomCell.sameSimpleHomotopyType_edge s).nonempty_homotopyEquiv
  exact ⟨((realizationHomeomorph _ s).symm.toHomotopyEquiv.trans
    (Nerve.realizationHomeomorph _).toHomotopyEquiv).trans e⟩

end TopComb.HomComplex.HomSp
