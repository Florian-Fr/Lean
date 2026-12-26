module

public import TopComb.LatticeComplements.AtomExample
public import TopComb.LatticeComplements.ComplementingChains
public import TopComb.LatticeComplements.GeneralFormula

/-!
# Complements in lattices

Let `L` be a bounded lattice, possibly infinite, and let `L̄` be the poset of all elements different
from `⊥` and `⊤`. The homotopy complementation theorem of A. Björner and J. W. Walker is in
`TopComb.Carriers.Lattices`. This folder contains two supplements, from the remarks after Theorem
10.15 of A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995.

**Complementing chains** (L. Lovász, A. Schrijver). If `L̄` is not contractible, then every finite
chain `x 0 ≤ x 1 ≤ ⋯` in `L̄` has a complementing chain `y 0 ≥ y 1 ≥ ⋯`.

* `TopComb.LatticeComplements.exists_antitone_isCompl`: the statement.
* `TopComb.LatticeComplements.exists_antitone_isCompl_atoms`: if every element different from `⊥`
  lies above an atom, then the elements `y i` can be chosen as joins of finitely many atoms.
* `TopComb.LatticeComplements.exists_antitone_isCompl_mem`: the general form, with elements `y i`
  from a set of elements that is closed under joins.
* `TopComb.LatticeComplements.exists_isAtom_forall_isCompl_not_isLUB`: for joins of atoms the
  existence of one atom is not sufficient.

**The homotopy complementation formula without the antichain condition.** The order complex of `L̄`
is homotopy equivalent to a quotient space of a wedge of spaces that are indexed by the pairs
`x ≤ y` of complements of an element.

* `TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPieces`: the formula.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_complementPiece`: the summands are homotopy
  equivalent to suspensions of joins.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_intervalPieces`: the formula for a subset of a
  poset with contractible complement.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_gluedWedge`: a complex that is covered by
  overlapping pieces, relative to a contractible subcomplex.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_piece`: the quotient of a contractible complex
  by a subcomplex is homotopy equivalent to the suspension of the subcomplex.

The file `TopComb.LatticeComplements.BasedQuotient` contains pointed quotient spaces `X / A` and
wedges of arbitrary families of pointed spaces.
-/

public section

namespace TopComb.LatticeComplements

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

/-- **An example.** Let `x ≤ y` be two elements of a finite lattice, different from `⊥` and `⊤`. If
the poset of the elements different from `⊥` and `⊤` is not contractible, then there are
complements `x'` of `x` and `y'` of `y` with `y' ≤ x'` that are joins of atoms. -/
example {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x y : L} (hx : x ≠ ⊥) (hxy : x ≤ y)
    (hy : y ≠ ⊤) (h : ¬ ContractibleSpace (Poly (fullSub
      (orderComplex L).toPreAbstractSimplicialComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤}))) :
    ∃ x' y' : L, y' ≤ x' ∧ IsCompl x x' ∧ IsCompl y y' ∧
      (∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ x' = s.sup id) ∧
      ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ y' = s.sup id := by
  obtain ⟨w, hw, h⟩ := exists_antitone_isCompl_atoms h (x := ![x, y])
    (by simpa [Fin.monotone_iff_le_succ] using hxy) (by
      refine Fin.forall_fin_two.2 ⟨⟨hx, fun h => hy (top_unique (h ▸ hxy))⟩,
        fun h => hx (bot_unique (h ▸ hxy)), hy⟩)
  exact ⟨w 0, w 1, hw zero_le_one, (h 0).1, (h 1).1, (h 0).2, (h 1).2⟩

end TopComb.LatticeComplements
