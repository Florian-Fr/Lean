module

public import TopComb.LexShelling.BruhatLabeling
public import TopComb.LexShelling.KEqualBetti
public import TopComb.LexShelling.Semimodular
public import TopComb.LexShelling.SimplicialComplexes
public import TopComb.LexShelling.WeakOrder

/-!
# CL-shellability, recursive atom orderings and applications

EL-labelings of posets and acyclic categories, and the shellings that they give, are in the files of
`TopComb.Shelling`. The present files contain the second part of the theory of lexicographic
shellability of A. Björner and M. L. Wachs, for posets that need not be graded.

## CL-labelings

* `TopComb.LexShelling.RootedLabeling`, `TopComb.LexShelling.IsCLLabeling`: the label of a step may
  depend on a chain below it. EL-labelings are the special case without this dependence
  (`TopComb.LexShelling.isCLLabeling_ofArrowLabeling`).
* `TopComb.LexShelling.IsCLLabeling.isNonpureShellable_orderComplex`,
  `TopComb.LexShelling.IsCLLabeling.nonempty_homotopyEquiv_sphereWedge`: **the order complex is
  shellable and homotopy equivalent to a wedge of spheres, one for each falling chain.** The Betti
  numbers and the Möbius function are in
  `TopComb.LexShelling.IsCLLabeling.finrank_reducedCellCohomology` and
  `TopComb.LexShelling.IsCLLabeling.mu_bot_top`; the theorems with `Ioo` in their names are about
  open intervals.

## Recursive atom orderings

* `TopComb.LexShelling.exists_isRecursiveAtomOrder_iff`: **a finite poset has a recursive atom
  ordering if and only if it has a CL-labeling.**
* `TopComb.LexShelling.IsCLShellable.Icc`, `TopComb.LexShelling.isCLShellable_prod_iff`: intervals
  and products.
* `TopComb.LexShelling.isTotallySemimodular_iff`: a finite graded poset is totally semimodular if
  and only if every order of the atoms of every upper interval is recursive.
* `TopComb.LexShelling.isRecursiveAtomOrder_facets_iff`: an order of the facets of a finite
  simplicial complex is a shelling if and only if it is a recursive atom ordering of the dual of the
  poset of the faces.

## Applications

* `TopComb.LexShelling.isCLLabeling_bruhatLabeling`: the CL-labeling of the dual Bruhat order.
* `TopComb.WeakOrder.contractibleSpace_Ioo`, `TopComb.WeakOrder.nonempty_homotopyEquiv_sphere_Ioo`:
  **the nonempty open intervals of the weak order** of a Coxeter group are contractible or homotopy
  equivalent to spheres (A. Björner). The Möbius function is in `TopComb.WeakOrder.mu_eq_ite`.
* `TopComb.LexShelling.KEqualPartition.nonempty_homotopyEquiv_sphereWedge`: **the k-equal partition
  lattice** of `n` points, without `⊥` and `⊤`, is for `3 ≤ k < n` homotopy equivalent to a wedge of
  spheres of the dimensions `n - 3 - t (k - 2)` (A. Björner and V. Welker), and the numbers of these
  spheres.

## Examples

* The lattice of the subsets of a finite set is CL-shellable.
* The 3-equal partition lattice of five elements consists of `⊥`, `⊤`, the ten partitions with a
  block of three elements and two singletons, and the five partitions with a block of four elements
  and a singleton. The order complex of the elements different from `⊥` and `⊤` is a graph with 15
  vertices and 20 edges that is homotopy equivalent to a wedge of six circles.
* The 3-equal partition lattice of six elements is not pure: the order complex is homotopy
  equivalent to a wedge of ten circles and ten 2-spheres.
-/

@[expose] public section

namespace TopComb.LexShelling

/-- The lattice of the subsets of a set with four elements is CL-shellable. -/
example : IsCLShellable (Finset (Fin 4)) := (isCLShellable_and_dual_of_isModularLattice _).1

/-- The Betti numbers of the 3-equal partition lattices of five and six elements. -/
example : kEqualBetti 3 1 5 = 6 ∧ kEqualBetti 3 1 6 = 10 ∧ kEqualBetti 3 2 6 = 10 := by decide

section ThreeEqual

open CategoryTheory KEqualPartition

local instance : Fact (3 ≤ Fintype.card (Fin 6)) := ⟨by decide⟩

/-- The first two Betti numbers of the 3-equal partition lattice of six elements are ten. -/
example : Nonempty (Set.Ioo (⊥ : KEqualPartition (Fin 6) 3) ⊤) ∧
    ∀ [Nonempty (Set.Ioo (⊥ : KEqualPartition (Fin 6) 3) ⊤)],
      Module.finrank ℚ (reducedCellCohomology ℚ ℚ
        (nerve (Set.Ioo (⊥ : KEqualPartition (Fin 6) 3) ⊤)) 1) = 10 ∧
      Module.finrank ℚ (reducedCellCohomology ℚ ℚ
        (nerve (Set.Ioo (⊥ : KEqualPartition (Fin 6) 3) ⊤)) 2) = 10 :=
  ⟨nonempty_Ioo (by norm_num) (by decide), fun {_} =>
    ⟨finrank_reducedCellCohomology le_rfl ℚ (t := 2) (by decide),
      finrank_reducedCellCohomology le_rfl ℚ (t := 1) (by decide)⟩⟩

end ThreeEqual

end TopComb.LexShelling
