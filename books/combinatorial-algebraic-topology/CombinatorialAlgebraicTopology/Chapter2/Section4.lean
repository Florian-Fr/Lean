module

public import TopComb.CW.FiniteSubcomplex

/-!
# Chapter 2, Section 4: CW complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.4, p. 34.

A CW complex is a Hausdorff space `X` with a structure `CWComplex (Set.univ : Set X)` of Mathlib,
that is with characteristic maps of its cells. A subcomplex is a closed union of open cells.
-/

@[expose] public section

open Set Topology Topology.RelCWComplex

namespace CombinatorialAlgebraicTopology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Proposition 2.52** (p. 34). A compact subspace of a CW complex is contained in a finite
subcomplex. -/
theorem proposition_2_52 [CWComplex (univ : Set X)] {K : Set X} (hK : IsCompact K) :
    ∃ E : Subcomplex (univ : Set X), RelCWComplex.Finite (E : Set X) ∧ K ⊆ E :=
  TopComb.exists_finite_subcomplex_of_isCompact hK (subset_univ K)

/-- **Proposition 2.52** (p. 34) for a complex `C` in a space `X` that is obtained from a closed
subspace `D` by attaching cells: a compact subset of `C` lies in the union of `D` with finitely many
cells that form a subcomplex. -/
theorem proposition_2_52_relative {C D : Set X} [RelCWComplex C D] {K : Set X} (hK : IsCompact K)
    (hKC : K ⊆ C) : ∃ E : Subcomplex C, RelCWComplex.Finite (E : Set X) ∧ K ⊆ E :=
  TopComb.exists_finite_subcomplex_of_isCompact hK hKC

end CombinatorialAlgebraicTopology
