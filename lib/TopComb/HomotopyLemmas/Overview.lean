module

public import TopComb.HomotopyLemmas.BipartiteRelation
public import TopComb.HomotopyLemmas.ComparableMaps
public import TopComb.HomotopyLemmas.ContractibleSubcomplex
public import TopComb.HomotopyLemmas.Paracompact

/-!
# Lemmas on homotopy types of complexes

Supplements to `TopComb.Carriers`, from Section 10 of A. Björner, *Topological methods*, Handbook of
Combinatorics, Elsevier, 1995. All complexes may be infinite.

* `TopComb.HomotopyLemmas.exists_homotopyEquiv_quotient_poly` and
  `exists_homotopyEquiv_quotient_subcomplex`: collapsing a contractible subcomplex of a simplicial
  complex, or of a CW complex, is a homotopy equivalence.
* `TopComb.HomotopyLemmas.exists_homotopyEquiv_inclusion_sup`: if `A` and `A ∩ B` are contractible,
  then the inclusion of `B` into `A ∪ B` is a homotopy equivalence.
* `TopComb.HomotopyLemmas.nonempty_homotopyEquiv_of_bipartite`: Dowker's theorem on the two
  complexes of a relation, with elements that are related to no other element allowed.
* `TopComb.HomotopyLemmas.paracompactSpace_of_cwComplex` and `paracompactSpace_realization`: CW
  complexes and realizations of simplicial complexes are paracompact.
* `TopComb.HomotopyLemmas.nonempty_homotopyEquiv_nerve_of_isOpen` and
  `nonempty_homotopyEquiv_nerve_of_triangulable`: the nerve theorem for open covers of CW complexes
  and of triangulable spaces.
* `TopComb.HomotopyLemmas.exists_comparable_not_homotopic`: two simplicial maps into an order
  complex with comparable values at every vertex that are not homotopic.
-/
