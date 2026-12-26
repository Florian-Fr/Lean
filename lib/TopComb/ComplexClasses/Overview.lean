module

public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.ComplexClasses.ConstructibleSpheres
public import TopComb.ComplexClasses.Dimension
public import TopComb.ComplexClasses.FacetCollapses
public import TopComb.ComplexClasses.PLRealizations
public import TopComb.ComplexClasses.SemimodularLattices
public import TopComb.ComplexClasses.ShellingOrders
public import TopComb.ComplexClasses.Strictness

/-!
# Classes of simplicial complexes: definitions, comparisons, examples

Entry point for `TopComb.ComplexClasses`. The folder complements the theory of nonevasive,
vertex-decomposable, shellable and constructible complexes (`TopComb.Evasive`,
`TopComb.ConstructibleComplexes`) and of Cohen–Macaulay complexes (`TopComb.CohenMacaulay`) by other
descriptions of these classes, which are in use in the literature, and by examples.

* `TopComb.ComplexClasses.FacetCollapses`: shellable complexes are the complexes that can be reduced
  to a simplex by `(k, d)`-collapses;
* `TopComb.ComplexClasses.ShellingOrders`: shellings in terms of the intersections of facets and of
  boundary complexes;
* `TopComb.ComplexClasses.Dimension`: the recursion for constructible complexes and the conditions
  for Cohen–Macaulay complexes in terms of the dimension, with `dim ∅ = -1`;
* `TopComb.ComplexClasses.ConnectedLinks`: complexes with connected links are pure and strongly
  connected;
* `TopComb.ComplexClasses.ConstructibleSpheres`: constructible triangulations of spheres are
  combinatorial spheres;
* `TopComb.ComplexClasses.PLRealizations`: whether the space of a geometric complex is a piecewise
  linear ball or sphere depends only on the abstract complex;
* `TopComb.ComplexClasses.SemimodularLattices`: finite semimodular lattices are shellable and
  homotopy Cohen–Macaulay;
* `TopComb.ComplexClasses.Strictness`: a nonevasive complex that is not a cone, a contractible pure
  complex that is not constructible, and the projective plane with six vertices, whose homology and
  whose Cohen–Macaulay property depend on the coefficients.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Section 11.
-/

public section
