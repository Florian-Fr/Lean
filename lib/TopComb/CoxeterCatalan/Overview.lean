module

public import TopComb.Buildings.GeneralLinear
public import TopComb.CoxeterCatalan.ClusterTypeA
public import TopComb.CoxeterCatalan.Compatibility
public import TopComb.CoxeterCatalan.DualPresentation
public import TopComb.CoxeterCatalan.RankTwo
public import TopComb.CoxeterCatalan.TypeA

/-!
# Noncrossing partitions and cluster complexes of finite reflection groups: overview

A finite reflection group `W` has two families of objects that are counted by its Catalan number:
the noncrossing partitions, which are the elements below a Coxeter element `c` in the absolute
order, and the clusters, which are the facets of a simplicial sphere. The general formula for this
number is not proved here; see `card_Iic_permCoxeterSystem` and `card_Iic_pair` for the numbers of
noncrossing partitions in two cases. For the symmetric group the two families are the noncrossing
partitions of a set and the triangulations of a polygon. This folder treats both for all finite
reflection groups and for all Coxeter elements, without the classification. It uses
the reflections of `TopComb.Arrangement`, the subword complexes of
`TopComb.SubwordComplexes.Overview` and the lexicographic shellability of `TopComb.LexShelling`.

## Reflection length and the absolute order

* `movedRank`, `AbsLE` (`TopComb.CoxeterCatalan.MovedSpace`): the dimension of the moved space
  `im (g - 1)` of an isometry, and the order `AbsLE g h` of the orthogonal group.
  `absLE_iff_movedSpace_le`, `OrthogonalOrder.iicOrderIso`: **an element below `h` is determined by
  its moved space, or by its fixed space** (T. Brady and C. Watt).
* `IsReflectionGroup.isLeast_movedRank`, `IsReflectionGroup.length_eq_iff`
  (`TopComb.CoxeterCatalan.ReflectionLength`): **Carter's lemma**: the reflection length is the
  codimension of the fixed space, and a product of reflections is a shortest one if and only if the
  roots are linearly independent.
* `exists_isOrthogonalRep` (`TopComb.CoxeterCatalan.OrthogonalRep`): every finite Coxeter system is
  a finite reflection group. `AbsolutePoset cs` (`TopComb.CoxeterCatalan.AbsolutePoset`) is the
  absolute order of a Coxeter system.

## Noncrossing partitions

`NC W c` is the interval `[1, c]` of the absolute order of a reflection group, and
`Set.Iic (AbsolutePoset.of cs c)` is the same interval for a Coxeter system.

* `NC.kreweras`, `NC.gradeOrder`, `NC.iccOrderIso`: **the interval is self-dual** by the Kreweras
  complement and graded, and its intervals are of the same form.
* `IsCoxeterElement.lattice` (`TopComb.CoxeterCatalan.Lattice`), `AbsolutePoset.lattice`: **the
  noncrossing partitions of a Coxeter element are a lattice** (D. Bessis; T. Brady and C. Watt).
* `IsSimpleList.isELLabeling_rootLabel`, `IsCoxeterElement.isShellable_orderComplex`,
  `IsCoxeterElement.nonempty_homotopyEquiv_sphereWedge` (`TopComb.CoxeterCatalan.Shelling`):
  **the lattice is lexicographically shellable** (C. Athanasiadis, T. Brady and C. Watt), and its
  proper part is a wedge of spheres whose number is the absolute value of the Möbius function.
* `nonempty_orderIso_noncrossingPartition`, `card_Iic_permCoxeterSystem`
  (`TopComb.CoxeterCatalan.TypeA`): for the symmetric group the lattice is the one of the
  noncrossing partitions of a set, and its number of elements is a Catalan number.

## Cluster complexes

* `sortingWord` (`TopComb.CoxeterCatalan.SortingWord`): the sorting word of an element.
* `clusterComplex`, `multiclusterComplex` (`TopComb.CoxeterCatalan.ClusterComplex`): the subword
  complexes of the words `c w₀(c)` and `cᵏ w₀(c)`.
  `isCombinatorialSphere_multiclusterComplex`, `isVertexDecomposable_multiclusterComplex`: **they
  are vertex decomposable spheres** for `k ≥ 1` and at least one simple reflection (C. Ceballos,
  J.-P. Labbé and C. Stump).
* `IsOrthogonalRep.exists_mem_clusterComplex_iff` (`TopComb.CoxeterCatalan.ClusterRoots`): **the
  vertices of the cluster complex are the almost positive roots, and the faces are the sets of
  pairwise compatible ones.** `IsOrthogonalRep.eq_isCompatible_of_recursion`
  (`TopComb.CoxeterCatalan.Compatibility`) characterizes the compatibility by the recursion of
  N. Reading. `mem_clusterComplex_iff_forall_pair`: cluster complexes are flag complexes.
* `IsSimpleList.exists_isClusterList`, `IsSimpleList.isClusterList_unique`
  (`TopComb.CoxeterCatalan.ClusterFan`): every vector of the positive cone is in the relative
  interior of exactly one cone of pairwise compatible positive roots.
* `exists_dissectionComplex_eq_map`, `exists_multitriangulationComplex_eq_map`
  (`TopComb.CoxeterCatalan.ClusterTypeA`): for the symmetric group and the Coxeter element
  `s₀ s₁ ⋯ s_r` the cluster complex is the complex of the dissections of a polygon, and the
  multi-cluster complexes are the complexes of the multitriangulations.

## The dihedral groups

* `card_Iic_pair`, `nonempty_homeomorph_circle_pair` (`TopComb.CoxeterCatalan.RankTwo`): the
  dihedral group with `2 m` elements has `m + 2` noncrossing partitions, and its cluster complex is
  a circle with `m + 2` vertices.
* `card_isReflection`: the number of the reflections is the length of the longest element.

## The dual presentation of the Artin group

* `hurwitzEquiv_map_simple` (`TopComb.CoxeterCatalan.Hurwitz`): **the Hurwitz moves act transitively
  on the shortest factorizations of a Coxeter element into reflections** (P. Deligne; D. Bessis).
* `IsOrthogonalRep.IsLift` (`TopComb.CoxeterCatalan.BraidReflections`): the element of the Artin
  group that belongs to a reflection and a Coxeter element, with
  `IsOrthogonalRep.IsLift.unique` and `IsOrthogonalRep.exists_isLift`.
* `exists_mulEquiv_dualBraidGroup` (`TopComb.CoxeterCatalan.DualPresentation`): **the Artin group
  has a generator for every reflection and the relations `[t] [u] = [t u t] [t]` for `t u ≤ c`** (D.
  Bessis; J. Birman, K. H. Ko and S. J. Lee for the braid groups).

## Example

The last section treats the symmetric group on four elements with the Coxeter element `s₀ s₁ s₂`. It
has fourteen noncrossing partitions, and its cluster complex is a sphere of dimension two with nine
vertices, one for each diagonal of the hexagon. For three elements there are five noncrossing
partitions, and the cluster complex is a pentagon.

## References

* R. W. Carter, *Conjugacy classes in the Weyl group*, Compositio Math. 25 (1972), 1–59.
* D. Bessis, *The dual braid monoid*, Ann. Sci. École Norm. Sup. 36 (2003), 647–683.
* T. Brady, C. Watt, *Non-crossing partition lattices in finite real reflection groups*, Trans.
  Amer. Math. Soc. 360 (2008), 1983–2005.
* C. A. Athanasiadis, T. Brady, C. Watt, *Shellability of noncrossing partition lattices*, Proc.
  Amer. Math. Soc. 135 (2007), 939–949.
* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. of Math. 158 (2003),
  977–1018.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
* C. Ceballos, J.-P. Labbé, C. Stump, *Subword complexes, cluster complexes, and generalized
  multi-associahedra*, J. Algebraic Combin. 39 (2014), 17–51.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex

namespace TopComb.CoxeterCatalan

/-! ### Example: the symmetric groups on three and on four elements -/

/-- The symmetric group on four elements has fourteen noncrossing partitions. -/
theorem card_noncrossing_four :
    Nat.card (Set.Iic (AbsolutePoset.of (permCoxeterSystem 4)
      ((permCoxeterSystem 4).wordProd [0, 1, 2]))) = 14 := by
  rw [card_Iic_permCoxeterSystem (by decide) (by decide), catalan_eq_centralBinom_div]
  decide

/-- The symmetric group on three elements has five noncrossing partitions. -/
theorem card_noncrossing_three :
    Nat.card (Set.Iic (AbsolutePoset.of (permCoxeterSystem 3)
      ((permCoxeterSystem 3).wordProd [0, 1]))) = 5 := by
  rw [card_Iic_permCoxeterSystem (by decide) (by decide), catalan_eq_centralBinom_div]
  decide

/-- The cluster complex of the symmetric group on three elements is a circle with five vertices. -/
theorem clusterComplex_three :
    (multiclusterWord (permCoxeterSystem 3) 1 [0, 1] Fin.revPerm).length = 5 ∧
      Nonempty (Nerve.Poly (clusterComplex (permCoxeterSystem 3) [0, 1] Fin.revPerm) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  constructor
  · rw [length_multiclusterWord (by decide) (by decide), length_revPerm, Nat.card_fin]
    decide
  · exact nonempty_homeomorph_sphere_multiclusterComplex (by decide) (by decide)
      (by rw [Nat.card_fin]) (isLongest_revPerm _)

/-- The cluster complex of the symmetric group on four elements is a sphere of dimension two with
nine vertices. -/
theorem clusterComplex_four :
    (multiclusterWord (permCoxeterSystem 4) 1 [0, 1, 2] Fin.revPerm).length = 9 ∧
      Nonempty (Nerve.Poly (clusterComplex (permCoxeterSystem 4) [0, 1, 2] Fin.revPerm) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  constructor
  · rw [length_multiclusterWord (by decide) (by decide), length_revPerm, Nat.card_fin]
    decide
  · exact nonempty_homeomorph_sphere_multiclusterComplex (by decide) (by decide)
      (by rw [Nat.card_fin]) (isLongest_revPerm _)

end TopComb.CoxeterCatalan
