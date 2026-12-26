module

public import TopComb.PersistenceModules.Examples
public import TopComb.PersistenceModules.SimplicialComparison
public import TopComb.PersistenceModules.Uniqueness

/-!
# Persistence modules and barcodes

This module collects the results on persistence modules over a field, their barcodes, and the
barcodes of filtered simplicial complexes.

**Persistence modules.** A persistence module over a field `k` with a linearly ordered index set `P`
is a functor `V : P ⥤ ModuleCat k`. It is pointwise finite-dimensional
(`TopComb.PersistenceModules.IsPointwiseFinite`) if all vector spaces `V_t` have finite dimension.

* An interval decomposition (`TopComb.PersistenceModules.IntervalDecomposition V I`) consists of a
  basis of every `V_t` that is indexed by the bars `I a` that contain `t`, such that the structure
  maps preserve the basis vectors of a bar as long as the bar lasts. The family `I` is a barcode of
  `V`. Equivalently, `V` is isomorphic to the direct sum `barcodeModule k I` of interval modules
  (`TopComb.PersistenceModules.nonempty_intervalDecomposition_iff`).
* The endomorphism ring of an interval module is the field `k`, so it is local
  (`TopComb.PersistenceModules.intervalModuleEndEquiv`).
* The rank of `V_s → V_t` is the number of the bars that contain `s` and `t`
  (`TopComb.PersistenceModules.IntervalDecomposition.finrank_range_structureMap`).

**Decomposition and uniqueness.**

* `TopComb.PersistenceModules.exists_intervalDecomposition`: every pointwise finite-dimensional
  persistence module over a linear order has an interval decomposition (W. Crawley-Boevey). The
  canonical barcode is `TopComb.PersistenceModules.barcode`.
* `TopComb.PersistenceModules.IntervalDecomposition.exists_equiv`: any two barcodes of a persistence
  module agree up to a bijection of the nonempty bars, without finiteness assumptions.
* `TopComb.PersistenceModules.nonempty_iso_iff_barMultiplicity_eq`: pointwise finite-dimensional
  persistence modules are classified by the multiplicities of the intervals.
* `TopComb.PersistenceModules.HasCriticalValues.eq_Ico_or_eq_Ici` and
  `TopComb.PersistenceModules.HasCriticalValues.nonempty_iso_iff_rankMap_eq`: if there are finitely
  many critical values, the bars are half-open intervals between critical values, and a pointwise
  finite-dimensional module of this kind is determined by the ranks of the structure maps.

**Distances.** For persistence modules over the real line there are the interleaving distance
(`TopComb.PersistenceModules.realInterleavingDist`) and, for their barcodes, the bottleneck distance
(`TopComb.PersistenceModules.bottleneckDist`), an infimum over partial matchings of the bars.

* `TopComb.PersistenceModules.exists_isBarMatching_of_interleaving`: algebraic stability; a
  `δ`-interleaving gives a `δ`-matching of the barcodes.
* `TopComb.PersistenceModules.interleavingDist_eq_bottleneckDist`: the isometry theorem; the two
  distances agree for pointwise finite-dimensional persistence modules.

**Persistent homology.**

* `TopComb.PersistenceModules.homologyBarcode_weightSublevel`: the barcode of a filtered finite
  simplicial complex is finite and consists of half-open intervals between weights of simplices.
* `TopComb.PersistenceModules.nonempty_simplexDecomposition`: modulo two, the bars are given by the
  pairing of simplices.
* `TopComb.PersistenceModules.homologyModuleIso`: modulo two, the persistent homology of the
  realizations is isomorphic to the persistent homology of the simplicial chain complexes.
* `TopComb.PersistenceModules.bottleneckDist_weightSublevel_le` and
  `TopComb.PersistenceModules.bottleneckDist_sublevel_le`: the barcodes of the sublevel filtrations
  of two functions have at most the distance of the functions.
* `TopComb.PersistenceModules.bottleneckDist_rips_le`,
  `TopComb.PersistenceModules.bottleneckDist_cech_le` and
  `TopComb.PersistenceModules.bottleneckDist_ambientCech_le`: stability of the barcodes of the
  Vietoris–Rips and Čech filtrations of finite metric spaces for the Gromov–Hausdorff and the
  Hausdorff distance.

**Examples.**

* The interval modules of `[0, 6)` and `[1, 8)` have interleaving distance `2`
  (`TopComb.PersistenceModules.interleavingDist_Ico_Ico`).
* An edge whose vertices appear at `0` and whose 1-simplex appears at `1` has the barcode `[0, ∞)`,
  `[0, 1)` in degree zero (`TopComb.PersistenceModules.nonempty_edgeDecomposition`). The example
  below reads off the number of components at the scales `0` and `1`.
-/

@[expose] public section

open Module Set

namespace TopComb.PersistenceModules

/-- The edge has two components at scale `0` and one component at scale `1`. -/
example : finrank (ZMod 2)
      ((edgeComplex.persistentHomologyDiagram isFaceMonotone_edgeWeight 0).obj 0) = 2 ∧
    finrank (ZMod 2)
      ((edgeComplex.persistentHomologyDiagram isFaceMonotone_edgeWeight 0).obj 1) = 1 := by
  classical
  obtain ⟨D⟩ := nonempty_edgeDecomposition
  constructor
  · rw [finrank_eq_card_basis (D.basis 0), Fintype.card_subtype, Finset.card_eq_two]
    exact ⟨0, 1, by decide, by ext a; fin_cases a <;> simp⟩
  · rw [finrank_eq_card_basis (D.basis 1), Fintype.card_subtype, Finset.card_eq_one]
    exact ⟨0, by ext a; fin_cases a <;> simp⟩

end TopComb.PersistenceModules
