module

public import TopComb.ConnectedMaps.NerveTheorem
public import TopComb.Connectivity.NerveConn

/-!
# Connectivity versions of the fiber theorem and of the nerve theorem

The fiber theorem and the nerve theorem of Section 10 of A. Björner, *Topological methods*, Handbook
of Combinatorics, Elsevier, 1995, compare homotopy types under the assumption that all fibers, or
all intersections, are contractible (`TopComb.Carriers.Overview`). This folder contains the versions
in which these spaces are only highly connected. The conclusion is that a map is `n`-connected
(`ContinuousMap.IsNConnected`): it induces isomorphisms on the homotopy groups `π_j` for `j < n` and
surjections for `j = n`. Complexes, posets and coverings may be infinite, in all universes.

In the statements `IsConnBelow n` is `(n - 1)`-connectedness. For `k`-connected fibers put
`n = k + 1`.

## Connected maps

* `TopComb.ConnectedMaps.HomotopyGroups`: `bijective_map_of_isNConnected` and
  `homotopyGroupMulEquiv`, the isomorphisms of homotopy groups that an `n`-connected map induces.
  An `n`-connected map preserves and reflects `(n - 1)`-connectedness
  (`TopComb.isConnBelow_iff_of_isNConnected`).
* `TopComb.ConnectedMaps.Criterion`: the carrier criterion `isNConnected_poly_of_carriers` for the
  inclusion of a subcomplex, and its form `isNConnected_poly_fullSub_of_vertexSets` for a full
  subcomplex.

## Fibers

* `TopComb.ConnectedMaps.Fibers`: the fiber theorem `isNConnected_realizationMap_of_isConnBelow_Ici`
  for simplicial maps to a poset, `isNConnected_orderComplexMap_of_isConnBelow_Ici` for
  order-preserving maps, and `isNConnected_realizationMap_of_isConnBelow_preimage` for simplicial
  maps between complexes.
* `TopComb.ConnectedMaps.Relations`: subposets (`isNConnected_subtype_of_isConnBelow_Ici`) and
  relations between two posets (`isConnBelow_iff_of_relation`, `exists_isNConnected_of_relation`).

## Unions

* `TopComb.ConnectedMaps.Gluing`: unions of two or of finitely many subcomplexes
  (`isConnBelow_poly_sup`, `isConnBelow_poly_biSup`).
* `TopComb.ConnectedMaps.NerveTheorem`: the nerve theorems
  `exists_isNConnected_nerve_of_isLowerSet` for posets, `exists_isNConnected_nerve_of_cover` for
  simplicial complexes, and `exists_isNConnected_nerve_of_subcomplexes` for regular CW complexes.

The examples treat coverings by connected and by simply connected subcomplexes.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopologicalSpace TopComb.Nerve

namespace TopComb.ConnectedMaps

/-- Let a simplicial complex be the union of a family of connected subcomplexes, which may be
infinite. The complex is connected if and only if the nerve of the family is connected. No
assumption on the intersections is needed. -/
example {V ι : Type*} (K : AbstractSimplicialComplex V) (A : ι → PreAbstractSimplicialComplex V)
    (hA : ∀ i, A i ≤ K.toPreAbstractSimplicialComplex) (hne : ∀ i, (A i).faces.Nonempty)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ A i) (h : ∀ i, PathConnectedSpace (Poly (A i))) :
    PathConnectedSpace K.Realization ↔
      PathConnectedSpace (nerve (fun i => (A i).faces) hne).Realization := by
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_cover K A hA hne hcover (n := 1)
    fun J hJ ⟨σ, hσ⟩ => by
      have hσJ : σ ∈ ⨅ i ∈ J, A i := Nerve.mem_iInf_finset.2
        ⟨((A _).isRelLowerSet_faces (mem_iInter₂.1 hσ _ hJ.choose_spec)).1,
          fun i hi => mem_iInter₂.1 hσ i hi⟩
      obtain hJ1 | hJ1 : J.card = 1 ∨ 2 ≤ J.card := by have := hJ.card_pos; omega
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hJ1
        have hi : ⨅ j ∈ ({i} : Finset ι), A j = A i := SetLike.ext fun τ => by
          rw [Nerve.mem_iInf_finset]
          simpa using fun hτ : τ ∈ A i => ((A i).isRelLowerSet_faces hτ).1
        rw [hi, hJ1]
        exact (isConnBelow_one_iff _).2 ⟨inferInstance, h i⟩
      · rw [show 1 + 1 - J.card = 0 by omega, isConnBelow_zero]
        exact NerveConn.nonempty_poly_of_mem hσJ
  have key := isConnBelow_iff_of_isNConnected hf le_rfl
  rw [isConnBelow_one_iff, isConnBelow_one_iff] at key
  exact ⟨fun hK => (key.1 ⟨inferInstance, hK⟩).2, fun hN => (key.2 ⟨inferInstance, hN⟩).2⟩

/-- Let a simplicial complex be the union of a family of simply connected subcomplexes such that
every nonempty intersection of two of them is connected. Then the complex and the nerve of the
family have isomorphic fundamental groups. The hypothesis is stated as in the nerve theorem: a
nonempty intersection of `t` members is `(2 - t)`-connected. -/
example {V ι : Type*} (K : AbstractSimplicialComplex V) (A : ι → PreAbstractSimplicialComplex V)
    (hA : ∀ i, A i ≤ K.toPreAbstractSimplicialComplex) (hne : ∀ i, (A i).faces.Nonempty)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ A i)
    (h : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i).faces).Nonempty →
      IsConnBelow (3 - J.card) (Poly (⨅ i ∈ J, A i))) (x : K.Realization) :
    ∃ y : (nerve (fun i => (A i).faces) hne).Realization,
      Nonempty (HomotopyGroup (Fin 1) K.Realization x ≃* HomotopyGroup (Fin 1)
        (nerve (fun i => (A i).faces) hne).Realization y) := by
  obtain ⟨f, hf⟩ := exists_isNConnected_nerve_of_cover K A hA hne hcover (n := 2) h
  exact ⟨f x, ⟨homotopyGroupMulEquiv hf (k := 0) (by omega) x⟩⟩

end TopComb.ConnectedMaps
