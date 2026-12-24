module

public import TopComb.Hom.EdgeNeighborhood
public import TopComb.Kneser.CubicalComplex
public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.GaloisCollapse
public import TopComb.Nerve.NeighborhoodComplex

/-!
# The neighbourhood complex of a Kneser graph is a wedge of spheres

For `n ≥ 2k ≥ 2` the neighbourhood complex of the Kneser graph `KG(n, k)` is homotopy equivalent to
a wedge of spheres of dimension `n - 2k`.

* `kneserFaceInsertion`: the maps `Σ ↦ ⋃ Σ` and `S ↦ {A ⊆ S : |A| = k}` form a Galois insertion
  between the face poset of the neighbourhood complex and the poset of the subsets of `Fin n` with
  `k` to `n - k` elements. So the barycentric subdivision of the neighbourhood complex collapses to
  the order complex of this rank-selected Boolean lattice (`collapsesTo_kneserLayer`).
* `kneserBipInsertion`: the same construction for both sides of a complete bipartite subgraph. The
  order complex of the poset `bipCells` of the complete bipartite subgraphs collapses to the order
  complex of the poset `KneserPair n k`, which is dual to the poset of the cells of the cubical
  Kneser complex (`collapsesTo_kneserPair`).
* `nonempty_homotopyEquiv_cubicalKneserComplex`: the neighbourhood complex is homotopy equivalent to
  the cubical Kneser complex, which has dimension `n - 2k`.
* `nonempty_homotopyEquiv_sphereBouquet_kneser`: it is homotopy equivalent to a wedge of
  `KneserPair.sphereCount n k` spheres of dimension `n - 2k`.
* `mem_neighborhoodPre_kneserGraph_two_mul`, `KneserPair.sphereCount_two_mul`: for `n = 2k` the
  neighbourhood complex consists of `(2k).choose k` points, and the number of spheres is
  `(2k).choose k - 1`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 17.28 and Definition
  17.29, pp. 304–305.
-/

@[expose] public section

open Finset OrderDual
open TauCeti.SetLike TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

open KneserPair RankSelected

variable {n k : ℕ}

/-! ### The union of a set of vertices -/

/-- The vertices of the Kneser graph that are contained in `S`. -/
def kneserSubsets (k : ℕ) (S : Finset (Fin n)) : Finset {s : Finset (Fin n) // #s = k} :=
  univ.filter fun s => s.1 ⊆ S

theorem mem_kneserSubsets {S : Finset (Fin n)} {s : {s : Finset (Fin n) // #s = k}} :
    s ∈ kneserSubsets k S ↔ s.1 ⊆ S := by simp [kneserSubsets]

/-- The union of a set of vertices of the Kneser graph. -/
def kneserUnionSet (T : Finset {s : Finset (Fin n) // #s = k}) : Finset (Fin n) :=
  T.biUnion Subtype.val

theorem kneserUnionSet_subset_iff {T : Finset {s : Finset (Fin n) // #s = k}}
    {S : Finset (Fin n)} : kneserUnionSet T ⊆ S ↔ T ⊆ kneserSubsets k S :=
  biUnion_subset.trans (forall₂_congr fun _ _ => mem_kneserSubsets.symm)

/-- Every set with at least `k ≥ 1` elements is the union of its `k`-element subsets. -/
theorem subset_kneserUnionSet_kneserSubsets (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : k ≤ #S) :
    S ⊆ kneserUnionSet (kneserSubsets k S) := fun i hi => by
  obtain ⟨u, hu, huS, hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    ((card_singleton i).trans_le hk) hS
  exact mem_biUnion.mpr ⟨⟨u, hc⟩, mem_kneserSubsets.mpr huS, singleton_subset_iff.mp hu⟩

theorem kneserSubsets_nonempty {S : Finset (Fin n)} (hS : k ≤ #S) :
    (kneserSubsets k S).Nonempty := by
  obtain ⟨u, huS, hc⟩ := exists_subset_card_eq hS
  exact ⟨⟨u, hc⟩, mem_kneserSubsets.mpr huS⟩

theorem le_card_kneserUnionSet {T : Finset {s : Finset (Fin n) // #s = k}} (hT : T.Nonempty) :
    k ≤ #(kneserUnionSet T) := by
  obtain ⟨s, hs⟩ := hT
  exact s.2.symm.trans_le (card_le_card (subset_biUnion_of_mem Subtype.val hs))

theorem disjoint_kneserUnionSet {T U : Finset {s : Finset (Fin n) // #s = k}}
    (h : ∀ s ∈ T, ∀ u ∈ U, (SimpleGraph.kneserGraph (Fin n) k).Adj s u) :
    Disjoint (kneserUnionSet T) (kneserUnionSet U) := by
  rw [kneserUnionSet, kneserUnionSet, disjoint_biUnion_left]
  exact fun s hs => (disjoint_biUnion_right _ _ _).mpr fun u hu => (h s hs u hu).2

theorem adj_of_mem_kneserSubsets (hk : 1 ≤ k) {A B : Finset (Fin n)} (h : Disjoint A B)
    {s u : {s : Finset (Fin n) // #s = k}} (hs : s ∈ kneserSubsets k A)
    (hu : u ∈ kneserSubsets k B) : (SimpleGraph.kneserGraph (Fin n) k).Adj s u :=
  (SimpleGraph.kneserGraph_adj_iff_disjoint hk s u).mpr
    (h.mono (mem_kneserSubsets.mp hs) (mem_kneserSubsets.mp hu))

/-! ### The closure operator on the faces of the neighbourhood complex -/

/-- The union of the sets of a face of the neighbourhood complex has between `k` and `n - k`
elements. -/
def kneserFaceUnion (T : Face (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k))) :
    Layer n k (n - k) :=
  ⟨kneserUnionSet T.1, le_card_kneserUnionSet T.2.1, by
    obtain ⟨u, hu⟩ := T.2.2
    have hd : Disjoint (kneserUnionSet T.1) u.1 := by
      rw [kneserUnionSet, disjoint_biUnion_left]
      exact fun s hs => (hu s hs).2
    have := card_union_of_disjoint hd
    have h := card_le_univ (kneserUnionSet T.1 ∪ u.1)
    rw [Fintype.card_fin, this, u.2] at h
    omega⟩

/-- The `k`-element subsets of a set with `k` to `n - k` elements are a face of the neighbourhood
complex. -/
def kneserLayerFace (hk : 1 ≤ k) (S : Layer n k (n - k)) :
    Face (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)) :=
  ⟨kneserSubsets k S.1, kneserSubsets_nonempty S.2.1, by
    have hc : k ≤ #(S.1ᶜ) := by
      rw [card_compl, Fintype.card_fin]
      have := S.2
      omega
    obtain ⟨u, hu⟩ := kneserSubsets_nonempty hc
    exact ⟨u, fun s hs => adj_of_mem_kneserSubsets hk disjoint_compl_right hs hu⟩⟩

/-- **The Galois insertion** of the poset of the subsets of `Fin n` with `k` to `n - k` elements in
the face poset of the neighbourhood complex of the Kneser graph. The closure operator is
`Σ ↦ {A : A ⊆ ⋃ Σ, |A| = k}`. -/
def kneserFaceInsertion (hk : 1 ≤ k) :
    GaloisInsertion (kneserFaceUnion (n := n) (k := k)) (kneserLayerFace hk) :=
  GaloisConnection.toGaloisInsertion (fun _ _ => kneserUnionSet_subset_iff) fun S =>
    subset_kneserUnionSet_kneserSubsets hk S.2.1

/-- The barycentric subdivision of the neighbourhood complex of the Kneser graph collapses to the
order complex of the poset of the subsets of `Fin n` with `k` to `n - k` elements. -/
theorem collapsesTo_kneserLayer (hk : 1 ≤ k) : CollapsesTo
    (orderComplex
      (Face (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)))).toPreAbstractSimplicialComplex
    ((orderComplex (Layer n k (n - k))).toPreAbstractSimplicialComplex.map (kneserLayerFace hk)) :=
  Nerve.collapsesTo_map_orderComplex_of_galoisInsertion (kneserFaceInsertion hk)

/-! ### The closure operator on the complete bipartite subgraphs -/

/-- The pair of the unions of the two sides of a complete bipartite subgraph of the Kneser graph. -/
def kneserBipUnion (T : bipCells (SimpleGraph.kneserGraph (Fin n) k).Adj) : KneserPair n k :=
  ⟨(kneserUnionSet T.1.1.1, kneserUnionSet T.1.2.1), le_card_kneserUnionSet T.1.1.2,
    le_card_kneserUnionSet T.1.2.2, disjoint_kneserUnionSet T.2⟩

/-- The complete bipartite subgraph of the `k`-element subsets of `A` and of `B`. -/
def kneserPairBip (hk : 1 ≤ k) (p : KneserPair n k) :
    bipCells (SimpleGraph.kneserGraph (Fin n) k).Adj :=
  ⟨(⟨kneserSubsets k p.1.1, kneserSubsets_nonempty p.2.1⟩,
    ⟨kneserSubsets k p.1.2, kneserSubsets_nonempty p.2.2.1⟩),
    fun _ hs _ hu => adj_of_mem_kneserSubsets hk p.2.2.2 hs hu⟩

/-- **The Galois insertion** of the poset `KneserPair n k` in the poset of the complete bipartite
subgraphs of the Kneser graph. The closure operator replaces each side by the set of the `k`-element
subsets of its union. -/
def kneserBipInsertion (hk : 1 ≤ k) :
    GaloisInsertion (kneserBipUnion (n := n) (k := k)) (kneserPairBip hk) :=
  GaloisConnection.toGaloisInsertion
    (fun _ _ => and_congr kneserUnionSet_subset_iff kneserUnionSet_subset_iff) fun p =>
      ⟨subset_kneserUnionSet_kneserSubsets hk p.2.1,
        subset_kneserUnionSet_kneserSubsets hk p.2.2.1⟩

open scoped Classical in
/-- The order complex of the poset of the complete bipartite subgraphs of the Kneser graph collapses
to the order complex of the poset `KneserPair n k`. -/
theorem collapsesTo_kneserPair (hk : 1 ≤ k) : CollapsesTo
    (orderComplex
      (bipCells (SimpleGraph.kneserGraph (Fin n) k).Adj)).toPreAbstractSimplicialComplex
    ((orderComplex (KneserPair n k)).toPreAbstractSimplicialComplex.map (kneserPairBip hk)) :=
  Nerve.collapsesTo_map_orderComplex_of_galoisInsertion (kneserBipInsertion hk)

/-! ### Homotopy types -/

/-- **The neighbourhood complex of a Kneser graph is homotopy equivalent to the cubical Kneser
complex.** -/
theorem nonempty_homotopyEquiv_cubicalKneserComplex (n : ℕ) (hk : 1 ≤ k) :
    Nonempty (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)) ≃ₕ
      (cubicalKneserComplex n k).pointSet) := by
  classical
  let e₁ := (Nerve.orderComplexFaceHomeomorph
    (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k))).symm
  obtain ⟨e₂, -⟩ := exists_homotopyEquiv_bipFst (SimpleGraph.kneserGraph (Fin n) k).Adj
  obtain ⟨e₃, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion
    (kneserBipInsertion (n := n) hk)
  let e₄ := Nerve.orderComplexDualHomeomorph (KneserPair n k)
  let e₅ := Nerve.orderComplexHomeomorphOfOrderIso (cubicalKneserIso n k).symm
  let e₆ := ProductComplex.realizationHomeomorph (cubicalKneserComplex n k)
  exact ⟨((e₁.toHomotopyEquiv.trans e₂.symm).trans e₃.symm).trans
    ((e₄.trans e₅).trans e₆).toHomotopyEquiv⟩

/-- **The neighbourhood complex of a Kneser graph is a wedge of spheres.** For `n ≥ 2k ≥ 2` the
neighbourhood complex of `KG(n, k)` is homotopy equivalent to a wedge of
`KneserPair.sphereCount n k` spheres of dimension `n - 2k`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_kneser (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    Nonempty (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)) ≃ₕ
      TopCat.sphereBouquet (sphereCount n k) (n - 2 * k)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_cubicalKneserComplex n hk
  obtain ⟨f⟩ := nonempty_homotopyEquiv_sphereBouquet_cubicalKneserComplex hk h
  exact ⟨e.trans f⟩

/-- The neighbourhood complex of a Kneser graph is homotopy equivalent to the order complex of the
poset of the subsets of `Fin n` with `k` to `n - k` elements. -/
theorem nonempty_homotopyEquiv_orderComplex_layer (n : ℕ) (hk : 1 ≤ k) :
    Nonempty (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k)) ≃ₕ
      (orderComplex (Layer n k (n - k))).Realization) := by
  classical
  obtain ⟨e, -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_galoisInsertion
    (kneserFaceInsertion (n := n) hk)
  exact ⟨(Nerve.orderComplexFaceHomeomorph
    (neighborhoodPre (SimpleGraph.kneserGraph (Fin n) k))).symm.toHomotopyEquiv.trans e.symm⟩

/-! ### The case `n = 2k` -/

/-- For `n = 2k` the faces of the neighbourhood complex of the Kneser graph are its vertices. -/
theorem mem_neighborhoodPre_kneserGraph_two_mul (hk : 1 ≤ k)
    {T : Finset {s : Finset (Fin (2 * k)) // #s = k}} :
    T ∈ neighborhoodPre (SimpleGraph.kneserGraph (Fin (2 * k)) k) ↔ ∃ s, T = {s} := by
  have hc (s : {s : Finset (Fin (2 * k)) // #s = k}) : #(s.1ᶜ) = k := by
    rw [card_compl, Fintype.card_fin, s.2]
    omega
  have key {s u : {s : Finset (Fin (2 * k)) // #s = k}}
      (h : (SimpleGraph.kneserGraph (Fin (2 * k)) k).Adj s u) : s.1 = u.1ᶜ :=
    eq_of_subset_of_card_le (fun i hi => mem_compl.mpr (disjoint_left.mp h.2 hi))
      ((hc u).trans s.2.symm).le
  constructor
  · rintro ⟨⟨s, hs⟩, u, hu⟩
    exact ⟨s, eq_singleton_iff_unique_mem.mpr ⟨hs, fun t ht =>
      Subtype.ext ((key (hu t ht)).trans (key (hu s hs)).symm)⟩⟩
  · rintro ⟨s, rfl⟩
    refine ⟨singleton_nonempty s, ⟨s.1ᶜ, hc s⟩, fun t ht => ?_⟩
    rw [mem_singleton.mp ht]
    exact (SimpleGraph.kneserGraph_adj_iff_disjoint hk _ _).mpr disjoint_compl_right

/-- For `n = 2k` the number of spheres of dimension `0` is `(2k).choose k - 1`. -/
theorem KneserPair.sphereCount_two_mul (hk : 1 ≤ k) :
    sphereCount (2 * k) k + 1 = (2 * k).choose k := by
  have hcard (p : KneserPair (2 * k) k) : #p.1.1 = k ∧ #p.1.2 = k ∧ p.1.2 = p.1.1ᶜ := by
    have h := card_union_of_disjoint p.2.2.2
    have h' := card_le_univ (p.1.1 ∪ p.1.2)
    rw [Fintype.card_fin] at h'
    have := p.2.1
    have := p.2.2.1
    refine ⟨by omega, by omega, eq_of_subset_of_card_le
      (fun i hi => mem_compl.mpr (disjoint_right.mp p.2.2.2 hi)) ?_⟩
    rw [card_compl, Fintype.card_fin]
    omega
  have hcrit (p : KneserPair (2 * k) k) : p = base le_rfl ∨ IsCriticalPair p := by
    refine (mem_critical_matching hk le_rfl).mp (mem_critical_matching_iff_flip.mpr ?_)
    rcases flip_eq_or_covBy p with h | h | h
    · exact h
    · refine (h.lt.ne (Subtype.ext (Prod.ext ?_ ?_))).elim
      · exact eq_of_subset_of_card_le h.le.1 ((hcard _).1.trans (hcard p).1.symm).le
      · exact eq_of_subset_of_card_le h.le.2 ((hcard _).2.1.trans (hcard p).2.1.symm).le
    · refine (h.lt.ne (Subtype.ext (Prod.ext ?_ ?_))).elim
      · exact eq_of_subset_of_card_le h.le.1 ((hcard p).1.trans (hcard (flip p)).1.symm).le
      · exact eq_of_subset_of_card_le h.le.2 ((hcard p).2.1.trans (hcard (flip p)).2.1.symm).le
  have h₁ : Fintype.card (KneserPair (2 * k) k) = (2 * k).choose k := by
    have e : KneserPair (2 * k) k ≃ {s : Finset (Fin (2 * k)) // #s = k} :=
      { toFun := fun p => ⟨p.1.1, (hcard p).1⟩
        invFun := fun s => ⟨(s.1, s.1ᶜ), s.2.ge, by
          rw [card_compl, Fintype.card_fin, s.2]
          omega, disjoint_compl_right⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (hcard p).2.2.symm)
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]
  rw [← h₁, sphereCount, Fintype.card_subtype, ← card_univ,
    ← card_insert_of_notMem (a := base le_rfl) fun hc =>
      not_isCriticalPair_base hk le_rfl (mem_filter.mp hc).2]
  refine congrArg card (eq_univ_of_forall fun p => ?_)
  rw [mem_insert, mem_filter]
  exact (hcrit p).imp id fun h => ⟨mem_univ p, h⟩

/-- **The case `n = 2k`.** The neighbourhood complex of `KG(2k, k)` is homotopy equivalent to a
wedge of `(2k).choose k - 1` spheres of dimension `0`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_kneser_two_mul (hk : 1 ≤ k) :
    Nonempty (Nerve.Poly (neighborhoodPre (SimpleGraph.kneserGraph (Fin (2 * k)) k)) ≃ₕ
      TopCat.sphereBouquet ((2 * k).choose k - 1) 0) := by
  have h := nonempty_homotopyEquiv_sphereBouquet_kneser hk (le_refl (2 * k))
  rwa [← KneserPair.sphereCount_two_mul hk, Nat.add_sub_cancel, ← Nat.sub_self (2 * k)]

end TopComb
