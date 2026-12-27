module

public import TopComb.ColorfulCaratheodory.Connectivity
public import TopComb.ColorfulCaratheodory.OrientedMatroidVectors

/-!
# Colorful Carathéodory theorems for oriented matroids

Let `O` be an oriented matroid of rank at most `d` on a finite set `E`. This module proves colorful
Carathéodory theorems for `O`. In the theorems on *positive circuits* a set `U` has the property
that it contains a positive circuit of `O`; for the oriented matroid of vectors `A e` this means
that `0` is in the convex hull of the vectors of `U`. In the theorems on *cones* a set `U` has the
property that `v₀ ∈ O.hull U`; for vectors this means that `A v₀` is in the convex cone of the
vectors of `U`.

## Main results

Let `M` be a matroid on a subset of `E`, with rank function `ρ` and ground set `V`.

* `OrientedMatroid.exists_indep_containsPosCircuit` (Holmsen): if the rank of `M` is at least
  `d + 1` and every `U ⊆ V` with `ρ(V ∖ U) < d` contains a positive circuit, then some independent
  set of `M` contains a positive circuit.
* `OrientedMatroid.exists_indep_mem_hull`: **if `v₀ ∈ O.hull U` for every `U ⊆ V` with
  `ρ(V ∖ U) < d`, then `v₀ ∈ O.hull I` for some independent set `I` of `M`.**

Let `U i` be `r` disjoint subsets of `E`. The following theorems give elements `u i ∈ U i`.

* `OrientedMatroid.exists_transversal_mem_hull`: if `r ≥ d`, the sets `U i` are nonempty and
  `v₀ ∈ O.hull (U i)` for all `i`, then `v₀ ∈ O.hull {u i}`.
* `OrientedMatroid.exists_transversal_mem_hull_of_pairwise`: if `r ≥ d + 1`, the sets `U i` are
  nonempty and `v₀ ∈ O.hull (U i ∪ U j)` for all `i ≠ j`, then `v₀ ∈ O.hull {u i}`.
* `OrientedMatroid.exists_transversal_containsPosCircuit`,
  `OrientedMatroid.exists_transversal_insert_containsPosCircuit`,
  `OrientedMatroid.exists_transversal_containsPosCircuit_of_pairwise`: the theorems of Bárány, with
  and without a prescribed element, and the theorem for pairs of classes.
* `OrientedMatroid.exists_transversal_adj_containsPosCircuit`: **the constrained colorful
  Carathéodory theorem**: if `r ≥ d + 1`, every `U i` contains a positive circuit and `G` is a
  connected bipartite graph with the classes `U a` and `U b`, then the elements `u i` can be chosen
  such that `{u i}` contains a positive circuit and `u a`, `u b` are adjacent in `G`.

The theorems for vectors over an ordered field that correspond to the two theorems on matroids and
to the constrained theorem are `OrientedMatroid.exists_indep_zero_mem_convexHull`,
`OrientedMatroid.exists_indep_mem_pointedCone_hull` and
`OrientedMatroid.exists_transversal_adj_zero_mem_convexHull`.

## Proof

By `OrientedMatroid.isNearPredLeray_supportComplex` and
`OrientedMatroid.isPredLeray_avoidingComplex` the sets that do not have the property form a complex
that is near-`(d - 1)`-Leray or `(d - 1)`-Leray. A highly connected complex is not contained in it,
see `TopComb.ColorfulCaratheodory.Connectivity`.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
* A. F. Holmsen, *The intersection of a matroid and an oriented matroid*, Adv. Math. 290 (2016),
  1–14.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
-/

@[expose] public section

open Finset

namespace TopComb

namespace OrientedMatroid

variable {E ι : Type*} [Finite E] {O : OrientedMatroid E} {v₀ : E} {d : ℕ}

/-! ### Matroids -/

private theorem eRk_compl_eq {E : Type*} (M : Matroid E) (U : Set E) :
    M.eRk (M.E \ (U ∩ M.E)) = M.eRk Uᶜ := by
  rw [← M.eRk_inter_ground Uᶜ]
  congr 1
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

/-- **The colorful Carathéodory theorem of Holmsen** for a matroid and an oriented matroid (Theorem
1.6 of arXiv:2607.06172). Let `O` be an oriented matroid of rank at most `d` and `M` a matroid of
rank at least `d + 1` on a subset `M.E` of its elements. If every `U ⊆ M.E` such that `M.E ∖ U` has
rank less than `d` contains a positive circuit of `O`, then some independent set of `M` contains a
positive circuit of `O`. -/
theorem exists_indep_containsPosCircuit (hO : O.rank ≤ d) (M : Matroid E) (hM : d + 1 ≤ M.eRank)
    (h : ∀ U ⊆ M.E, M.eRk (M.E \ U) < d → O.ContainsPosCircuit U) :
    ∃ I, M.Indep I ∧ O.ContainsPosCircuit I := by
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨σ, hσ, hσO⟩ := (isNearPredLeray_supportComplex ℚ O hO).exists_indep_notMem
    O.isLowerSet_supportComplex M ((ENat.natCast_lt_succ).trans_le hM) fun σ hσ => not_not.2
      ((h _ Set.inter_subset_right (by rwa [eRk_compl_eq])).mono Set.inter_subset_left)
  exact ⟨σ, hσ, not_not.1 hσO⟩

/-- **The cone version of the colorful Carathéodory theorem for matroids** (Theorem 1.8 of
arXiv:2607.06172). Let `O` be an oriented matroid of rank at most `d`, `v₀` an element of `O` and
`M` a matroid on a set `M.E` of elements. If `v₀` is in the hull of every `U ⊆ M.E` such that `M.E ∖
U` has rank less than `d`, then `v₀` is in the hull of some independent set of `M`. -/
theorem exists_indep_mem_hull (hO : O.rank ≤ d) (M : Matroid E)
    (h : ∀ U ⊆ M.E, M.eRk (M.E \ U) < d → v₀ ∈ O.hull U) : ∃ I, M.Indep I ∧ v₀ ∈ O.hull I := by
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨σ, hσ, hσO⟩ := (isPredLeray_avoidingComplex ℚ O v₀ hO).exists_indep_notMem
    (O.isLowerSet_avoidingComplex v₀) M fun σ hσ => not_not.2
      (O.hull_mono Set.inter_subset_left (h _ Set.inter_subset_right (by rwa [eRk_compl_eq])))
  exact ⟨σ, hσ, not_not.1 hσO⟩

/-! ### Transversals -/

variable [Fintype ι] {U : ι → Set E}

omit [Finite E] in
private theorem coe_image_univ [DecidableEq E] (u : ι → E) :
    ((univ.image u : Finset E) : Set E) = Set.range u := by
  rw [coe_image, coe_univ, Set.image_univ]

/-- **The cone version of the colorful Carathéodory theorem for oriented matroids** (Theorem 1.9 of
arXiv:2607.06172). Let `O` be an oriented matroid of rank at most `d`, and let `U i` be at least `d`
disjoint nonempty sets such that `v₀` is in the hull of every `U i`. Then there are elements
`u i ∈ U i` such that `v₀` is in the hull of `{u i}`. -/
theorem exists_transversal_mem_hull (hO : O.rank ≤ d) (hι : d ≤ Fintype.card ι)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hne : ∀ i, (U i).Nonempty)
    (h : ∀ i, v₀ ∈ O.hull (U i)) : ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ v₀ ∈ O.hull (Set.range u) := by
  classical
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨u, hu, hC⟩ := (isPredLeray_avoidingComplex ℚ O v₀ hO).exists_transversal_notMem
    (U := fun i => (U i).toFinset) (O.isLowerSet_avoidingComplex v₀)
    (fun i j hij => Set.disjoint_toFinset.2 (hU hij)) (fun i => Set.toFinset_nonempty.2 (hne i)) hι
    fun i => not_not.2 (by rw [Set.coe_toFinset]; exact h i)
  exact ⟨u, fun i => Set.mem_toFinset.1 (hu i), coe_image_univ u ▸ not_not.1 hC⟩

/-- **The cone version of the colorful Carathéodory theorem for pairs of classes** (Theorem 1.10 of
arXiv:2607.06172). Let `O` be an oriented matroid of rank at most `d`, and let `U i` be at least
`d + 1` disjoint nonempty sets such that `v₀` is in the hull of `U i ∪ U j` for all `i ≠ j`. Then
there are elements `u i ∈ U i` such that `v₀` is in the hull of `{u i}`. -/
theorem exists_transversal_mem_hull_of_pairwise (hO : O.rank ≤ d) (hι : d + 1 ≤ Fintype.card ι)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hne : ∀ i, (U i).Nonempty)
    (h : ∀ i j, i ≠ j → v₀ ∈ O.hull (U i ∪ U j)) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ v₀ ∈ O.hull (Set.range u) := by
  classical
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨u, hu, hC⟩ :=
    (isPredLeray_avoidingComplex ℚ O v₀ hO).exists_transversal_notMem_of_pairwise
      (U := fun i => (U i).toFinset) (O.isLowerSet_avoidingComplex v₀)
      (fun i j hij => Set.disjoint_toFinset.2 (hU hij)) (fun i => Set.toFinset_nonempty.2 (hne i))
      hι fun i j hij => not_not.2 (by
        rw [coe_union, Set.coe_toFinset, Set.coe_toFinset]; exact h i j hij)
  exact ⟨u, fun i => Set.mem_toFinset.1 (hu i), coe_image_univ u ▸ not_not.1 hC⟩

/-- **The colorful Carathéodory theorem for pairs of classes** for oriented matroids (Theorem 1.4 of
arXiv:2607.06172 for oriented matroids; for vectors it is due to Arocha, Bárány, Bracho, Fabila and
Montejano, and to Holmsen, Pach and Tverberg). Let `O` be an oriented matroid of rank at most `d`,
and let `U i` be at least `d + 1` disjoint nonempty sets such that `U i ∪ U j` contains a positive
circuit for all `i ≠ j`. Then there are elements `u i ∈ U i` such that `{u i}` contains a positive
circuit. -/
theorem exists_transversal_containsPosCircuit_of_pairwise (hO : O.rank ≤ d)
    (hι : d + 1 ≤ Fintype.card ι) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hne : ∀ i, (U i).Nonempty) (h : ∀ i j, i ≠ j → O.ContainsPosCircuit (U i ∪ U j)) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ O.ContainsPosCircuit (Set.range u) := by
  classical
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨u, hu, hC⟩ :=
    (isNearPredLeray_supportComplex ℚ O hO).exists_transversal_notMem_of_pairwise
      (U := fun i => (U i).toFinset) O.isLowerSet_supportComplex
      (fun i j hij => Set.disjoint_toFinset.2 (hU hij)) (fun i => Set.toFinset_nonempty.2 (hne i))
      hι fun i j hij => not_not.2 (by
        rw [coe_union, Set.coe_toFinset, Set.coe_toFinset]; exact h i j hij)
  exact ⟨u, fun i => Set.mem_toFinset.1 (hu i), coe_image_univ u ▸ not_not.1 hC⟩

/-- **The colorful Carathéodory theorem** for oriented matroids (Theorem 1.1 of arXiv:2607.06172 for
oriented matroids; for vectors it is due to Bárány). Let `O` be an oriented matroid of rank at most
`d`, and let `U i` be at least `d + 1` disjoint sets that contain positive circuits. Then there are
elements `u i ∈ U i` such that `{u i}` contains a positive circuit. -/
theorem exists_transversal_containsPosCircuit (hO : O.rank ≤ d) (hι : d + 1 ≤ Fintype.card ι)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : ∀ i, O.ContainsPosCircuit (U i)) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ O.ContainsPosCircuit (Set.range u) :=
  exists_transversal_containsPosCircuit_of_pairwise hO hι hU (fun i => (h i).nonempty)
    fun i _ _ => (h i).mono Set.subset_union_left

/-- **The colorful Carathéodory theorem with a prescribed element** for oriented matroids (Theorem
1.3 of arXiv:2607.06172 for oriented matroids; for vectors it is due to Bárány). Let `O` be an
oriented matroid of rank at most `d`, let `U i` be at least `d` disjoint sets that contain positive
circuits, and let `w` be an element that is in none of these sets. Then there are elements
`u i ∈ U i` such that `{w} ∪ {u i}` contains a positive circuit. -/
theorem exists_transversal_insert_containsPosCircuit (hO : O.rank ≤ d) (hι : d ≤ Fintype.card ι)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : ∀ i, O.ContainsPosCircuit (U i)) {w : E}
    (hw : ∀ i, w ∉ U i) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ O.ContainsPosCircuit (insert w (Set.range u)) := by
  let W : Option ι → Set E := fun i => i.elim {w} U
  have hW : Pairwise fun i j => Disjoint (W i) (W j) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact Set.disjoint_singleton_left.2 (hw j)
    · exact Set.disjoint_singleton_right.2 (hw i)
    · exact hU fun h => hij (congrArg some h)
  have hne : ∀ i, (W i).Nonempty := by
    rintro (_ | i)
    · exact Set.singleton_nonempty w
    · exact (h i).nonempty
  have hC : ∀ i j, i ≠ j → O.ContainsPosCircuit (W i ∪ W j) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact (h j).mono Set.subset_union_right
    · exact (h i).mono Set.subset_union_left
    · exact (h i).mono Set.subset_union_left
  obtain ⟨u, hu, hC⟩ := exists_transversal_containsPosCircuit_of_pairwise hO
    (by rw [Fintype.card_option]; omega) hW hne hC
  refine ⟨fun i => u (some i), fun i => hu (some i), hC.mono ?_⟩
  rintro _ ⟨_ | i, rfl⟩
  · exact Or.inl (hu none)
  · exact Or.inr ⟨i, rfl⟩

/-- **The constrained colorful Carathéodory theorem** for oriented matroids (Theorem 1.7 of
arXiv:2607.06172 for oriented matroids). Let `O` be an oriented matroid of rank at most `d`, and let
`U i` be at least `d + 1` disjoint sets that contain positive circuits. Let `a ≠ b`, and let `G` be
a bipartite graph between `U a` and `U b` that is connected on `U a ∪ U b`. Then there are elements
`u i ∈ U i` such that `u a` and `u b` are adjacent in `G` and `{u i}` contains a positive circuit.
Here `{u i}` is a facet of the join of `G` and the discrete sets `U i`, `i ≠ a, b`. -/
theorem exists_transversal_adj_containsPosCircuit (hO : O.rank ≤ d) (hι : d + 1 ≤ Fintype.card ι)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : ∀ i, O.ContainsPosCircuit (U i)) {a b : ι}
    (hab : a ≠ b) {G : SimpleGraph E} (hG : G.IsBipartiteWith (U a) (U b))
    (hconn : (G.induce (U a ∪ U b)).Connected) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ G.Adj (u a) (u b) ∧ O.ContainsPosCircuit (Set.range u) := by
  classical
  obtain ⟨_⟩ := exists_linearOrder E
  have := Fintype.ofFinite E
  obtain ⟨u, hu, hadj, hC⟩ :=
    (isNearPredLeray_supportComplex ℚ O hO).exists_constrained_transversal_notMem
      (U := fun i => (U i).toFinset) O.isLowerSet_supportComplex
      (fun i j hij => Set.disjoint_toFinset.2 (hU hij))
      (fun i => Set.toFinset_nonempty.2 (h i).nonempty) hι
      (fun i => not_not.2 (by rw [Set.coe_toFinset]; exact h i)) hab (G := G)
      (by rwa [Set.coe_toFinset, Set.coe_toFinset]) (by rwa [Set.coe_toFinset, Set.coe_toFinset])
  exact ⟨u, fun i => Set.mem_toFinset.1 (hu i), hadj, coe_image_univ u ▸ not_not.1 hC⟩

/-! ### Vectors over an ordered field -/

section Vectors

variable {E K V : Type*} [Finite E] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {d : ℕ}

/-- Theorem 1.6 of arXiv:2607.06172 for vectors. Let `A e` be vectors in a space of dimension at
most `d` over an ordered field, and let `M` be a matroid of rank at least `d + 1` on a set `M.E` of
indices. If `0` is in the convex hull of the vectors of every `U ⊆ M.E` such that `M.E ∖ U` has rank
less than `d`, then `0` is in the convex hull of the vectors of some independent set. -/
theorem exists_indep_zero_mem_convexHull (hd : Module.finrank K V ≤ d) (A : E → V) (M : Matroid E)
    (hM : d + 1 ≤ M.eRank)
    (h : ∀ U ⊆ M.E, M.eRk (M.E \ U) < d → (0 : V) ∈ convexHull K (A '' U)) :
    ∃ I, M.Indep I ∧ (0 : V) ∈ convexHull K (A '' I) := by
  simp only [← containsPosCircuit_ofVectors_iff] at h ⊢
  exact exists_indep_containsPosCircuit (rank_ofVectors_le.trans hd) M hM h

/-- **The cone version of the colorful Carathéodory theorem for matroids** (Theorem 1.8 of
arXiv:2607.06172 for vectors). Let `A e` be vectors in a space of dimension at most `d` over an
ordered field, `x` a vector and `M` a matroid on a set `M.E` of indices. If `x` is in the convex
cone of the vectors of every `U ⊆ M.E` such that `M.E ∖ U` has rank less than `d`, then `x` is in
the convex cone of the vectors of some independent set. -/
theorem exists_indep_mem_pointedCone_hull (hd : Module.finrank K V ≤ d) (A : E → V) (x : V)
    (M : Matroid E) (h : ∀ U ⊆ M.E, M.eRk (M.E \ U) < d → x ∈ PointedCone.hull K (A '' U)) :
    ∃ I, M.Indep I ∧ x ∈ PointedCone.hull K (A '' I) := by
  let A' : Option E → V := fun e => e.elim x A
  have key : ∀ U : Set E, none ∈ (ofVectors K A').hull (some '' U) ↔
      x ∈ PointedCone.hull K (A '' U) := fun U => by
    rw [mem_hull_ofVectors_iff, Set.image_image]
    rfl
  have hinj : Function.Injective (some : E → Option E) := Option.some_injective E
  have h1 : ∀ U ⊆ (M.map some hinj.injOn).E, (M.map some hinj.injOn).eRk
      ((M.map some hinj.injOn).E \ U) < d → none ∈ (ofVectors K A').hull U := fun U hU hr => by
    obtain ⟨U, hU', rfl⟩ := Set.subset_image_iff.1 hU
    refine (key U).2 (h U hU' ?_)
    rwa [Matroid.map_ground, ← Set.image_sdiff hinj, M.eRk_map hinj.injOn Set.sdiff_subset] at hr
  obtain ⟨I, hI, h2⟩ := exists_indep_mem_hull (rank_ofVectors_le.trans hd) _ h1
  obtain ⟨I, hI, rfl⟩ := hI
  exact ⟨I, hI, (key I).1 h2⟩

/-- **The constrained colorful Carathéodory theorem** (Theorem 1.7 of arXiv:2607.06172), for vectors
`A e` in a space of dimension at most `d` over an ordered field. Let `U i` be at least `d + 1`
disjoint sets of indices such that `0` is in the convex hull of the vectors of every `U i`. Let
`a ≠ b`, and let `G` be a bipartite graph between `U a` and `U b` that is connected on `U a ∪ U b`.
Then there are elements `u i ∈ U i` such that `u a` and `u b` are adjacent in `G` and `0` is in the
convex hull of the vectors `A (u i)`. -/
theorem exists_transversal_adj_zero_mem_convexHull {ι : Type*} [Fintype ι]
    (hd : Module.finrank K V ≤ d) (hι : d + 1 ≤ Fintype.card ι) (A : E → V) {U : ι → Set E}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : ∀ i, (0 : V) ∈ convexHull K (A '' U i))
    {a b : ι} (hab : a ≠ b) {G : SimpleGraph E} (hG : G.IsBipartiteWith (U a) (U b))
    (hconn : (G.induce (U a ∪ U b)).Connected) :
    ∃ u : ι → E, (∀ i, u i ∈ U i) ∧ G.Adj (u a) (u b) ∧
      (0 : V) ∈ convexHull K (Set.range (A ∘ u)) := by
  simp only [Set.range_comp, ← containsPosCircuit_ofVectors_iff] at h ⊢
  exact exists_transversal_adj_containsPosCircuit (rank_ofVectors_le.trans hd) hι hU h hab hG hconn

end Vectors

end OrientedMatroid

end TopComb
