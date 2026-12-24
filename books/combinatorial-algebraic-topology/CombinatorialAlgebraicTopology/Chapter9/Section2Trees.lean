module

public import TopComb.Examples.PhylogeneticTrees

/-!
# Chapter 9, Section 2: the complex of phylogenetic trees

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsection 9.2.6, pp. 144–146: Definition 9.28 and
Figure 9.9.

* An `n`-tree is a `LabeledTree n`; its internal edges are `T.internalEdges`, and a length is given
  by a function `ℓ : T.internalEdges → ℝ≥0∞`. The length `0` stands for a contracted edge, and `∞`
  is allowed.
* If the edge `e` is removed, the leaves that are separated from the root form the *cluster* of `e`,
  a set of at least `2` and at most `n - 1` of the labels `1, …, n`. An `n`-tree is determined up to
  isomorphism by the clusters of its internal edges, and any family of such sets in which any two
  members are nested or disjoint (a laminar family) occurs.
* The space `T_n` is `phylogeneticSpace n`. Its points are functions on the possible clusters, and
  `T.treePoint ℓ` is the point of the tree `T` with the lengths `ℓ`. The cube of a laminar family
  `F` is `treeCube F`, and its faces are described by `openCube`.
-/

@[expose] public section

open Set TopComb
open scoped ENNReal

namespace CombinatorialAlgebraicTopology

/-- **The `n`-trees** (p. 145). They are finite trees without vertices of degree `2` whose leaves
are labelled by `0, …, n`. For `n ≥ 2` the number of internal edges, the edges between vertices that
are not leaves, varies between `0` and `n - 2`: it is at most `n - 2`, and all these numbers occur.
-/
theorem definition_9_28_internalEdges {n : ℕ} (hn : 2 ≤ n) :
    (∀ T : LabeledTree n, T.internalEdges.ncard ≤ n - 2) ∧
      ∀ k ≤ n - 2, ∃ T : LabeledTree n, T.internalEdges.ncard = k :=
  ⟨fun T => T.ncard_internalEdges_le hn, fun _ hk =>
    LabeledTree.exists_ncard_internalEdges_eq hn hk⟩

/-- **The isomorphism classes of `n`-trees** (p. 145) correspond to the laminar families of sets of
labels: the families of subsets of `{1, …, n}` with at least `2` and at most `n - 1` elements in
which any two members are nested or disjoint. A tree corresponds to the family of the clusters of
its internal edges. -/
theorem definition_9_28_isomorphismClasses {n : ℕ} (hn : 2 ≤ n) :
    (∀ T T' : LabeledTree n, T.IsIsomorphic T' ↔ T.internalClusters = T'.internalClusters) ∧
    ∃ e : Quotient (treeSetoid n) ≃ {F : Set (Finset (Fin (n + 1))) // IsLaminarFamily n F},
      ∀ T, (e (Quotient.mk (treeSetoid n) T)).1 = T.internalClusters :=
  ⟨fun _ _ => LabeledTree.isIsomorphic_iff_internalClusters, isomorphismClassEquiv hn,
    isomorphismClassEquiv_mk hn⟩

/-- **Definition 9.28** (p. 145), the points of `T_n`. The points are given by the metric trees:
every point is the point of an `n`-tree with lengths in `(0, ∞]` of the internal edges, and two such
trees have the same point if and only if there is an isomorphism between them that preserves the
lengths. -/
theorem definition_9_28_points {n : ℕ} (hn : 2 ≤ n) :
    (∀ (T : LabeledTree n) (ℓ : T.internalEdges → ℝ≥0∞), T.treePoint ℓ ∈ phylogeneticSpace n) ∧
    (∀ x ∈ phylogeneticSpace n, ∃ (T : LabeledTree n) (ℓ : T.internalEdges → ℝ≥0∞),
      (∀ a, ℓ a ≠ 0) ∧ T.treePoint ℓ = x) ∧
    ∀ (T T' : LabeledTree n) (ℓ : T.internalEdges → ℝ≥0∞) (ℓ' : T'.internalEdges → ℝ≥0∞),
      (∀ a, ℓ a ≠ 0) → (∀ a, ℓ' a ≠ 0) → (T.treePoint ℓ = T'.treePoint ℓ' ↔
        ∃ (f : T.graph ≃g T'.graph) (hf : ∀ i, f (T.leaf i) = T'.leaf i),
          ∀ a, ℓ' ⟨a.1.map f, LabeledTree.map_mem_internalEdges f hf a.2⟩ = ℓ a) :=
  ⟨fun T ℓ => T.treePoint_mem ℓ, fun _ hx => exists_treePoint_eq hn hx,
    fun _ _ _ _ h h' => LabeledTree.treePoint_eq_iff h h'⟩

/-- **Definition 9.28** (p. 145), the gluing along edges of length `0`. If an internal edge of `T`
has the length `0`, then the metric tree has the same point as the tree `T'` that arises by the
contraction of this edge, with the same lengths of the other edges; and such a tree `T'` exists for
every internal edge. The edge is written `s(v, c)`, where `v` is closer to the root than `c`. -/
theorem definition_9_28_contraction {n : ℕ} (hn : 2 ≤ n) {T : LabeledTree n} {v c : T.V}
    (he : s(v, c) ∈ T.internalEdges) (hvc : T.Anc v c) :
    (∃ (T' : LabeledTree n) (φ : T.V → T'.V), LabeledTree.IsContraction T T' s(v, c) φ) ∧
    ∀ (T' : LabeledTree n) (φ : T.V → T'.V), LabeledTree.IsContraction T T' s(v, c) φ →
      ∀ (ℓ : T.internalEdges → ℝ≥0∞) (ℓ' : T'.internalEdges → ℝ≥0∞), ℓ ⟨s(v, c), he⟩ = 0 →
        (∀ (a : T.internalEdges) (ha : a.1.map φ ∈ T'.internalEdges),
          a.1 ≠ s(v, c) → ℓ' ⟨a.1.map φ, ha⟩ = ℓ a) → T.treePoint ℓ = T'.treePoint ℓ' := by
  refine ⟨?_, fun T' φ h ℓ ℓ' h0 hℓ => LabeledTree.treePoint_eq_of_isContraction hn h he hvc h0 hℓ⟩
  obtain ⟨T', φ, h, -⟩ := LabeledTree.exists_isContraction hn he.1 hvc
    (he.2 v (Sym2.mem_mk_left v c)) (he.2 c (Sym2.mem_mk_right v c))
  exact ⟨T', φ, h⟩

/-- **Definition 9.28** (p. 145), the cubes `I(T)`. The lengths of the internal edges are
coordinates of the closed cube of an `n`-tree `T`, which consists of the points of `T` with lengths
in `[0, ∞]`, and the points of `T` with lengths in `(0, ∞)` form an open cube. The cube is
homeomorphic to a power of `[0, 1]`. -/
theorem definition_9_28_cubes {n : ℕ} (T : LabeledTree n) :
    (∃ e : (T.internalEdges → ℝ≥0∞) ≃ₜ treeCube {S | S.1 ∈ T.internalClusters},
      ∀ ℓ, (e ℓ).1 = T.treePoint ℓ) ∧
    (∃ e : (T.internalEdges → Ioo (0 : ℝ≥0∞) ∞) ≃ₜ openCube {S | S.1 ∈ T.internalClusters} ∅,
      ∀ ℓ, (e ℓ).1 = T.treePoint fun a => (ℓ a).1) ∧
    Nonempty (treeCube {S | S.1 ∈ T.internalClusters} ≃ₜ (T.internalEdges → unitInterval)) := by
  classical
  have hmem : ∀ a : T.internalEdges, ∃ S : InternalCluster n,
      (T.internalEdgeEquiv a : Finset (Fin (n + 1))) = S.1 := fun a =>
    ⟨⟨_, (T.internalEdgeEquiv a).2.2⟩, rfl⟩
  choose S hS using hmem
  have hsurj : ∀ S' : InternalCluster n, S'.1 ∈ T.internalClusters → ∃ a, S a = S' := by
    intro S' h
    obtain ⟨a, ha⟩ := T.internalEdgeEquiv.surjective ⟨S'.1, h⟩
    exact ⟨a, Subtype.ext ((hS a).symm.trans (congrArg Subtype.val ha))⟩
  have hval : ∀ (ℓ : T.internalEdges → ℝ≥0∞) a, T.treePoint ℓ (S a) = ℓ a := fun ℓ a =>
    LabeledTree.treePoint_internalEdgeEquiv a _ (hS a)
  have hcont : Continuous fun ℓ : T.internalEdges → ℝ≥0∞ => T.treePoint ℓ := by
    refine continuous_pi fun S' => ?_
    by_cases h : S'.1 ∈ T.internalClusters
    · obtain ⟨a, rfl⟩ := hsurj S' h
      simpa only [hval] using continuous_apply a
    · simpa only [LabeledTree.treePoint_of_notMem h] using continuous_const
  have hinv : ∀ x ∈ treeCube {S | S.1 ∈ T.internalClusters},
      T.treePoint (fun a => x (S a)) = x := by
    intro x hx
    funext S'
    by_cases h : S'.1 ∈ T.internalClusters
    · obtain ⟨a, rfl⟩ := hsurj S' h
      exact hval _ a
    · rw [LabeledTree.treePoint_of_notMem h, mem_treeCube.1 hx S' h]
  have hS' : ∀ a, (S a).1 ∈ T.internalClusters := fun a => hS a ▸ (T.internalEdgeEquiv a).2
  let e : (T.internalEdges → ℝ≥0∞) ≃ₜ treeCube {S | S.1 ∈ T.internalClusters} :=
    { toFun := fun ℓ => ⟨T.treePoint ℓ, range_treePoint T ▸ mem_range_self ℓ⟩
      invFun := fun x a => x.1 (S a)
      left_inv := fun ℓ => funext (hval ℓ)
      right_inv := fun x => Subtype.ext (hinv x.1 x.2)
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := continuous_pi fun a =>
        (continuous_apply (S a)).comp continuous_subtype_val }
  refine ⟨⟨e, fun _ => rfl⟩, ⟨?_, ?_⟩, ⟨e.symm.trans (Homeomorph.piCongrRight fun _ =>
    ENNReal.orderIsoUnitIntervalBirational.toHomeomorph)⟩⟩
  · refine
      { toFun := fun ℓ => ⟨T.treePoint fun a => (ℓ a).1, ?_, ?_⟩
        invFun := fun x a => ⟨x.1 (S a), ?_, ?_⟩
        left_inv := fun ℓ => funext fun a => Subtype.ext (hval (fun a => (ℓ a).1) a)
        right_inv := fun x => Subtype.ext (hinv x.1 (x.2.1.le : Function.support x.1 ⊆ _))
        continuous_toFun := (hcont.comp (continuous_pi fun a =>
          continuous_subtype_val.comp (continuous_apply a))).subtype_mk _
        continuous_invFun := continuous_pi fun a =>
          ((continuous_apply (S a)).comp continuous_subtype_val).subtype_mk _ }
    · exact Set.ext fun S' => LabeledTree.treePoint_ne_zero_iff fun a => (ℓ a).2.1.ne'
    · refine Set.eq_empty_of_forall_notMem fun S' (h : T.treePoint _ S' = ∞) => ?_
      have hmem' := LabeledTree.mem_internalClusters_of_treePoint_ne_zero
        (h.trans_ne ENNReal.top_ne_zero)
      obtain ⟨a, rfl⟩ := hsurj S' hmem'
      exact (ℓ a).2.2.ne ((hval _ a).symm.trans h)
    · exact pos_iff_ne_zero.2 ((Set.ext_iff.1 x.2.1 (S a)).2 (hS' a))
    · exact lt_top_iff_ne_top.2 fun h => (Set.ext_iff.1 x.2.2 (S a)).1 h
  · exact fun _ => rfl

/-- **Definition 9.28** (p. 145), the cubical complex `T_n`. The space `T_n` is the union of the
closed cubes of the laminar families, which are the cubes of the isomorphism classes of `n`-trees by
`definition_9_28_isomorphismClasses`; two cubes meet in a common face; and every point lies in
exactly one open face, given by the set `F` of the clusters of nonzero length and the set `D` of the
clusters of length `∞`. The space `T_n` is compact, and the open face of `F` and `D` is homeomorphic
to `(0, ∞)^(F ∖ D)`. -/
theorem definition_9_28 (n : ℕ) :
    ⋃ (F : Set (InternalCluster n)) (_ : IsLaminar F), treeCube F = phylogeneticSpace n ∧
    (∀ F : Set (InternalCluster n), IsClosed (treeCube F)) ∧
    (∀ F F' : Set (InternalCluster n), treeCube F ∩ treeCube F' = treeCube (F ∩ F')) ∧
    (∀ x ∈ phylogeneticSpace n, ∃! p : Set (InternalCluster n) × Set (InternalCluster n),
      IsLaminar p.1 ∧ p.2 ⊆ p.1 ∧ x ∈ openCube p.1 p.2) ∧
    (∀ F D : Set (InternalCluster n), D ⊆ F →
      Nonempty (openCube F D ≃ₜ (↥(F \ D) → Ioo (0 : ℝ≥0∞) ∞))) ∧
    IsCompact (phylogeneticSpace n) :=
  ⟨iUnion_treeCube, isClosed_treeCube, treeCube_inter, fun _ hx => existsUnique_mem_openCube hx,
    fun _ _ hD => ⟨openCubeHomeomorph hD⟩, isCompact_phylogeneticSpace n⟩

/-- **Figure 9.9** (p. 146), left: `T_3` consists of three closed intervals `[0, ∞]` with a common
end point, the origin. There are three possible clusters, and a point of `T_3` has at most one
nonzero coordinate. -/
theorem figure_9_9_three : Fintype.card (InternalCluster 3) = 3 ∧
    ∀ x : InternalCluster 3 → ℝ≥0∞,
      x ∈ phylogeneticSpace 3 ↔ ∀ S S', S ≠ S' → x S = 0 ∨ x S' = 0 :=
  ⟨card_internalCluster_three, fun _ => mem_phylogeneticSpace_three_iff⟩

/-- **The link of the origin** in `T_n` (Figure 9.9, p. 146): the simplicial complex whose simplices
are the nonempty laminar families. Its realization is homeomorphic to the space of the points of
`T_n` whose coordinates have the sum `1`, and a simplex has at most `n - 2` vertices. -/
theorem figure_9_9_link {n : ℕ} (hn : 2 ≤ n) :
    (∀ σ : Finset (InternalCluster n), σ ∈ originLink n ↔
      σ.Nonempty ∧ IsLaminar (σ : Set (InternalCluster n))) ∧
    (∃ e : (originLink n).Realization ≃ₜ {x // x ∈ phylogeneticSpace n ∧ ∑ S, x S = 1},
      ∀ y S, (e y).1 S = ENNReal.ofReal (y.1 S)) ∧
    ∀ σ ∈ originLink n, σ.card ≤ n - 2 :=
  ⟨fun _ => mem_originLink, exists_homeomorph_originLink n, fun _ => card_le_of_mem_originLink hn⟩

/-- **Figure 9.9** (p. 146), right: the link of the origin in `T_4` is a graph, and this graph is
the Petersen graph, that is, the graph of the two-element subsets of a set with five elements in
which disjoint subsets are adjacent. -/
theorem figure_9_9_four :
    (originLink 4 = (compatibilityGraph 4).cliqueComplex ∧ ∀ σ ∈ originLink 4, σ.card ≤ 2) ∧
      Nonempty (compatibilityGraph 4 ≃g SimpleGraph.kneserGraph (Fin 5) 2) :=
  ⟨⟨rfl, fun _ => card_le_of_mem_originLink (by norm_num)⟩,
    exists_iso_petersen.nonempty⟩

end CombinatorialAlgebraicTopology
