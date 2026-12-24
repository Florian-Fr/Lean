module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UnitInterval
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TopComb.Combinatorics.TreeContraction

/-!
# The complex of phylogenetic trees

Let `n ≥ 2`. A *metric* `n`-*tree* is an `n`-tree with a length in `[0, ∞]` for every internal edge.
Its *point* (`TopComb.LabeledTree.treePoint`) is the function on the sets `S ⊆ {1, …, n}` with
`2 ≤ |S| ≤ n - 1` whose value is the length of the internal edge with the cluster `S`, and `0` if
`S` is not a cluster of the tree.

* `TopComb.phylogeneticSpace n`: **the complex of phylogenetic trees** `T_n`, the space of the
  functions with values in `[0, ∞]` on these sets whose support is laminar.
* `TopComb.exists_treePoint_eq`, `TopComb.LabeledTree.treePoint_eq_iff`: **the points of `T_n` are
  the isomorphism classes of metric `n`-trees** with lengths in `(0, ∞]`.
* `TopComb.LabeledTree.treePoint_eq_of_isContraction`: a metric tree with an internal edge of length
  `0` has the same point as the tree in which this edge is contracted.
* `TopComb.treeCube F`: the cube of a laminar family `F`, homeomorphic to `[0, ∞]^F`. It is the set
  of the points of the metric trees with the family `F` (`TopComb.range_treePoint`). The cubes are
  closed, they cover `T_n`, and two of them meet in the cube of `F ∩ F'`
  (`TopComb.treeCube_inter`). The faces of the cubes, on which some coordinates are `0` and some
  are `∞`, are disjoint or equal in their interiors (`TopComb.existsUnique_mem_openCube`).
* `TopComb.originLink n`: the simplicial complex of the laminar families, the link of the origin
  (`TopComb.exists_homeomorph_originLink`). For `n = 4` it is the Petersen graph
  (`TopComb.exists_iso_petersen`, `TopComb.card_le_of_mem_originLink`). The space `T_3` consists of
  three segments with a common end (`TopComb.mem_phylogeneticSpace_three_iff`).

## References

* L. Billera, S. Holmes, K. Vogtmann, *Geometry of the space of phylogenetic trees*, Adv. in Appl.
  Math. 27 (2001), 733–767.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.28, p. 145.
-/

@[expose] public section

open Set SimpleGraph
open scoped ENNReal

namespace TopComb

variable {n : ℕ}

variable (n) in
/-- The possible clusters of internal edges of an `n`-tree: the subsets of `{1, …, n}` with at least
`2` and at most `n - 1` elements, regarded as subsets of `{0, …, n}` that do not contain `0`. -/
abbrev InternalCluster : Type := {S : Finset (Fin (n + 1)) // 0 ∉ S ∧ 2 ≤ S.card ∧ S.card < n}

/-- A family of possible clusters is laminar if any two members are nested or disjoint. -/
def IsLaminar (F : Set (InternalCluster n)) : Prop :=
  ∀ S ∈ F, ∀ S' ∈ F, S.1.NestedOrDisjoint S'.1

theorem isLaminar_iff {F : Set (InternalCluster n)} :
    IsLaminar F ↔ IsLaminarFamily n (Subtype.val '' F) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨S, -, rfl⟩
      exact S.2.1
    · rintro _ ⟨S, -, rfl⟩
      exact S.2.2.1
    · rintro _ ⟨S, -, rfl⟩
      exact S.2.2.2
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
      exact h S hS S' hS'
  · exact fun h S hS S' hS' => h.nestedOrDisjoint _ (mem_image_of_mem _ hS) _
      (mem_image_of_mem _ hS')

theorem IsLaminar.mono {F F' : Set (InternalCluster n)} (h : IsLaminar F) (hF : F' ⊆ F) :
    IsLaminar F' := fun S hS S' hS' => h S (hF hS) S' (hF hS')

variable (n) in
/-- **The complex of phylogenetic trees** `T_n`: the space of the functions `x` with values in
`[0, ∞]` on the possible clusters for which the clusters `S` with `x S ≠ 0` are pairwise nested or
disjoint. -/
def phylogeneticSpace : Set (InternalCluster n → ℝ≥0∞) := {x | IsLaminar (Function.support x)}

theorem mem_phylogeneticSpace {x : InternalCluster n → ℝ≥0∞} :
    x ∈ phylogeneticSpace n ↔ ∀ S, x S ≠ 0 → ∀ S', x S' ≠ 0 → S.1.NestedOrDisjoint S'.1 := Iff.rfl

/-- The origin of `T_n` is the point of the trees without internal edges. -/
theorem zero_mem_phylogeneticSpace : (0 : InternalCluster n → ℝ≥0∞) ∈ phylogeneticSpace n :=
  fun _ h => (h rfl).elim

/-! ### Metric trees -/

namespace LabeledTree

variable (T : LabeledTree n)

/-- The bijection between the internal edges and the clusters with at least `2` and at most `n - 1`
elements. -/
noncomputable def internalEdgeEquiv : T.internalEdges ≃ T.internalClusters :=
  T.exists_equiv_internalEdges.choose

variable {T} in
theorem coe_internalEdgeEquiv {v c : T.V} (h : s(v, c) ∈ T.internalEdges) (h' : T.Anc v c) :
    (T.internalEdgeEquiv ⟨s(v, c), h⟩ : Finset (Fin (n + 1))) = T.cluster c :=
  T.exists_equiv_internalEdges.choose_spec v c h h'

open scoped Classical in
/-- **The point of a metric tree** with the lengths `ℓ` of the internal edges: the function whose
value on `S` is the length of the internal edge with the cluster `S`, and `0` if there is no such
edge. -/
noncomputable def treePoint (ℓ : T.internalEdges → ℝ≥0∞) (S : InternalCluster n) : ℝ≥0∞ :=
  if h : S.1 ∈ T.internalClusters then ℓ (T.internalEdgeEquiv.symm ⟨S.1, h⟩) else 0

variable {T} {ℓ : T.internalEdges → ℝ≥0∞}

/-- The value of the point of a metric tree on the cluster of an internal edge is the length of this
edge. -/
theorem treePoint_internalEdgeEquiv (a : T.internalEdges) (S : InternalCluster n)
    (h : (T.internalEdgeEquiv a : Finset (Fin (n + 1))) = S.1) : T.treePoint ℓ S = ℓ a := by
  have hS : S.1 ∈ T.internalClusters := h ▸ (T.internalEdgeEquiv a).2
  rw [treePoint, dite_eq_left hS]
  refine congrArg ℓ ((Equiv.symm_apply_eq _).2 (Subtype.ext h.symm))

theorem treePoint_of_notMem {S : InternalCluster n} (h : S.1 ∉ T.internalClusters) :
    T.treePoint ℓ S = 0 := dite_eq_right h

theorem mem_internalClusters_of_treePoint_ne_zero {S : InternalCluster n}
    (h : T.treePoint ℓ S ≠ 0) : S.1 ∈ T.internalClusters := by
  by_contra h'
  exact h (treePoint_of_notMem h')

variable (T ℓ) in
theorem treePoint_mem : T.treePoint ℓ ∈ phylogeneticSpace n := fun _ hS _ hS' =>
  T.isLaminarFamily_internalClusters.nestedOrDisjoint _
    (mem_internalClusters_of_treePoint_ne_zero hS) _
    (mem_internalClusters_of_treePoint_ne_zero hS')

/-- If all lengths are different from `0`, the support of the point of a metric tree is the family
of its clusters. -/
theorem treePoint_ne_zero_iff (hℓ : ∀ a, ℓ a ≠ 0) {S : InternalCluster n} :
    T.treePoint ℓ S ≠ 0 ↔ S.1 ∈ T.internalClusters := by
  refine ⟨mem_internalClusters_of_treePoint_ne_zero, fun h => ?_⟩
  rw [treePoint, dite_eq_left h]
  exact hℓ _

/-- An isomorphism of `n`-trees maps internal edges to internal edges. -/
theorem map_mem_internalEdges {T T' : LabeledTree n} (f : T.graph ≃g T'.graph)
    (hf : ∀ i, f (T.leaf i) = T'.leaf i) {a : Sym2 T.V} (ha : a ∈ T.internalEdges) :
    a.map f ∈ T'.internalEdges := by
  induction a with | h x y =>
  refine ⟨f.map_adj_iff.2 ha.1, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hz
  rintro ⟨i, hi⟩
  rw [← hf] at hi
  exact ha.2 w hw ⟨i, f.injective hi⟩

theorem coe_internalEdgeEquiv_map {T T' : LabeledTree n} (f : T.graph ≃g T'.graph)
    (hf : ∀ i, f (T.leaf i) = T'.leaf i) (a : T.internalEdges) :
    (T'.internalEdgeEquiv ⟨a.1.map f, map_mem_internalEdges f hf a.2⟩ : Finset (Fin (n + 1))) =
      T.internalEdgeEquiv a := by
  have key : ∀ (x y : T.V) (h : s(x, y) ∈ T.internalEdges), T.Anc x y →
      (T'.internalEdgeEquiv ⟨(s(x, y) : Sym2 T.V).map f, map_mem_internalEdges f hf h⟩ :
        Finset (Fin (n + 1))) = T.internalEdgeEquiv ⟨s(x, y), h⟩ := by
    intro x y h hxy
    rw [coe_internalEdgeEquiv h hxy, ← cluster_eq_of_iso f hf]
    refine coe_internalEdgeEquiv (map_mem_internalEdges f hf h) ?_
    rw [← cluster_subset_cluster_iff, cluster_eq_of_iso f hf, cluster_eq_of_iso f hf]
    exact cluster_mono hxy
  obtain ⟨a, ha⟩ := a
  induction a with | h x y =>
  rcases IsAncestor.or_of_adj (r := T.root) T.isTree ha.1 with h | h
  · exact key x y ha h
  · have ha' : s(y, x) ∈ T.internalEdges := by rwa [Sym2.eq_swap]
    have e : (⟨s(x, y), ha⟩ : T.internalEdges) = ⟨s(y, x), ha'⟩ := Subtype.ext Sym2.eq_swap
    rw [e]
    exact key y x ha' h

/-- **Two metric trees with lengths different from `0` have the same point** if and only if there is
an isomorphism between them that preserves the lengths of the internal edges. -/
theorem treePoint_eq_iff {T T' : LabeledTree n} {ℓ : T.internalEdges → ℝ≥0∞}
    {ℓ' : T'.internalEdges → ℝ≥0∞} (hℓ : ∀ a, ℓ a ≠ 0) (hℓ' : ∀ a, ℓ' a ≠ 0) :
    T.treePoint ℓ = T'.treePoint ℓ' ↔
      ∃ (f : T.graph ≃g T'.graph) (hf : ∀ i, f (T.leaf i) = T'.leaf i),
        ∀ a, ℓ' ⟨a.1.map f, map_mem_internalEdges f hf a.2⟩ = ℓ a := by
  constructor
  · intro h
    have hcl : T.internalClusters = T'.internalClusters := by
      ext S
      constructor
      · intro hS
        have := (treePoint_ne_zero_iff hℓ (S := ⟨S, hS.2⟩)).2 hS
        rw [h] at this
        exact (treePoint_ne_zero_iff hℓ').1 this
      · intro hS
        have := (treePoint_ne_zero_iff hℓ' (S := ⟨S, hS.2⟩)).2 hS
        rw [← h] at this
        exact (treePoint_ne_zero_iff hℓ).1 this
    obtain ⟨f, hf⟩ := isIsomorphic_iff_internalClusters.2 hcl
    refine ⟨f, hf, fun a => ?_⟩
    have ha := (T.internalEdgeEquiv a).2
    rw [← treePoint_internalEdgeEquiv (ℓ := ℓ) a ⟨_, ha.2⟩ rfl, h]
    exact (treePoint_internalEdgeEquiv _ _ (coe_internalEdgeEquiv_map f hf a)).symm
  · rintro ⟨f, hf, h⟩
    have hcl := isIsomorphic_iff_internalClusters.1 ⟨f, hf⟩
    funext S
    by_cases hS : S.1 ∈ T.internalClusters
    · obtain ⟨a, ha⟩ := T.internalEdgeEquiv.surjective ⟨S.1, hS⟩
      have ha := congrArg Subtype.val ha
      rw [treePoint_internalEdgeEquiv a S ha, ← h a]
      exact (treePoint_internalEdgeEquiv _ _ ((coe_internalEdgeEquiv_map f hf a).trans ha)).symm
    · rw [treePoint_of_notMem hS, treePoint_of_notMem (hcl ▸ hS)]

/-- **Edges of length `0` are contracted.** Let the tree `T'` arise from `T` by the contraction of
the internal edge between `v` and its child `c`. If this edge has the length `0` and all other
internal edges keep their lengths, then the two metric trees have the same point in `T_n`. -/
theorem treePoint_eq_of_isContraction (hn : 2 ≤ n) {T T' : LabeledTree n} {v c : T.V}
    {φ : T.V → T'.V} (h : IsContraction T T' s(v, c) φ) (he : s(v, c) ∈ T.internalEdges)
    (hvc : T.Anc v c) {ℓ : T.internalEdges → ℝ≥0∞} {ℓ' : T'.internalEdges → ℝ≥0∞}
    (h0 : ℓ ⟨s(v, c), he⟩ = 0)
    (hℓ : ∀ (a : T.internalEdges) (ha : a.1.map φ ∈ T'.internalEdges),
      a.1 ≠ s(v, c) → ℓ' ⟨a.1.map φ, ha⟩ = ℓ a) :
    T.treePoint ℓ = T'.treePoint ℓ' := by
  have hv : v ∉ range T.leaf := he.2 v (Sym2.mem_mk_left v c)
  have hc : c ∉ range T.leaf := he.2 c (Sym2.mem_mk_right v c)
  have hcl := h.internalClusters_eq hn he.1 hvc hv hc
  funext S
  by_cases hSc : S.1 = T.cluster c
  · rw [treePoint_internalEdgeEquiv ⟨s(v, c), he⟩ S ((coe_internalEdgeEquiv he hvc).trans hSc.symm),
      h0, treePoint_of_notMem]
    rw [hcl, hSc]
    exact fun h => h.2 rfl
  · by_cases hS : S.1 ∈ T.internalClusters
    · obtain ⟨x, y, hxy, hxy', hx, hy, hyS⟩ := T.exists_internalEdge hS
      have ha : s(x, y) ∈ T.internalEdges := ⟨hxy, fun z hz => by
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        exacts [hx, hy]⟩
      have hyc : y ≠ c := fun h => hSc (hyS.symm.trans (congrArg T.cluster h))
      obtain ⟨h1, h2⟩ := h.map_internalEdge hn he.1 hvc hv hc ha hxy' hyc
      have hne : s(x, y) ≠ s(v, c) := by
        intro h3
        rcases Sym2.eq_iff.1 h3 with ⟨-, h4⟩ | ⟨h4, h5⟩
        · exact hyc h4
        · rw [h4, h5] at hxy'
          exact he.1.ne (IsAncestor.antisymm T.isTree.connected hvc hxy')
      rw [treePoint_internalEdgeEquiv ⟨_, ha⟩ S ((coe_internalEdgeEquiv ha hxy').trans hyS),
        ← hℓ ⟨_, ha⟩ h1 hne]
      refine (treePoint_internalEdgeEquiv (T := T') ⟨_, h1⟩ S
        ((coe_internalEdgeEquiv h1 h2).trans ?_)).symm
      rw [h.cluster_eq hn he.1 hvc hv hc hyc, hyS]
    · rw [treePoint_of_notMem hS, treePoint_of_notMem]
      rw [hcl]
      exact fun h => hS h.1

end LabeledTree

/-! ### The cubes -/

/-- The **cube** of a laminar family `F` in `T_n`: the set of the points `x` with `x S = 0` for all
`S ∉ F`. -/
def treeCube (F : Set (InternalCluster n)) : Set (InternalCluster n → ℝ≥0∞) :=
  {x | Function.support x ⊆ F}

theorem mem_treeCube {F : Set (InternalCluster n)} {x : InternalCluster n → ℝ≥0∞} :
    x ∈ treeCube F ↔ ∀ S ∉ F, x S = 0 := Function.support_subset_iff'

theorem treeCube_subset {F : Set (InternalCluster n)} (hF : IsLaminar F) :
    treeCube F ⊆ phylogeneticSpace n := fun _ hx => hF.mono hx

/-- The cubes of the laminar families cover the space `T_n`. -/
theorem iUnion_treeCube : ⋃ (F : Set (InternalCluster n)) (_ : IsLaminar F), treeCube F =
    phylogeneticSpace n := by
  refine subset_antisymm (iUnion₂_subset fun F hF => treeCube_subset hF) fun x hx => ?_
  exact mem_iUnion₂.2 ⟨Function.support x, hx, Subset.rfl⟩

/-- **Two cubes meet in a common face**, the cube of the common clusters. -/
theorem treeCube_inter (F F' : Set (InternalCluster n)) :
    treeCube F ∩ treeCube F' = treeCube (F ∩ F') := by
  ext x
  exact subset_inter_iff.symm

theorem isClosed_treeCube (F : Set (InternalCluster n)) : IsClosed (treeCube F) := by
  have : treeCube F = ⋂ S ∉ F, {x : InternalCluster n → ℝ≥0∞ | x S = 0} := by
    ext x
    rw [mem_treeCube, mem_iInter₂]
    rfl
  rw [this]
  exact isClosed_iInter fun S => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply S) continuous_const

variable (n) in
/-- The space `T_n` is compact. -/
theorem isCompact_phylogeneticSpace : IsCompact (phylogeneticSpace n) := by
  rw [← iUnion_treeCube]
  exact (isClosed_iUnion_of_finite fun F => isClosed_iUnion_of_finite fun _ =>
    isClosed_treeCube F).isCompact

open scoped Classical in
/-- The cube of a family `F` is homeomorphic to `[0, ∞]^F`. -/
noncomputable def treeCubeHomeomorph (F : Set (InternalCluster n)) :
    treeCube F ≃ₜ (F → ℝ≥0∞) where
  toFun x S := x.1 S
  invFun y := ⟨fun S => if h : S ∈ F then y ⟨S, h⟩ else 0, mem_treeCube.2 fun _ h =>
    dite_eq_right h⟩
  left_inv x := by
    refine Subtype.ext (funext fun S => ?_)
    by_cases h : S ∈ F
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (mem_treeCube.1 x.2 S h).symm
  right_inv y := funext fun S => dite_eq_left S.2
  continuous_toFun := continuous_pi fun S =>
    (continuous_apply S.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun S => ?_) _
    by_cases h : S ∈ F
    · simpa [h] using continuous_apply (⟨S, h⟩ : F)
    · simpa [h] using continuous_const

theorem treeCubeHomeomorph_apply (F : Set (InternalCluster n)) (x : treeCube F) (S : F) :
    treeCubeHomeomorph F x S = x.1 S := rfl

/-- The cube of a family `F` is homeomorphic to the cube `[0, 1]^F`. -/
noncomputable def treeCubeHomeomorphUnitCube (F : Set (InternalCluster n)) :
    treeCube F ≃ₜ (F → unitInterval) :=
  (treeCubeHomeomorph F).trans
    (Homeomorph.piCongrRight fun _ => ENNReal.orderIsoUnitIntervalBirational.toHomeomorph)

/-- **The open faces of the cubes**: the points `x` for which `F` is the set of the clusters with a
nonzero coordinate and `D` the set of the clusters with the coordinate `∞`. For `D = ∅` this is the
open cube of the trees with the family `F` and finite lengths. -/
def openCube (F D : Set (InternalCluster n)) : Set (InternalCluster n → ℝ≥0∞) :=
  {x | Function.support x = F ∧ {S | x S = ∞} = D}

/-- **Every point of `T_n` lies in exactly one open face** of the cubes, given by a laminar family
`F` and a subset `D ⊆ F`. -/
theorem existsUnique_mem_openCube {x : InternalCluster n → ℝ≥0∞} (hx : x ∈ phylogeneticSpace n) :
    ∃! p : Set (InternalCluster n) × Set (InternalCluster n),
      IsLaminar p.1 ∧ p.2 ⊆ p.1 ∧ x ∈ openCube p.1 p.2 := by
  refine ⟨(Function.support x, {S | x S = ∞}), ⟨hx, fun S hS => ?_, rfl, rfl⟩, ?_⟩
  · rw [Function.mem_support, show x S = ∞ from hS]
    exact ENNReal.top_ne_zero
  · rintro ⟨F, D⟩ ⟨-, -, h1, h2⟩
    exact Prod.ext h1.symm h2.symm

/-- The open face given by `F` and `D ⊆ F` is homeomorphic to the open cube `(0, ∞)^(F ∖ D)`. -/
noncomputable def openCubeHomeomorph {F D : Set (InternalCluster n)} (hD : D ⊆ F) :
    openCube F D ≃ₜ (↥(F \ D) → Ioo (0 : ℝ≥0∞) ∞) := by
  classical
  refine
    { toFun := fun x S => ⟨x.1 S, ?_, ?_⟩
      invFun := fun y => ⟨fun S => if h : S ∈ F \ D then (y ⟨S, h⟩).1 else if S ∈ D then ∞ else 0,
        ?_, ?_⟩
      left_inv := fun x => Subtype.ext (funext fun S => ?_)
      right_inv := fun y => funext fun S => Subtype.ext (dite_eq_left S.2)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact pos_iff_ne_zero.2 (x.2.1.ge S.2.1)
  · exact lt_top_iff_ne_top.2 fun h => S.2.2 (x.2.2.le h)
  · ext S
    rw [Function.mem_support]
    by_cases h : S ∈ F \ D
    · rw [dite_eq_left h]
      exact iff_of_true (y ⟨S, h⟩).2.1.ne' h.1
    · rw [dite_eq_right h]
      by_cases h' : S ∈ D
      · rw [ite_eq_left h']
        exact iff_of_true ENNReal.top_ne_zero (hD h')
      · rw [ite_eq_right h']
        exact iff_of_false (fun h => h rfl) fun h1 => h ⟨h1, h'⟩
  · ext S
    rw [mem_ofPred_eq]
    beta_reduce
    by_cases h : S ∈ F \ D
    · rw [dite_eq_left h]
      exact iff_of_false (y ⟨S, h⟩).2.2.ne h.2
    · rw [dite_eq_right h]
      by_cases h' : S ∈ D
      · rw [ite_eq_left h']
        exact iff_of_true rfl h'
      · rw [ite_eq_right h']
        exact iff_of_false ENNReal.zero_ne_top h'
  · dsimp only
    by_cases h : S ∈ F \ D
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      by_cases h' : S ∈ D
      · rw [ite_eq_left h']
        exact (x.2.2.ge h').symm
      · rw [ite_eq_right h']
        by_contra h1
        exact h ⟨x.2.1.le (Ne.symm h1), h'⟩
  · exact continuous_pi fun S =>
      ((continuous_apply S.1).comp continuous_subtype_val).subtype_mk _
  · refine Continuous.subtype_mk (continuous_pi fun S => ?_) _
    by_cases h : S ∈ F \ D
    · simp only [h, dite_true]
      exact continuous_subtype_val.comp (continuous_apply (⟨S, h⟩ : ↥(F \ D)))
    · simpa only [h, dite_false] using continuous_const

/-- The points of the metric trees with the underlying tree `T` form the cube of the family of the
clusters of `T`. -/
theorem range_treePoint (T : LabeledTree n) :
    range T.treePoint = treeCube {S | S.1 ∈ T.internalClusters} := by
  ext x
  constructor
  · rintro ⟨ℓ, rfl⟩ S hS
    exact LabeledTree.mem_internalClusters_of_treePoint_ne_zero hS
  · intro hx
    refine ⟨fun a => x ⟨_, (T.internalEdgeEquiv a).2.2⟩, funext fun S => ?_⟩
    by_cases hS : S.1 ∈ T.internalClusters
    · obtain ⟨a, ha⟩ := T.internalEdgeEquiv.surjective ⟨S.1, hS⟩
      have ha := congrArg Subtype.val ha
      rw [LabeledTree.treePoint_internalEdgeEquiv a S ha]
      exact congrArg x (Subtype.ext ha)
    · rw [LabeledTree.treePoint_of_notMem hS, mem_treeCube.1 hx S hS]

/-- **Every point of `T_n` is the point of a metric tree** with lengths in `(0, ∞]`. -/
theorem exists_treePoint_eq (hn : 2 ≤ n) {x : InternalCluster n → ℝ≥0∞}
    (hx : x ∈ phylogeneticSpace n) :
    ∃ (T : LabeledTree n) (ℓ : T.internalEdges → ℝ≥0∞), (∀ a, ℓ a ≠ 0) ∧ T.treePoint ℓ = x := by
  have hF := isLaminar_iff.1 (show IsLaminar (Function.support x) from hx)
  have hcl := hF.internalClusters_toLabeledTree hn
  have hmem : ∀ S : InternalCluster n, S.1 ∈ (hF.toLabeledTree hn).internalClusters ↔ x S ≠ 0 := by
    intro S
    rw [hcl, Subtype.val_injective.mem_set_image, Function.mem_support]
  have hx' : x ∈ range (hF.toLabeledTree hn).treePoint := by
    rw [range_treePoint, mem_treeCube]
    intro S hS
    by_contra h
    exact hS ((hmem S).2 h)
  obtain ⟨ℓ, hℓ⟩ := hx'
  refine ⟨hF.toLabeledTree hn, ℓ, fun a => ?_, hℓ⟩
  have ha := ((hF.toLabeledTree hn).internalEdgeEquiv a).2
  rw [← LabeledTree.treePoint_internalEdgeEquiv (ℓ := ℓ) a ⟨_, ha.2⟩ rfl, hℓ]
  exact (hmem ⟨_, ha.2⟩).1 ha

/-! ### The link of the origin -/

variable (n) in
/-- The graph on the possible clusters in which two different clusters are adjacent if they are
nested or disjoint. -/
def compatibilityGraph : SimpleGraph (InternalCluster n) where
  Adj S S' := S ≠ S' ∧ S.1.NestedOrDisjoint S'.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (n) in
/-- **The link of the origin** in `T_n`: the simplicial complex of the nonempty laminar families.
The simplices correspond to the cubes different from the origin, and their vertices to the edges of
the cube at the origin. -/
def originLink : AbstractSimplicialComplex (InternalCluster n) :=
  (compatibilityGraph n).cliqueComplex

theorem mem_originLink {σ : Finset (InternalCluster n)} :
    σ ∈ originLink n ↔ σ.Nonempty ∧ IsLaminar (σ : Set (InternalCluster n)) := by
  rw [originLink, mem_cliqueComplex_iff]
  refine and_congr_right fun _ => ⟨fun h S hS S' hS' => ?_, fun h S hS S' hS' hne =>
    ⟨hne, h S hS S' hS'⟩⟩
  rcases eq_or_ne S S' with rfl | hne
  exacts [.of_subset Finset.Subset.rfl, (h hS hS' hne).2]

/-- **The simplices of the link of the origin have at most `n - 2` vertices**: a cube of `T_n` has
at most the dimension `n - 2`. -/
theorem card_le_of_mem_originLink (hn : 2 ≤ n) {σ : Finset (InternalCluster n)}
    (hσ : σ ∈ originLink n) : σ.card ≤ n - 2 := by
  have hF := isLaminar_iff.1 (mem_originLink.1 hσ).2
  have h := (hF.toLabeledTree hn).ncard_internalEdges_le hn
  rwa [LabeledTree.ncard_internalEdges, hF.internalClusters_toLabeledTree hn,
    ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset] at h

open AbstractSimplicialComplex in
/-- **The realization of the complex of the laminar families is the link of the origin**: it is
homeomorphic to the space of the points of `T_n` whose coordinates have the sum `1`. The
homeomorphism is given by the barycentric coordinates. -/
theorem exists_homeomorph_originLink (n : ℕ) :
    ∃ e : (originLink n).Realization ≃ₜ {x // x ∈ phylogeneticSpace n ∧ ∑ S, x S = 1},
      ∀ y S, (e y).1 S = ENNReal.ofReal (y.1 S) := by
  have hy : ∀ y : (originLink n).Realization, (∀ S, 0 ≤ y.1 S) ∧ ∑ S, y.1 S = 1 ∧
      IsLaminar {S | y.1 S ≠ 0} := by
    intro y
    obtain ⟨h0, h1, h2⟩ := mem_range_realization_coe_iff.1 ⟨y, rfl⟩
    refine ⟨h0, h1, fun S hS S' hS' => (mem_originLink.1 h2).2 S ?_ S' ?_⟩
    · simpa using hS
    · simpa using hS'
  have hsum : ∀ x : InternalCluster n → ℝ, (∀ S, 0 ≤ x S) →
      ∑ S, ENNReal.ofReal (x S) = ENNReal.ofReal (∑ S, x S) := fun x hx =>
    (ENNReal.ofReal_sum_of_nonneg fun S _ => hx S).symm
  let f : (originLink n).Realization → {x // x ∈ phylogeneticSpace n ∧ ∑ S, x S = 1} := fun y =>
    ⟨fun S => ENNReal.ofReal (y.1 S), fun S hS S' hS' => (hy y).2.2 S
      (fun h => hS (by beta_reduce; rw [h, ENNReal.ofReal_zero])) S'
      (fun h => hS' (by beta_reduce; rw [h, ENNReal.ofReal_zero])), by
      rw [hsum _ (hy y).1, (hy y).2.1, ENNReal.ofReal_one]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun S => ENNReal.continuous_ofReal.comp ?_) _
    exact (continuous_apply S).comp (continuous_realization_coe (originLink n))
  have hbij : Function.Bijective f := by
    constructor
    · intro y z h
      refine Subtype.ext (DFunLike.ext _ _ fun S => ?_)
      have h1 := congrFun (congrArg Subtype.val h) S
      exact (ENNReal.ofReal_eq_ofReal_iff ((hy y).1 S) ((hy z).1 S)).1 h1
    · rintro ⟨x, hx, hx1⟩
      have hxt : ∀ S, x S ≠ ∞ := fun S h => by
        have := Finset.single_le_sum (f := x) (fun _ _ => zero_le) (Finset.mem_univ S)
        rw [hx1, h] at this
        exact ENNReal.one_ne_top (top_le_iff.1 this)
      have hx' : (fun S => (x S).toReal) ∈
          range fun y : (originLink n).Realization => (y.1 : InternalCluster n → ℝ) := by
        refine mem_range_realization_coe_iff.2 ⟨fun S => ENNReal.toReal_nonneg, ?_, ?_⟩
        · rw [← ENNReal.toReal_sum fun S _ => hxt S, hx1, ENNReal.toReal_one]
        · have h0 : ∃ S, x S ≠ 0 := by
            by_contra! h
            simp [h] at hx1
          obtain ⟨S₀, hS₀⟩ := h0
          have hne : ∀ S, (x S).toReal ≠ 0 → x S ≠ 0 := fun S h h' => h (by rw [h']; rfl)
          refine mem_originLink.2 ⟨⟨S₀, ?_⟩, fun S hS S' hS' => hx S (hne S ?_) S' (hne S' ?_)⟩
          · simpa [ENNReal.toReal_eq_zero_iff, hxt] using hS₀
          · simpa using hS
          · simpa using hS'
      obtain ⟨y, hy'⟩ := hx'
      refine ⟨y, Subtype.ext (funext fun S => ?_)⟩
      change ENNReal.ofReal (y.1 S) = x S
      rw [show y.1 S = (x S).toReal from congrFun hy' S, ENNReal.ofReal_toReal (hxt S)]
  have : CompactSpace (originLink n).Realization :=
    compactSpace_realization_of_finite_faces _ (toFinite _)
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun _ _ => rfl⟩

/-! ### The spaces for three and four leaves -/

/-- There are three possible clusters for `n = 3`. -/
theorem card_internalCluster_three : Fintype.card (InternalCluster 3) = 3 := by decide

/-- **The space `T_3` consists of three segments `[0, ∞]` with the common end `0`**: it is the set
of the functions on the three possible clusters with at most one nonzero value. -/
theorem mem_phylogeneticSpace_three_iff {x : InternalCluster 3 → ℝ≥0∞} :
    x ∈ phylogeneticSpace 3 ↔ ∀ S S', S ≠ S' → x S = 0 ∨ x S' = 0 := by
  have key : ∀ S S' : InternalCluster 3, S.1.NestedOrDisjoint S'.1 → S = S' := by
    simp only [Finset.nestedOrDisjoint_def]
    decide
  rw [mem_phylogeneticSpace]
  constructor
  · intro h S S' hne
    by_contra! h'
    exact hne (key S S' (h S h'.1 S' h'.2))
  · intro h S hS S' hS'
    by_cases hne : S = S'
    · exact hne ▸ .of_subset Finset.Subset.rfl
    · exact ((h S S' hne).elim hS hS').elim

/-- The side with two elements of the partition `{S, Sᶜ}` of `{0, …, 4}`. -/
def twoElementSide (S : InternalCluster 4) : {s : Finset (Fin 5) // s.card = 2} :=
  if h : S.1.card = 2 then ⟨S.1, h⟩ else ⟨S.1ᶜ, by
    have := S.2
    rw [Finset.card_compl, Fintype.card_fin]
    omega⟩

/-- **The link of the origin in `T_4` is the Petersen graph.** It has no simplices with more than
two vertices (`TopComb.card_le_of_mem_originLink`), and its graph is isomorphic to the graph of the
subsets of `{0, …, 4}` with two elements, in which disjoint subsets are adjacent. A cluster `S`
corresponds to the side with two elements of the partition `{S, Sᶜ}`. -/
theorem exists_iso_petersen :
    ∃ e : compatibilityGraph 4 ≃g kneserGraph (Fin 5) 2, ∀ S, e S = twoElementSide S := by
  have hinj : Function.Injective twoElementSide := by decide
  have hcard : Fintype.card (InternalCluster 4) =
      Fintype.card {s : Finset (Fin 5) // s.card = 2} := by decide
  have hadj : ∀ S S' : InternalCluster 4, (kneserGraph (Fin 5) 2).Adj (twoElementSide S)
      (twoElementSide S') ↔ (compatibilityGraph 4).Adj S S' := by
    change ∀ S S' : InternalCluster 4, twoElementSide S ≠ twoElementSide S' ∧
      Disjoint (twoElementSide S).1 (twoElementSide S').1 ↔ S ≠ S' ∧ S.1.NestedOrDisjoint S'.1
    simp only [Finset.nestedOrDisjoint_def]
    decide +kernel
  exact ⟨⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩),
    fun {S S'} => hadj S S'⟩, fun _ => rfl⟩

end TopComb
