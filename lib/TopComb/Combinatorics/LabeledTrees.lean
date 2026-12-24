module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Trees with labelled leaves and their clusters

Let `G` be a tree with a root `r`. A vertex `v` is an *ancestor* of `x` if every walk from `r` to
`x` passes through `v` (`TopComb.IsAncestor`). This is a partial order, the ancestors of a vertex
form a chain, and two vertices are adjacent if and only if one of them covers the other one
(`TopComb.IsAncestor.adj_iff`).

An `n`-*tree* (`TopComb.LabeledTree n`) is a finite tree without vertices of degree `2` whose leaves
are labelled by `0, …, n`; the leaf `0` is the root. The *cluster* of a vertex `v` is the set of the
labels of the leaves that have `v` as an ancestor (`TopComb.LabeledTree.cluster`).

* `TopComb.LabeledTree.cluster_subset_cluster_iff`: `v` is an ancestor of `x` if and only if the
  cluster of `x` is contained in the cluster of `v`. In particular a vertex is determined by its
  cluster (`TopComb.LabeledTree.cluster_injective`).
* `TopComb.LabeledTree.cluster_nestedOrDisjoint`: two clusters are nested or disjoint.
* `TopComb.LabeledTree.isIsomorphic_iff`: **two `n`-trees are isomorphic if and only if they have
  the same clusters.**

## References

* P. Buneman, *The recovery of trees from measures of dissimilarity*, in: Mathematics in the
  Archaeological and Historical Sciences, Edinburgh University Press, 1971, 387–395.
* C. Semple, M. Steel, *Phylogenetics*, Oxford University Press, 2003, Section 3.5.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Subsection 9.2.6, p. 145.
-/

@[expose] public section

open SimpleGraph Set

namespace TopComb

/-! ### The ancestor order of a rooted tree -/

section Ancestor

variable {V : Type*} {G : SimpleGraph V} {r u v w x : V}

variable (G r) in
/-- The vertex `v` is an **ancestor** of `x`, for the root `r`: every walk from `r` to `x` passes
through `v`. Every vertex is an ancestor of itself. -/
def IsAncestor (v x : V) : Prop := ∀ p : G.Walk r x, v ∈ p.support

namespace IsAncestor

theorem refl (x : V) : IsAncestor G r x x := fun p => p.end_mem_support

theorem root (x : V) : IsAncestor G r r x := fun p => p.start_mem_support

theorem trans (h : IsAncestor G r u v) (h' : IsAncestor G r v x) : IsAncestor G r u x := by
  classical
  exact fun p => p.support_takeUntil_subset_support (h' p) (h (p.takeUntil v (h' p)))

theorem antisymm (hG : G.Connected) (h : IsAncestor G r v x) (h' : IsAncestor G r x v) : v = x := by
  classical
  obtain ⟨p, hp⟩ := (hG r x).exists_isPath
  by_contra hne
  exact Walk.endpoint_notMem_support_takeUntil hp (h p) (Ne.symm hne) (h' _)

theorem eq_root (h : IsAncestor G r v r) : v = r := by
  simpa using h .nil

theorem iff_mem_support (hG : G.IsAcyclic) {p : G.Walk r x} (hp : p.IsPath) :
    IsAncestor G r v x ↔ v ∈ p.support := by
  classical
  refine ⟨fun h => h p, fun h q => q.support_toPath_subset_support ?_⟩
  rwa [← congrArg (fun p : G.Path r x => p.1.support)
    ((hG.subsingleton_path r x).elim ⟨p, hp⟩ q.toPath)]

/-- If `v` is adjacent to `x` and `x` is not an ancestor of `v`, then the ancestors of `x` are `x`
and the ancestors of `v`. -/
theorem iff_of_adj (hG : G.IsTree) (hvx : G.Adj v x) (h : ¬ IsAncestor G r x v) :
    IsAncestor G r u x ↔ u = x ∨ IsAncestor G r u v := by
  obtain ⟨p, hp⟩ := (hG.connected r v).exists_isPath
  have hx : x ∉ p.support := fun h' => h ((iff_mem_support hG.isAcyclic hp).2 h')
  rw [iff_mem_support hG.isAcyclic (hp.concat hx hvx), Walk.support_concat, List.mem_append,
    List.mem_singleton, or_comm, iff_mem_support hG.isAcyclic hp]

/-- One of two adjacent vertices is an ancestor of the other one. -/
theorem or_of_adj (hG : G.IsTree) (hvx : G.Adj v x) : IsAncestor G r v x ∨ IsAncestor G r x v := by
  by_cases h : IsAncestor G r x v
  · exact Or.inr h
  · exact Or.inl ((iff_of_adj hG hvx h).2 (Or.inr (refl v)))

/-- **Induction from the root**: every vertex `x ≠ r` has a neighbour `y`, its parent, such that the
ancestors of `x` are `x` and the ancestors of `y`. -/
theorem induction (hG : G.IsTree) {P : V → Prop} (root : P r)
    (step : ∀ x y, G.Adj y x → (∀ u, IsAncestor G r u x ↔ u = x ∨ IsAncestor G r u y) →
      ¬ IsAncestor G r x y → P y → P x) (x : V) : P x := by
  obtain ⟨p, hp⟩ := (hG.connected r x).exists_isPath
  induction p using Walk.concatRec with
  | Hnil => exact root
  | @Hconcat u v w p h ih =>
    obtain ⟨hp', hw⟩ := (Walk.isPath_concat h).1 hp
    have hn : ¬ IsAncestor G u w v := fun h' => hw (h' p)
    exact step w v h (fun u => iff_of_adj hG h hn) hn (ih root step hp')

theorem exists_parent (hG : G.IsTree) (hx : x ≠ r) :
    ∃ y, G.Adj y x ∧ (∀ u, IsAncestor G r u x ↔ u = x ∨ IsAncestor G r u y) ∧
      ¬ IsAncestor G r x y := by
  have := induction (r := r) hG (P := fun x => x ≠ r → ∃ y, G.Adj y x ∧
    (∀ u, IsAncestor G r u x ↔ u = x ∨ IsAncestor G r u y) ∧ ¬ IsAncestor G r x y)
    (fun h => (h rfl).elim) (fun x y h1 h2 h3 _ _ => ⟨y, h1, h2, h3⟩) x
  exact this hx

/-- **The ancestors of a vertex form a chain.** -/
theorem total (hG : G.IsTree) : ∀ {x : V}, IsAncestor G r u x → IsAncestor G r v x →
    IsAncestor G r u v ∨ IsAncestor G r v u := by
  intro x
  refine induction (r := r) hG (P := fun x => IsAncestor G r u x → IsAncestor G r v x →
    IsAncestor G r u v ∨ IsAncestor G r v u) (fun hu hv => ?_) (fun x y _ h _ ih hu hv => ?_) x
  · rw [eq_root hu, eq_root hv]
    exact Or.inl (refl r)
  · rcases (h u).1 hu with rfl | hu'
    · exact Or.inr hv
    · rcases (h v).1 hv with rfl | hv'
      · exact Or.inl hu
      · exact ih hu' hv'

/-- A vertex `v` that is an ancestor of `x ≠ v` has a neighbour, its child, that is an ancestor of
`x` and has `v` as an ancestor. -/
theorem exists_child (hG : G.IsTree) : ∀ {x : V}, IsAncestor G r v x → v ≠ x →
    ∃ c, G.Adj v c ∧ IsAncestor G r v c ∧ IsAncestor G r c x := by
  intro x
  refine induction (r := r) hG (P := fun x => IsAncestor G r v x → v ≠ x →
    ∃ c, G.Adj v c ∧ IsAncestor G r v c ∧ IsAncestor G r c x) (fun hu hv => ?_)
    (fun x y hyx h _ ih hv hvx => ?_) x
  · exact (hv (eq_root hu)).elim
  · have hv' := ((h v).1 hv).resolve_left hvx
    rcases eq_or_ne v y with rfl | hne
    · exact ⟨x, hyx, hv, refl x⟩
    · obtain ⟨c, h1, h2, h3⟩ := ih hv' hne
      exact ⟨c, h1, h2, (h c).2 (Or.inr h3)⟩

/-- An adjacent ancestor `v` of `x` is covered by `x`: no other vertex lies between them. -/
theorem eq_or_eq_of_adj (hG : G.IsTree) (hvx : G.Adj v x) (h : IsAncestor G r v x)
    (h1 : IsAncestor G r v w) (h2 : IsAncestor G r w x) : w = v ∨ w = x := by
  have hn : ¬ IsAncestor G r x v := fun h' => hvx.ne (antisymm hG.connected h h')
  rcases (iff_of_adj hG hvx hn).1 h2 with h3 | h3
  · exact Or.inr h3
  · exact Or.inl (antisymm hG.connected h3 h1)

/-- **Adjacency in terms of ancestors**: two vertices are adjacent if and only if one of them is an
ancestor of the other one, they are different, and no other vertex lies between them. -/
theorem adj_iff (hG : G.IsTree) : G.Adj v x ↔ v ≠ x ∧
    ((IsAncestor G r v x ∧ ∀ w, IsAncestor G r v w → IsAncestor G r w x → w = v ∨ w = x) ∨
      (IsAncestor G r x v ∧ ∀ w, IsAncestor G r x w → IsAncestor G r w v → w = v ∨ w = x)) := by
  have key : ∀ {v x}, v ≠ x → IsAncestor G r v x →
      (∀ w, IsAncestor G r v w → IsAncestor G r w x → w = v ∨ w = x) → G.Adj v x := by
    intro v x hne h h'
    obtain ⟨c, h1, h2, h3⟩ := exists_child hG h hne
    rcases h' c h2 h3 with rfl | rfl
    exacts [(h1.ne rfl).elim, h1]
  constructor
  · intro h
    refine ⟨h.ne, (or_of_adj (r := r) hG h).imp (fun h' => ⟨h', fun w => ?_⟩)
      fun h' => ⟨h', fun w h1 h2 => ?_⟩⟩
    · exact eq_or_eq_of_adj hG h h'
    · exact (eq_or_eq_of_adj hG h.symm h' h1 h2).symm
  · rintro ⟨hne, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact key hne h h'
    · exact (key hne.symm h fun w h1 h2 => (h' w h1 h2).symm).symm

/-- A vertex has at most one adjacent ancestor. -/
theorem eq_of_adj (hG : G.IsTree) (hu : G.Adj u x) (hv : G.Adj v x) (hu' : IsAncestor G r u x)
    (hv' : IsAncestor G r v x) : u = v := by
  rcases total hG hu' hv' with h | h
  · exact ((eq_or_eq_of_adj hG hu hu' h hv').resolve_right hv.ne).symm
  · exact (eq_or_eq_of_adj hG hv hv' h hu').resolve_right hu.ne

/-- Isomorphisms of graphs preserve ancestors. -/
theorem map_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    IsAncestor H (e r) (e v) (e x) ↔ IsAncestor G r v x := by
  constructor
  · intro h p
    have := h (p.map e.toHom)
    rw [Walk.support_map, List.mem_map] at this
    obtain ⟨a, ha, hav⟩ := this
    rwa [← e.injective hav]
  · intro h p
    have h1 := h ((p.map e.symm.toHom).copy (e.symm_apply_apply r) (e.symm_apply_apply x))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at h1
    obtain ⟨a, ha, hav⟩ := h1
    rwa [← hav, show e (e.symm.toHom a) = a from e.apply_symm_apply a]

end IsAncestor

end Ancestor

/-! ### Trees with labelled leaves -/

/-- **An `n`-tree**: a finite tree without vertices of degree `2` whose leaves, the vertices of
degree `1`, are labelled by `0, …, n`. The leaf with the label `0` is the root. -/
structure LabeledTree (n : ℕ) where
  /-- The vertices of the tree. -/
  V : Type
  /-- The tree is finite. -/
  [finite : Finite V]
  /-- The edges of the tree. -/
  graph : SimpleGraph V
  /-- The graph is a tree. -/
  isTree : graph.IsTree
  /-- The leaf with a given label. -/
  leaf : Fin (n + 1) → V
  /-- Different leaves have different labels. -/
  leaf_injective : Function.Injective leaf
  /-- The labelled vertices are the vertices of degree one. -/
  ncard_eq_one_iff : ∀ v, (graph.neighborSet v).ncard = 1 ↔ v ∈ range leaf
  /-- There are no vertices of degree two. -/
  ncard_ne_two : ∀ v, (graph.neighborSet v).ncard ≠ 2

namespace LabeledTree

variable {n : ℕ} (T : LabeledTree n)

attribute [instance] LabeledTree.finite

/-- The root of an `n`-tree, the leaf with the label `0`. -/
def root : T.V := T.leaf 0

/-- An **isomorphism** of `n`-trees: an isomorphism of the graphs that preserves the labels of the
leaves. -/
def IsIsomorphic (T T' : LabeledTree n) : Prop :=
  ∃ e : T.graph ≃g T'.graph, ∀ i, e (T.leaf i) = T'.leaf i

theorem IsIsomorphic.refl : IsIsomorphic T T := ⟨.refl, fun _ => rfl⟩

variable {T} in
theorem IsIsomorphic.symm {T' : LabeledTree n} (h : IsIsomorphic T T') : IsIsomorphic T' T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i => by rw [← he, e.symm_apply_apply]⟩

variable {T} in
theorem IsIsomorphic.trans {T' T'' : LabeledTree n} (h : IsIsomorphic T T')
    (h' : IsIsomorphic T' T'') : IsIsomorphic T T'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun i => (congrArg e' (he i)).trans (he' i)⟩

/-- The vertex `v` is an ancestor of `x` in an `n`-tree. -/
abbrev Anc (v x : T.V) : Prop := IsAncestor T.graph T.root v x

theorem ncard_leaf (i : Fin (n + 1)) : (T.graph.neighborSet (T.leaf i)).ncard = 1 :=
  (T.ncard_eq_one_iff _).2 ⟨i, rfl⟩

/-- A leaf different from the root is an ancestor only of itself. -/
theorem eq_leaf_of_anc {i : Fin (n + 1)} (hi : i ≠ 0) {x : T.V} (h : T.Anc (T.leaf i) x) :
    x = T.leaf i := by
  by_contra hne
  obtain ⟨c, h1, h2, -⟩ := IsAncestor.exists_child T.isTree h (Ne.symm hne)
  obtain ⟨y, h3, h4, h5⟩ := IsAncestor.exists_parent (r := T.root) T.isTree
    (T.leaf_injective.ne hi)
  obtain ⟨a, ha⟩ := ncard_eq_one.1 (T.ncard_leaf i)
  have hc : c = a := by simpa [ha] using (T.graph.mem_neighborSet _ _).2 h1
  have hy : y = a := by simpa [ha] using (T.graph.mem_neighborSet _ _).2 h3.symm
  rw [← hy] at hc
  exact h5 (hc ▸ h2)

/-- A vertex that is not a leaf has two different children. -/
theorem exists_two_children {v : T.V} (hv : v ∉ range T.leaf) :
    ∃ c c', c ≠ c' ∧ T.graph.Adj v c ∧ T.graph.Adj v c' ∧ T.Anc v c ∧ T.Anc v c' := by
  have h1 : (T.graph.neighborSet v).ncard ≠ 1 := fun h => hv ((T.ncard_eq_one_iff v).1 h)
  have h2 := T.ncard_ne_two v
  have h0 : (T.graph.neighborSet v).ncard ≠ 0 := by
    have hne : v ≠ T.root := fun h => hv ⟨0, h.symm⟩
    obtain ⟨y, hy, -⟩ := IsAncestor.exists_parent T.isTree hne
    exact ncard_ne_zero_of_mem (T.graph.mem_neighborSet _ _ |>.2 hy.symm)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (two_lt_ncard_iff (toFinite _)).1 (by omega : 2 < (T.graph.neighborSet v).ncard)
  have huniq : ∀ {a b}, T.graph.Adj v a → T.graph.Adj v b → a ≠ b → T.Anc v a ∨ T.Anc v b := by
    intro a b ha hb hab
    by_contra! h
    exact hab (IsAncestor.eq_of_adj T.isTree ha.symm hb.symm
      ((IsAncestor.or_of_adj T.isTree ha).resolve_left h.1)
      ((IsAncestor.or_of_adj T.isTree hb).resolve_left h.2))
  rcases huniq ha hb hab with h | h
  · rcases huniq hb hc hbc with h' | h'
    exacts [⟨a, b, hab, ha, hb, h, h'⟩, ⟨a, c, hac, ha, hc, h, h'⟩]
  · rcases huniq ha hc hac with h' | h'
    exacts [⟨a, b, hab, ha, hb, h', h⟩, ⟨b, c, hbc, hb, hc, h, h'⟩]

/-- Every vertex is an ancestor of a leaf. -/
theorem exists_anc_leaf (v : T.V) : ∃ i, T.Anc v (T.leaf i) := by
  have hwf : WellFounded fun a b : T.V => T.Anc b a ∧ b ≠ a := by
    have : IsTrans T.V fun a b : T.V => T.Anc b a ∧ b ≠ a := ⟨fun a b c h h' =>
      ⟨h'.1.trans h.1, by
        rintro rfl
        exact h.2 (IsAncestor.antisymm T.isTree.connected h.1 h'.1)⟩⟩
    have : Std.Irrefl fun a b : T.V => T.Anc b a ∧ b ≠ a := ⟨fun a h => h.2 rfl⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | h v ih =>
    by_cases hv : v ∈ range T.leaf
    · obtain ⟨i, rfl⟩ := hv
      exact ⟨i, .refl _⟩
    · obtain ⟨c, -, -, hc, -, hc', -⟩ := T.exists_two_children hv
      obtain ⟨i, hi⟩ := ih c ⟨hc', hc.ne⟩
      exact ⟨i, hc'.trans hi⟩

open scoped Classical in
/-- **The cluster of a vertex** `v`: the set of the labels of the leaves that have `v` as an
ancestor. -/
noncomputable def cluster (v : T.V) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => T.Anc v (T.leaf i)

variable {T}

@[simp] theorem mem_cluster {v : T.V} {i : Fin (n + 1)} :
    i ∈ T.cluster v ↔ T.Anc v (T.leaf i) := by
  simp [cluster]

variable (T) in
theorem cluster_nonempty (v : T.V) : (T.cluster v).Nonempty :=
  (T.exists_anc_leaf v).imp fun _ => mem_cluster.2

theorem cluster_root : T.cluster T.root = Finset.univ := by
  ext i
  simpa using IsAncestor.root _

theorem zero_mem_cluster_iff {v : T.V} : 0 ∈ T.cluster v ↔ v = T.root := by
  rw [mem_cluster]
  exact ⟨fun h => IsAncestor.eq_root h, fun h => h ▸ .refl _⟩

/-- The cluster of a leaf different from the root is the set of its label. -/
theorem cluster_leaf {i : Fin (n + 1)} (hi : i ≠ 0) : T.cluster (T.leaf i) = {i} := by
  ext j
  rw [mem_cluster, Finset.mem_singleton]
  exact ⟨fun h => T.leaf_injective (T.eq_leaf_of_anc hi h), fun h => h ▸ .refl _⟩

theorem cluster_mono {v x : T.V} (h : T.Anc v x) : T.cluster x ⊆ T.cluster v := fun _ hi =>
  mem_cluster.2 (h.trans (mem_cluster.1 hi))

/-- The cluster of a child is a proper subset. -/
theorem cluster_ssubset_of_adj {v c : T.V} (h : T.graph.Adj v c) (h' : T.Anc v c) :
    T.cluster c ⊂ T.cluster v := by
  refine (cluster_mono h').ssubset_of_ne fun heq => ?_
  by_cases hv : v ∈ range T.leaf
  · obtain ⟨i, rfl⟩ := hv
    rcases eq_or_ne i 0 with rfl | hi
    · have h0 : (0 : Fin (n + 1)) ∈ T.cluster c := by
        rw [heq]
        exact zero_mem_cluster_iff.2 rfl
      exact h.ne (zero_mem_cluster_iff.1 h0).symm
    · exact h.ne (T.eq_leaf_of_anc hi h').symm
  · obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := T.exists_two_children hv
    obtain ⟨d, hdc, hd, hd'⟩ : ∃ d, d ≠ c ∧ T.graph.Adj v d ∧ T.Anc v d := by
      rcases eq_or_ne a c with rfl | hne
      exacts [⟨b, hab.symm, hb, hb'⟩, ⟨a, hne, ha, ha'⟩]
    obtain ⟨i, hi⟩ := T.cluster_nonempty d
    have hic : i ∈ T.cluster c := heq ▸ cluster_mono hd' hi
    rcases IsAncestor.total T.isTree (mem_cluster.1 hi) (mem_cluster.1 hic) with h1 | h1
    · exact (IsAncestor.eq_or_eq_of_adj T.isTree h h' hd' h1).elim (fun h => hd.ne h.symm) hdc
    · exact (IsAncestor.eq_or_eq_of_adj T.isTree hd hd' h' h1).elim (fun h1 => h.ne h1.symm)
        hdc.symm

/-- **The ancestors in terms of the clusters.** -/
theorem cluster_subset_cluster_iff {v x : T.V} : T.cluster x ⊆ T.cluster v ↔ T.Anc v x := by
  refine ⟨fun h => ?_, cluster_mono⟩
  obtain ⟨i, hi⟩ := T.cluster_nonempty x
  rcases IsAncestor.total T.isTree (mem_cluster.1 (h hi)) (mem_cluster.1 hi) with h1 | h1
  · exact h1
  · rcases eq_or_ne x v with rfl | hne
    · exact .refl _
    · obtain ⟨c, h2, h3, h4⟩ := IsAncestor.exists_child T.isTree h1 hne
      exact ((cluster_ssubset_of_adj h2 h3).not_subset (h.trans (cluster_mono h4))).elim

variable (T) in
/-- **A vertex is determined by its cluster.** -/
theorem cluster_injective : Function.Injective T.cluster := fun _ _ h =>
  IsAncestor.antisymm T.isTree.connected (cluster_subset_cluster_iff.1 h.ge)
    (cluster_subset_cluster_iff.1 h.le)

/-- **Two clusters are nested or disjoint.** -/
theorem cluster_nestedOrDisjoint (v x : T.V) : T.cluster v ⊆ T.cluster x ∨
    T.cluster x ⊆ T.cluster v ∨ Disjoint (T.cluster v) (T.cluster x) := by
  by_cases h : Disjoint (T.cluster v) (T.cluster x)
  · exact Or.inr (Or.inr h)
  · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 h
    rcases IsAncestor.total T.isTree (mem_cluster.1 hi) (mem_cluster.1 hi') with h1 | h1
    exacts [Or.inr (Or.inl (cluster_mono h1)), Or.inl (cluster_mono h1)]

/-- **Adjacency in terms of the clusters**: two vertices are adjacent if and only if their clusters
are different and nested, and no other cluster lies between them. -/
theorem adj_iff_cluster {v x : T.V} : T.graph.Adj v x ↔ T.cluster v ≠ T.cluster x ∧
    ((T.cluster x ⊆ T.cluster v ∧ ∀ C ∈ range T.cluster, C ⊆ T.cluster v → T.cluster x ⊆ C →
        C = T.cluster v ∨ C = T.cluster x) ∨
      (T.cluster v ⊆ T.cluster x ∧ ∀ C ∈ range T.cluster, C ⊆ T.cluster x → T.cluster v ⊆ C →
        C = T.cluster v ∨ C = T.cluster x)) := by
  simp only [forall_mem_range, cluster_subset_cluster_iff, T.cluster_injective.eq_iff,
    T.cluster_injective.ne_iff]
  exact IsAncestor.adj_iff T.isTree

/-- Isomorphic `n`-trees have the same clusters. -/
theorem cluster_eq_of_iso {T' : LabeledTree n} (e : T.graph ≃g T'.graph)
    (he : ∀ i, e (T.leaf i) = T'.leaf i) (v : T.V) : T'.cluster (e v) = T.cluster v := by
  ext i
  rw [mem_cluster, mem_cluster, ← he i]
  have h0 : T'.root = e T.root := (he 0).symm
  rw [Anc, h0]
  exact IsAncestor.map_iff e

/-- **Two `n`-trees are isomorphic if and only if they have the same clusters** (P. Buneman). -/
theorem isIsomorphic_iff {T T' : LabeledTree n} :
    IsIsomorphic T T' ↔ range T.cluster = range T'.cluster := by
  constructor
  · rintro ⟨e, he⟩
    rw [← e.surjective.range_comp T'.cluster]
    exact congrArg range (funext fun v => (cluster_eq_of_iso e he v).symm)
  · intro h
    let e : T.V ≃ T'.V := (Equiv.ofInjective _ T.cluster_injective).trans
      ((Equiv.subtypeEquivRight (Set.ext_iff.1 h)).trans
        (Equiv.ofInjective _ T'.cluster_injective).symm)
    have hec : ∀ v, T'.cluster (e v) = T.cluster v := fun v =>
      congrArg Subtype.val ((Equiv.ofInjective _ T'.cluster_injective).apply_symm_apply _)
    refine ⟨⟨e, fun {v x} => ?_⟩, fun i => T'.cluster_injective ((hec _).trans ?_)⟩
    · rw [adj_iff_cluster, adj_iff_cluster, hec, hec, h]
    · rcases eq_or_ne i 0 with rfl | hi
      · exact cluster_root.trans cluster_root.symm
      · rw [cluster_leaf hi, cluster_leaf hi]

end LabeledTree

end TopComb
