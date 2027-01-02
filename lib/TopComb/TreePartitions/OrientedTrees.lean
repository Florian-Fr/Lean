module

public import TopComb.TreePartitions.RainbowOrder
public import TopComb.TreePartitions.TreeOrder

/-!
# Inward partitions and balanced splittings of oriented trees

Let `T` be a finite tree with `L + 1 ≥ 2` vertices.

* `exists_common_weights_orientation`: for orientations `ω 1, …, ω L` of `T` there are nonnegative
  weights on the edges with sum `1` and different vertices `β 1, …, β L` such that `β c` minimizes
  the total weight of the edges that `ω c` directs away from it (`reversalCost`).
* `exists_inward_partition`: for orientations `ω 1, …, ω L` of `T` there are a partition of the
  vertices into at least two connected sets and a distribution of the indices `0, 1, …, L` to these
  sets such that every set `Z` receives `|Z|` indices and is inward for `ω c` for each index
  `c ≠ 0` that it receives.
* `exists_balanced_splitting`: for real functions `μ 1, …, μ L` on the vertices with sum zero there
  are such a partition and distribution with `∑ x ∈ Z, μ c x ≥ 0` for each index `c ≠ 0` that `Z`
  receives.

## References

* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Theorems 1.4 and 4.2, Corollary 3.1.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*}

/-- **An orientation of a graph**: every edge is directed from its tail to its head. -/
structure Orientation (G : SimpleGraph V) where
  /-- There is an edge directed from `u` to `v`. -/
  dir : V → V → Prop
  /-- Directed edges are edges. -/
  adj_of_dir : ∀ u v, dir u v → G.Adj u v
  /-- Every edge has a direction. -/
  dir_or_dir : ∀ u v, G.Adj u v → dir u v ∨ dir v u
  /-- No edge has both directions. -/
  not_dir_of_dir : ∀ u v, dir u v → ¬ dir v u

/-- A set of vertices is **inward** for an orientation if all edges between the set and its
complement are directed towards the set. -/
def Orientation.IsInward {G : SimpleGraph V} (ω : Orientation G) (Z : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∉ Z → v ∈ Z → ω.dir u v

variable [Fintype V] {T : SimpleGraph V}

/-- **The reversal cost**: the total weight of the edges that are directed away from `y`, that is,
whose tail is on the side of `y` after the edge is deleted. -/
def reversalCost (T : SimpleGraph V) (w : Sym2 V → ℝ) (ω : Orientation T) (y : V) : ℝ :=
  ∑ f ∈ T.edgeFinset,
    if ∃ u v, ω.dir u v ∧ s(u, v) = f ∧ (T.deleteEdges {f}).Reachable u y then w f else 0

/-! ### Edges and parents -/

section Parents

variable (hT : T.IsTree) (r : V)

/-- The parent of a vertex other than the root. The parent of the root is the root. -/
def parent (x : V) : V :=
  letI := treeOrder hT r
  if h : x ≠ r then (exists_parent_treeOrder hT r h).choose else r

omit [Fintype V] in
theorem parent_spec {x : V} (hx : x ≠ r) : letI := treeOrder hT r
    T.Adj x (parent hT r x) ∧ x < parent hT r x ∧ ∀ u, x < u → parent hT r x ≤ u := by
  rw [parent, dite_eq_left hx]
  exact (exists_parent_treeOrder hT r hx).choose_spec

omit [Fintype V] in
theorem eq_parent {x y : V} : letI := treeOrder hT r
    T.Adj x y → x < y → y = parent hT r x := by
  let _ := treeOrder hT r
  intro h hlt
  have hx : x ≠ r := fun h' => (h' ▸ hlt).not_ge (le_root_treeOrder hT r y)
  obtain ⟨h1, h2, h3⟩ := parent_spec hT r hx
  exact (le_of_adj_of_lt hT r h hlt h2).antisymm (h3 y hlt)

/-- The edges of a rooted tree correspond to the vertices other than the root. -/
theorem sum_edgeFinset (g : Sym2 V → ℝ) :
    ∑ f ∈ T.edgeFinset, g f = ∑ x ∈ univ.erase r, g s(x, parent hT r x) := by
  let _ := treeOrder hT r
  symm
  refine sum_bij (fun x _ => s(x, parent hT r x)) (fun x hx => ?_) (fun x hx y hy h => ?_)
    (fun f hf => ?_) fun _ _ => rfl
  · rw [mem_edgeFinset, mem_edgeSet]
    exact (parent_spec hT r (ne_of_mem_erase hx)).1
  · rcases Sym2.eq_iff.1 h with h | ⟨h1, h2⟩
    · exact h.1
    · exact absurd ((h2 ▸ (parent_spec hT r (ne_of_mem_erase hx)).2.1).trans
        (h1 ▸ (parent_spec hT r (ne_of_mem_erase hy)).2.1)) (lt_irrefl _)
  · induction f using Sym2.ind with
    | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at hf
    have key : ∀ {u v}, T.Adj u v → u < v → ∃ x, ∃ _ : x ∈ univ.erase r,
        s(x, parent hT r x) = s(u, v) := fun {u v} h hlt =>
      ⟨u, mem_erase.2 ⟨fun h' => (h' ▸ hlt).not_ge (le_root_treeOrder hT r v), mem_univ u⟩, by
        rw [← eq_parent hT r h hlt]⟩
    rcases lt_or_lt_of_adj hT r hf with h | h
    · exact key hf h
    · rw [Sym2.eq_swap]
      exact key hf.symm h

omit [Fintype V] in
/-- **The two sides of an edge.** After the edge from `x` to its parent is deleted, the vertices
below `x` are connected to `x`, and the other vertices are connected to the parent. -/
theorem reachable_deleteEdges {x z : V} (hx : x ≠ r) : letI := treeOrder hT r
    ((T.deleteEdges {s(x, parent hT r x)}).Reachable x z ↔ z ≤ x) ∧
      ((T.deleteEdges {s(x, parent hT r x)}).Reachable (parent hT r x) z ↔ ¬ z ≤ x) := by
  let _ := treeOrder hT r
  obtain ⟨hadj, hlt, hmin⟩ := parent_spec hT r hx
  set T' := T.deleteEdges {s(x, parent hT r x)}
  -- the sides are preserved
  have hside : ∀ {a b}, T'.Reachable a b → (a ≤ x ↔ b ≤ x) := fun {a b} h => by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rw [ih]
      obtain ⟨h1, h2⟩ := (deleteEdges_adj ..).1 hbc
      have key : ∀ {b c}, T.Adj b c → s(b, c) ≠ s(x, parent hT r x) → b < c → (b ≤ x ↔ c ≤ x) :=
        fun {b c} h1 h2 h => by
          refine ⟨fun hb => ?_, h.le.trans⟩
          rcases hb.eq_or_lt with hb | hb
          · subst hb
            exact absurd (by rw [eq_parent hT r h1 h]) h2
          · exact le_of_adj_of_lt hT r h1 h hb
      rcases lt_or_lt_of_adj hT r h1 with h | h
      · exact key h1 h2 h
      · exact (key h1.symm (by rwa [Sym2.eq_swap]) h).symm
  -- every vertex is connected to `x` or to the root
  have hreach : ∀ z, (z ≤ x → T'.Reachable z x) ∧ (¬ z ≤ x → T'.Reachable z r) := by
    intro z
    refine IsAncestor.induction (r := r) hT (P := fun z => (z ≤ x → T'.Reachable z x) ∧
      (¬ z ≤ x → T'.Reachable z r)) ⟨fun h => ?_, fun _ => .rfl⟩ (fun z y hyz h hn ih => ?_) z
    · exact absurd (h.antisymm (le_root_treeOrder hT r x)) hx.symm
    · by_cases hzx : z = x
      · subst hzx
        exact ⟨fun _ => .rfl, fun h' => absurd le_rfl h'⟩
      have hzy : z < y := lt_of_le_of_ne ((h y).2 (.inr (.refl y))) hyz.ne'
      have hadj' : T'.Adj z y := (deleteEdges_adj ..).2 ⟨hyz.symm, fun h' => by
        rcases Sym2.eq_iff.1 h' with h' | ⟨h1, h2⟩
        · exact hzx h'.1
        · exact lt_irrefl _ ((h1 ▸ h2 ▸ hzy).trans hlt)⟩
      have := hside hadj'.reachable
      exact ⟨fun h' => hadj'.reachable.trans (ih.1 (this.1 h')),
        fun h' => hadj'.reachable.trans (ih.2 fun h'' => h' (this.2 h''))⟩
  have hp : ¬ parent hT r x ≤ x := hlt.not_ge
  exact ⟨⟨fun h => (hside h).1 le_rfl, fun h => ((hreach z).1 h).symm⟩,
    ⟨fun h h' => hp ((hside h).2 h'), fun h => ((hreach _).2 hp).trans ((hreach z).2 h).symm⟩⟩

end Parents

/-! ### Common weights -/

/-- **Common weights for orientations of a tree.** -/
theorem exists_common_weights_orientation (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    (hcard : Fintype.card V = L + 1) (ω : Fin L → Orientation T) :
    ∃ w : Sym2 V → ℝ, (∀ f, 0 ≤ w f) ∧ ∑ f ∈ T.edgeFinset, w f = 1 ∧
      ∃ β : Fin L → V, Function.Injective β ∧
        ∀ c z, reversalCost T w (ω c) (β c) ≤ reversalCost T w (ω c) z := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  obtain ⟨w, hw, hwr, hsum, β, hβ, hmin⟩ := (isTreeOrder_treeOrder hT r).exists_common_weights
    (le_root_treeOrder hT r) hL hcard fun c x => (ω c).dir x (parent hT r x)
  let w' : Sym2 V → ℝ := fun f => ∑ x ∈ univ.erase r, if s(x, parent hT r x) = f then w x else 0
  have hw' : ∀ x ≠ r, w' s(x, parent hT r x) = w x := fun x hx => by
    refine (sum_eq_single_of_mem x (mem_erase.2 ⟨hx, mem_univ x⟩)
      fun y hy hyx => ?_).trans (by simp)
    refine ite_eq_right fun h => hyx ?_
    rcases Sym2.eq_iff.1 h with h | ⟨h1, h2⟩
    · exact h.1
    · exact absurd ((h2 ▸ (parent_spec hT r (ne_of_mem_erase hy)).2.1).trans
        (h1 ▸ (parent_spec hT r hx).2.1)) (lt_irrefl _)
  have hcost : ∀ c z, reversalCost T w' (ω c) z =
      awayCost w (fun x => (ω c).dir x (parent hT r x)) z := fun c z => by
    rw [reversalCost, sum_edgeFinset hT r, awayCost, ← add_sum_erase _ _ (mem_univ r)]
    simp only [hwr, ite_self, zero_add]
    refine sum_congr rfl fun x hx => ?_
    have hx := ne_of_mem_erase hx
    rw [hw' x hx]
    obtain ⟨h1, h2⟩ := reachable_deleteEdges hT r (z := z) hx
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    have hadj := (parent_spec hT r hx).1
    constructor
    · rintro ⟨u, v, huv, hs, hreach⟩
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true huv (h1.1 hreach)
      · exact iff_of_false ((ω c).not_dir_of_dir _ _ huv) (h2.1 hreach)
    · intro h
      rcases (ω c).dir_or_dir _ _ hadj with h' | h'
      · exact ⟨_, _, h', rfl, h1.2 (h.1 h')⟩
      · exact ⟨_, _, h', Sym2.eq_swap, h2.2 fun hz => (ω c).not_dir_of_dir _ _ h' (h.2 hz)⟩
  refine ⟨w', fun f => sum_nonneg fun x _ => ?_, ?_, β, hβ, fun c z => ?_⟩
  · split_ifs
    exacts [hw x, le_rfl]
  · rw [sum_edgeFinset hT r, ← hsum, ← add_sum_erase _ _ (mem_univ r), hwr, zero_add]
    exact sum_congr rfl fun x hx => hw' x (ne_of_mem_erase hx)
  · rw [hcost, hcost]
    exact hmin c z

/-! ### Partitions -/

/-- **The partition of a rooted tree given by a set `F` of edges**, which are represented by their
lower ends. -/
def edgePartition (hT : T.IsTree) (r : V) (F : Finset V) : Finpartition (univ : Finset V) :=
  letI := treeOrder hT r
  Finpartition.ofExistsUnique ((insert r F).image fun s => univ.filter fun x => partTop F r x = s)
    (fun _ _ => subset_univ _)
    (fun x _ => ⟨univ.filter fun y => partTop F r y = partTop F r x,
      ⟨mem_image_of_mem _ (isTreeOrder_treeOrder hT r).partTop_mem_insert,
        mem_filter.2 ⟨mem_univ x, rfl⟩⟩, by
      rintro S ⟨hS, hxS⟩
      obtain ⟨s, -, rfl⟩ := mem_image.1 hS
      rw [(mem_filter.1 hxS).2]⟩)
    (by
      intro h
      obtain ⟨s, hs, h⟩ := mem_image.1 h
      refine notMem_empty s (h ▸ mem_filter.2 ⟨mem_univ s, ?_⟩)
      exact (isTreeOrder_treeOrder hT r).partTop_self (fun f _ => le_root_treeOrder hT r f) hs)

theorem mem_parts_edgePartition (hT : T.IsTree) (r : V) (F : Finset V) {S : Finset V} :
    letI := treeOrder hT r
    S ∈ (edgePartition hT r F).parts ↔
      ∃ s ∈ insert r F, (univ.filter fun x => partTop F r x = s) = S := mem_image

theorem card_parts_edgePartition (hT : T.IsTree) (r : V) (F : Finset V) (hr : r ∉ F) :
    #(edgePartition hT r F).parts = #F + 1 := by
  let _ := treeOrder hT r
  rw [← card_insert_of_notMem hr]
  refine card_image_of_injOn fun s hs s' hs' h => ?_
  have hself := (isTreeOrder_treeOrder hT r).partTop_self (fun f _ => le_root_treeOrder hT r f) hs
  have : s ∈ univ.filter fun x => partTop F r x = s' := h ▸ mem_filter.2 ⟨mem_univ s, hself⟩
  exact hself.symm.trans (mem_filter.1 this).2

theorem isSubtree_edgePart (hT : T.IsTree) (r : V) (F : Finset V) {s : V} (hs : s ∈ insert r F) :
    letI := treeOrder hT r; IsSubtree s (univ.filter fun x => partTop F r x = s) := by
  let _ := treeOrder hT r
  exact (isTreeOrder_treeOrder hT r).isSubtree_part
    ⟨mem_univ r, fun x _ => le_root_treeOrder hT r x, fun _ _ _ _ _ => mem_univ _⟩
    (subset_univ F) hs

/-- **Inward partitions in terms of the order.** Here `up c` is the set of the edges that are
directed towards the root, for the index `c`; the edges are represented by their lower ends. -/
theorem exists_inward_edgePartition (hT : T.IsTree) (r : V) {L : ℕ} (hL : 1 ≤ L)
    (hcard : Fintype.card V = L + 1) (up : Fin L → V → Prop) : letI := treeOrder hT r
    ∃ F : Finset V, 2 ≤ #(edgePartition hT r F).parts ∧ ∃ G : Fin (L + 1) → V,
      (∀ c, G c ∈ insert r F) ∧
      (∀ s ∈ insert r F, #{c | G c = s} = #(univ.filter fun x => partTop F r x = s)) ∧
      ∀ c, IsInwardPart (up c) F (G c.succ) := by
  let _ := treeOrder hT r
  obtain ⟨F, hF, hrF, γ, hγ⟩ := (isTreeOrder_treeOrder hT r).exists_inward_parts
    (le_root_treeOrder hT r) (κ := Fin (L + 1)) (by rw [Fintype.card_fin, hcard]) (by omega) 0
    (Fin.cons (fun _ => True) up)
  refine ⟨F, ?_, fun c => partTop F r (γ c),
    fun c => (isTreeOrder_treeOrder hT r).partTop_mem_insert,
    fun s _ => ?_, fun c => by simpa using hγ c.succ (Fin.succ_ne_zero c)⟩
  · rw [card_parts_edgePartition hT r F hrF]
    have := hF.card_pos
    omega
  · rw [← card_map γ.toEmbedding]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨c, hc, h⟩ => h ▸ hc, fun h => ⟨γ.symm x, by rwa [γ.apply_symm_apply],
      γ.apply_symm_apply x⟩⟩

/-- **Partitions of a tree into connected sets with distributed indices.** The indices `0, …, L`
are distributed by `G` to the sets of the partition `P` into at least two connected sets such that
every set `Z` receives `|Z|` indices. -/
structure IsSplitting (T : SimpleGraph V) {L : ℕ} (P : Finpartition (univ : Finset V))
    (G : Fin (L + 1) → Finset V) : Prop where
  /-- The sets of the partition are connected. -/
  connected : ∀ Z ∈ P.parts, (T.induce (Z : Set V)).Connected
  /-- There are at least two sets. -/
  two_le_card : 2 ≤ #P.parts
  /-- Every index is given to a set of the partition. -/
  mem_parts : ∀ c, G c ∈ P.parts
  /-- Every set receives as many indices as it has elements. -/
  card_eq : ∀ Z ∈ P.parts, #{c | G c = Z} = #Z

theorem isSplitting_edgePartition (hT : T.IsTree) (r : V) {L : ℕ} (F : Finset V)
    (h2 : 2 ≤ #(edgePartition hT r F).parts) (G : Fin (L + 1) → V) (hG : ∀ c, G c ∈ insert r F) :
    letI := treeOrder hT r
    (∀ s ∈ insert r F, #{c | G c = s} = #(univ.filter fun x => partTop F r x = s)) →
      IsSplitting T (edgePartition hT r F) fun c => univ.filter fun x => partTop F r x = G c := by
  let _ := treeOrder hT r
  intro hcard
  have hinj : ∀ s ∈ insert r F, ∀ s' ∈ insert r F, (univ.filter fun x => partTop F r x = s) =
      (univ.filter fun x => partTop F r x = s') → s = s' := fun s hs s' hs' h =>
    (isSubtree_edgePart hT r F hs).top_unique (h ▸ isSubtree_edgePart hT r F hs')
  refine ⟨fun Z hZ => ?_, h2, fun c => (mem_parts_edgePartition hT r F).2 ⟨_, hG c, rfl⟩,
    fun Z hZ => ?_⟩ <;> obtain ⟨s, hs, rfl⟩ := (mem_parts_edgePartition hT r F).1 hZ
  · exact (isSubtree_edgePart hT r F hs).connected_induce hT r
  · rw [← hcard s hs]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => hinj _ (hG c) _ hs h, fun h => by rw [h]⟩

/-- **Inward partitions of oriented trees.** -/
theorem exists_inward_partition (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    (hcard : Fintype.card V = L + 1) (ω : Fin L → Orientation T) :
    ∃ (P : Finpartition (univ : Finset V)) (G : Fin (L + 1) → Finset V), IsSplitting T P G ∧
      ∀ c, (ω c).IsInward (G c.succ) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  have hV := isTreeOrder_treeOrder hT r
  have hr := le_root_treeOrder hT r
  obtain ⟨F, h2, G, hG, hGcard, hin⟩ :=
    exists_inward_edgePartition hT r hL hcard fun c x => (ω c).dir x (parent hT r x)
  refine ⟨_, _, isSplitting_edgePartition hT r F h2 G hG hGcard, fun c u v huv hu hv => ?_⟩
  have hs := isSubtree_edgePart hT r F (hG c.succ)
  obtain ⟨htop, hbr⟩ := hin c
  generalize G c.succ = s at *
  have hvs : v ≤ s := hs.le_top v hv
  rcases lt_or_lt_of_adj hT r huv with h | h
  · -- `v` is the parent of `u`
    have hpv := eq_parent hT r huv h
    have huF : u ∈ F := by
      by_contra huF
      refine hu (mem_filter.2 ⟨mem_univ u, ?_⟩)
      rw [← (mem_filter.1 hv).2]
      exact hV.partTop_congr fun f hf => ⟨fun hf' => le_of_adj_of_lt hT r huv h
        (lt_of_le_of_ne hf' fun h' => huF (h' ▸ hf)), h.le.trans⟩
    have : (ω c).dir u (parent hT r u) := hbr u (mem_branches.2 ⟨huF, h.trans_le hvs,
      fun g hg hug => by
      rw [← (mem_filter.1 hv).2, hV.partTop_le_iff (hr v) hg]
      exact le_of_adj_of_lt hT r huv h hug⟩)
    rwa [← hpv] at this
  · -- `u` is the parent of `v`
    have hpu := eq_parent hT r huv.symm h
    have hv_eq : v = s := by
      by_contra hne
      have hus := le_of_adj_of_lt hT r huv.symm h (lt_of_le_of_ne hvs hne)
      exact hu (hs.mem_of_le v hv u h.le hus)
    subst hv_eq
    have hvF : v ∈ F := (mem_insert.1 (by
      have := hV.partTop_mem_insert (F := F) (t := r) (x := v)
      rwa [(mem_filter.1 hv).2] at this)).resolve_left fun h' => (h' ▸ h).not_ge (hr u)
    have : ¬ (ω c).dir v (parent hT r v) := htop hvF
    rw [← hpu] at this
    exact ((ω c).dir_or_dir u v huv).resolve_right this

/-- **Balanced splittings of trees.** -/
theorem exists_balanced_splitting (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    (hcard : Fintype.card V = L + 1) (μ : Fin L → V → ℝ) (hμ : ∀ c, ∑ x, μ c x = 0) :
    ∃ (P : Finpartition (univ : Finset V)) (G : Fin (L + 1) → Finset V), IsSplitting T P G ∧
      ∀ c, 0 ≤ ∑ x ∈ G c.succ, μ c x := by
  obtain ⟨r⟩ := hT.connected.nonempty
  let _ := treeOrder hT r
  have hr := le_root_treeOrder hT r
  obtain ⟨F, h2, G, hG, hGcard, hin⟩ :=
    exists_inward_edgePartition hT r hL hcard fun c f => ∑ x with x ≤ f, μ c x ≤ 0
  refine ⟨_, _, isSplitting_edgePartition hT r F h2 G hG hGcard, fun c => ?_⟩
  obtain ⟨htop, hbr⟩ := hin c
  refine le_trans ?_ ((isTreeOrder_treeOrder hT r).sum_le_sum_part
    (U := (univ : Finset V)) ⟨mem_univ r, fun x _ => hr x, fun _ _ _ _ _ => mem_univ _⟩
    (subset_univ F) (hG c.succ) (μ c) hbr)
  rcases mem_insert.1 (hG c.succ) with h | h
  · rw [h, filter_true_of_mem fun x _ => hr x, hμ]
  · exact (not_le.1 (htop h)).le

end TopComb.TreePartitions
