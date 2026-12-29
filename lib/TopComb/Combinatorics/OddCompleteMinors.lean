module

public import TopComb.Planar.Minors
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Colourings of graphs without an odd complete minor

A graph `G` has `K_t` as a minor if there are `t` pairwise disjoint trees in `G` such that any two
of them are joined by an edge. The minor is odd if there is a colouring of the vertices with two
colours such that all edges of the trees are bichromatic, while the edges between the trees are
monochromatic (`HasOddCompleteMinor`). The conjecture of Gerards and Seymour says that a graph
without an odd `K_t` minor is `(t - 1)`-colourable; it contains Hadwiger's conjecture.

R. Steiner proved that a bound for the chromatic number of the graphs without a `K_t` minor gives
the same bound, up to a factor of `2`, for the graphs without an odd `K_t` minor
(`colorable_two_mul_of_not_hasOddCompleteMinor`).

The vertices of `G` are divided into sets `X_1, …, X_n` that induce connected bipartite graphs,
where `X_i` is maximal in the complement of `X_1 ∪ … ∪ X_{i - 1}` (`exists_bipartite_partition`). By
maximality, if there is an edge between `X_i` and `X_j`, `i < j`, then some vertex of `X_j` has
neighbours in both colour classes of `X_i`. Hence there are both a bichromatic and a monochromatic
edge between `X_i` and `X_j`. Let `H` be the graph with a vertex for each `X_i`, in which `i` and
`j` are adjacent if there is an edge between `X_i` and `X_j`. A `K_t` minor of `H` gives an odd
`K_t` minor of `G`: the bichromatic edges connect the parts of a branch set, and the monochromatic
edges join different branch sets. A colouring of `H` with `f` colours, together with the colouring
of the sets `X_i` with two colours, is a colouring of `G` with `2 f` colours.

The definition of a minor with connected branch sets, `IsMinorOf`, is equivalent to the definition
with trees (`isMinorOf_top_iff_exists_trees`).

## References

* R. Steiner, *Asymptotic Equivalence of Hadwiger's Conjecture and its Odd Minor-Variant*,
  arXiv:2109.02302.
-/

@[expose] public section

namespace TopComb.OddMinors

open Set

variable {V : Type*} {G F : SimpleGraph V} {t : ℕ}

/-- **An odd `K_t` minor**: pairwise disjoint trees `T s`, `s < t`, in `G` and a colouring `c` of
the vertices with two colours such that every edge of a tree is bichromatic and any two of the trees
are joined by a monochromatic edge. The trees together with one such edge for each pair form an odd
`K_t`-expansion. -/
def HasOddCompleteMinor (t : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (T : Fin t → G.Subgraph) (c : V → Bool), (∀ s, (T s).coe.IsTree) ∧
    Pairwise (Function.onFun Disjoint fun s ↦ (T s).verts) ∧
    (∀ s u v, (T s).Adj u v → c u ≠ c v) ∧
    ∀ s s', s ≠ s' → ∃ u ∈ (T s).verts, ∃ v ∈ (T s').verts, G.Adj u v ∧ c u = c v

/-! ### Trees and connected sets -/

/-- The subgraph of `G` with vertex set `B` whose edges are the edges of a graph `T` on `B`. -/
def subgraphOfGraphOn {B : Set V} (T : SimpleGraph B) (hT : ∀ u v : B, T.Adj u v → G.Adj u v) :
    G.Subgraph where
  verts := B
  Adj u v := ∃ (hu : u ∈ B) (hv : v ∈ B), T.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by
    rintro u v ⟨hu, hv, h⟩
    exact hT _ _ h
  edge_vert := by
    rintro u v ⟨hu, -⟩
    exact hu
  symm := ⟨by
    rintro u v ⟨hu, hv, h⟩
    exact ⟨hv, hu, h.symm⟩⟩

theorem coe_subgraphOfGraphOn {B : Set V} (T : SimpleGraph B)
    (hT : ∀ u v : B, T.Adj u v → G.Adj u v) : (subgraphOfGraphOn T hT).coe = T := by
  ext u v
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.2, v.2, h⟩⟩

/-- A set that induces a connected subgraph of `F ≤ G` is the set of vertices of a tree in `G` with
edges in `F`. -/
theorem exists_tree_of_connected (hFG : F ≤ G) {B : Set V} (hB : (F.induce B).Connected) :
    ∃ T : G.Subgraph, T.verts = B ∧ T.coe.IsTree ∧ ∀ u v, T.Adj u v → F.Adj u v := by
  obtain ⟨T, hT, htree⟩ := hB.exists_isTree_le
  refine ⟨subgraphOfGraphOn T fun u v h ↦ hFG (hT h), rfl, ?_, ?_⟩
  · rw [coe_subgraphOfGraphOn]
    exact htree
  · rintro u v ⟨hu, hv, h⟩
    exact hT h

/-- The vertices of a tree in `G` induce a connected subgraph. -/
theorem connected_induce_verts {T : G.Subgraph} (hT : T.coe.IsTree) :
    (G.induce T.verts).Connected :=
  hT.connected.mono fun _ _ h ↦ T.adj_sub h

/-- **The definition of a `K_t` minor with trees**: `K_t` is a minor of `G` if and only if there are
`t` pairwise disjoint trees in `G` such that any two of them are joined by an edge. -/
theorem isMinorOf_top_iff_exists_trees : IsMinorOf (⊤ : SimpleGraph (Fin t)) G ↔
    ∃ T : Fin t → G.Subgraph, (∀ s, (T s).coe.IsTree) ∧
      Pairwise (Function.onFun Disjoint fun s ↦ (T s).verts) ∧
      ∀ s s', s ≠ s' → ∃ u ∈ (T s).verts, ∃ v ∈ (T s').verts, G.Adj u v := by
  constructor
  · rintro ⟨B, hB, hd, he⟩
    choose T hT htree hTG using fun s ↦ exists_tree_of_connected le_rfl (hB s)
    refine ⟨T, htree, fun s s' h ↦ ?_, fun s s' h ↦ ?_⟩
    · simpa only [Function.onFun, hT] using hd h
    · simpa only [hT] using he s s' h
  · rintro ⟨T, htree, hd, he⟩
    exact ⟨fun s ↦ (T s).verts, fun s ↦ connected_induce_verts (htree s), hd,
      fun s s' h ↦ he s s' h⟩

/-- An odd `K_t` minor is a `K_t` minor. -/
theorem HasOddCompleteMinor.isMinorOf (h : HasOddCompleteMinor t G) :
    IsMinorOf (⊤ : SimpleGraph (Fin t)) G := by
  obtain ⟨T, c, htree, hd, -, he⟩ := h
  refine isMinorOf_top_iff_exists_trees.2 ⟨T, htree, hd, fun s s' h ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv, -⟩ := he s s' h
  exact ⟨u, hu, v, hv, huv⟩

/-- **A criterion for odd minors** with connected sets: the branch sets are connected by bichromatic
edges and joined by monochromatic edges. -/
theorem hasOddCompleteMinor_of_connected (c : V → Bool) {B : Fin t → Set V} (hFG : F ≤ G)
    (hF : ∀ u v, F.Adj u v → c u ≠ c v) (hB : ∀ s, (F.induce (B s)).Connected)
    (hd : Pairwise (Function.onFun Disjoint B))
    (he : ∀ s s', s ≠ s' → ∃ u ∈ B s, ∃ v ∈ B s', G.Adj u v ∧ c u = c v) :
    HasOddCompleteMinor t G := by
  choose T hT htree hTF using fun s ↦ exists_tree_of_connected hFG (hB s)
  refine ⟨T, c, htree, fun s s' h ↦ ?_, fun s u v h ↦ hF u v (hTF s u v h), fun s s' h ↦ ?_⟩
  · simpa only [Function.onFun, hT] using hd h
  · simpa only [hT] using he s s' h

/-- The complete graph `K_t` has an odd `K_t` minor. -/
theorem hasOddCompleteMinor_top (t : ℕ) : HasOddCompleteMinor t (⊤ : SimpleGraph (Fin t)) :=
  hasOddCompleteMinor_of_connected (F := ⊥) (fun _ ↦ false) (B := fun s ↦ {s}) bot_le
    (fun _ _ h ↦ h.elim) (fun s ↦ connected_induce_singleton s)
    (fun s s' h ↦ by simpa [Function.onFun] using h) fun s s' h ↦ ⟨s, rfl, s', rfl, h, rfl⟩

/-- A bipartite graph has no odd `K_3` minor. -/
theorem not_hasOddCompleteMinor_three_of_colorable_two (hG : G.Colorable 2) :
    ¬HasOddCompleteMinor 3 G := by
  obtain ⟨d⟩ := hG
  rintro ⟨T, c, htree, -, hc, he⟩
  let b : V → Bool := fun v ↦ xor (c v) (decide (d v = 0))
  -- the two colourings of a tree agree, or they differ everywhere
  have hconst : ∀ s, ∀ u ∈ (T s).verts, ∀ v ∈ (T s).verts, b u = b v := by
    intro s u hu v hv
    obtain ⟨p⟩ := (htree s).connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    suffices ∀ x y : (T s).verts, (T s).coe.Walk x y → b x = b y from this _ _ p
    intro x y p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      refine Eq.trans ?_ ih
      have h₁ := hc s x y hxy
      have h₂ := d.valid ((T s).adj_sub hxy)
      simp only [b]
      generalize d x = i at h₂ ⊢
      generalize d y = j at h₂ ⊢
      revert h₁ h₂
      cases c x <;> cases c y <;> fin_cases i <;> fin_cases j <;> simp
  have hne : ∀ s s', s ≠ s' → ∀ u ∈ (T s).verts, ∀ v ∈ (T s').verts, b u ≠ b v := by
    intro s s' h u hu v hv
    obtain ⟨x, hx, y, hy, hxy, hcxy⟩ := he s s' h
    rw [hconst s u hu x hx, hconst s' v hv y hy]
    have h₂ := d.valid hxy
    simp only [b, hcxy]
    generalize d x = i at h₂ ⊢
    generalize d y = j at h₂ ⊢
    revert h₂
    cases c y <;> fin_cases i <;> fin_cases j <;> simp
  obtain ⟨⟨u, hu⟩⟩ := (htree 0).connected.nonempty
  obtain ⟨⟨v, hv⟩⟩ := (htree 1).connected.nonempty
  obtain ⟨⟨w, hw⟩⟩ := (htree 2).connected.nonempty
  have h₁ := hne 0 1 (by decide) u hu v hv
  have h₂ := hne 0 2 (by decide) u hu w hw
  have h₃ := hne 1 2 (by decide) v hv w hw
  revert h₁ h₂ h₃
  cases b u <;> cases b v <;> cases b w <;> simp

/-! ### The partition into connected bipartite pieces -/

/-- Adding a neighbour to a set that induces a connected subgraph. -/
theorem connected_induce_insert {B : Set V} (hB : (G.induce B).Connected) {u v : V} (hu : u ∈ B)
    (huv : G.Adj u v) : (G.induce (insert v B)).Connected := by
  rw [connected_induce_iff] at hB ⊢
  refine ⟨⟨v, mem_insert v B⟩, ?_⟩
  have key : ∀ S : Set V, u ∈ S →
      (∀ a ∈ insert v B, a ∈ S → ∀ b ∈ insert v B, G.Adj a b → b ∈ S) → insert v B ⊆ S := by
    intro S huS hS
    exact insert_subset (hS u (mem_insert_of_mem v hu) huS v (mem_insert v B) huv)
      (hB.2 u hu S huS fun a ha haS b hb hab ↦
        hS a (mem_insert_of_mem v ha) haS b (mem_insert_of_mem v hb) hab)
  rintro x (rfl | hx) S hxS hS
  · exact key S (hS x (mem_insert x B) hxS u (mem_insert_of_mem x hu) huv.symm) hS
  · refine key S (hB.2 x hx S hxS (fun a ha haS b hb hab ↦
      hS a (mem_insert_of_mem v ha) haS b (mem_insert_of_mem v hb) hab) hu) hS

/-- The partition of `exists_bipartite_partition` for an arbitrary set `S` of vertices. -/
theorem exists_bipartite_partition_of_set [Finite V] (G : SimpleGraph V) (S : Set V) :
    ∃ (n : ℕ) (X : Fin n → Set V) (c : V → Bool), (∀ i, (G.induce (X i)).Connected) ∧
      Pairwise (Function.onFun Disjoint X) ∧ ⋃ i, X i = S ∧
      (∀ i, ∀ u ∈ X i, ∀ v ∈ X i, G.Adj u v → c u ≠ c v) ∧
      ∀ i j, i < j → (∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v) →
        ∃ u₁ ∈ X i, ∃ u₂ ∈ X i, ∃ v ∈ X j, G.Adj u₁ v ∧ G.Adj u₂ v ∧ c u₁ ≠ c u₂ := by
  classical
  induction h : S.ncard using Nat.strong_induction_on generalizing S with
  | _ m ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, Fin.elim0, fun _ ↦ false, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  -- a maximal connected bipartite piece
  let P : Set (Set V) := {X | X ⊆ S ∧ (G.induce X).Connected ∧
    ∃ c : V → Bool, ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → c u ≠ c v}
  obtain ⟨X₀, ⟨hX₀S, hX₀c, c₀, hc₀⟩, hmax⟩ := (Set.toFinite P).exists_maximal
    ⟨{x}, by simpa using hx, connected_induce_singleton x, fun _ ↦ false, by
      rintro _ rfl _ rfl h
      exact absurd rfl h.ne⟩
  obtain ⟨x₀, hx₀⟩ := (connected_induce_iff.1 hX₀c).1
  obtain ⟨n, X, c, hc, hd, hU, hprop, hcross⟩ := ih (S \ X₀).ncard
    (h ▸ ncard_lt_ncard ⟨sdiff_subset, fun h' ↦ (h' (hX₀S hx₀)).2 hx₀⟩) (S \ X₀) rfl
  have hX : ∀ i, ∀ u ∈ X i, u ∈ S ∧ u ∉ X₀ := fun i u hu ↦ by
    have : u ∈ S \ X₀ := hU ▸ mem_iUnion_of_mem i hu
    exact this
  let c' : V → Bool := fun v ↦ if v ∈ X₀ then c₀ v else c v
  have hc'₀ : ∀ v ∈ X₀, c' v = c₀ v := fun v hv ↦ by simp [c', hv]
  have hc' : ∀ i, ∀ v ∈ X i, c' v = c v := fun i v hv ↦ by simp [c', (hX i v hv).2]
  refine ⟨n + 1, Fin.cons X₀ X, c', ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases hX₀c hc
  · have h₀ : ∀ i, Disjoint X₀ (X i) := fun i ↦
      disjoint_right.2 fun u hu ↦ (hX i u hu).2
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact h₀ j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (h₀ i).symm
      | succ j => exact hd fun h ↦ hij (congrArg Fin.succ h)
  · ext v
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    have : (∃ i, v ∈ X i) ↔ v ∈ S \ X₀ := by rw [← hU, mem_iUnion]
    rw [this]
    by_cases hv : v ∈ X₀
    · simp [hv, hX₀S hv]
    · simp [hv]
  · refine Fin.cases ?_ fun i ↦ ?_
    · intro u hu v hv huv
      rw [Fin.cons_zero] at hu hv
      rw [hc'₀ u hu, hc'₀ v hv]
      exact hc₀ u hu v hv huv
    · intro u hu v hv huv
      rw [Fin.cons_succ] at hu hv
      rw [hc' i u hu, hc' i v hv]
      exact hprop i u hu v hv huv
  · intro i j hij he
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
    induction i using Fin.cases with
    | succ i =>
      simp only [Fin.cons_succ] at he ⊢
      obtain ⟨u₁, h₁, u₂, h₂, v, hv, h₁v, h₂v, h₁₂⟩ := hcross i j (Fin.succ_lt_succ_iff.1 hij) he
      exact ⟨u₁, h₁, u₂, h₂, v, hv, h₁v, h₂v, by rwa [hc' i u₁ h₁, hc' i u₂ h₂]⟩
    | zero =>
      simp only [Fin.cons_succ, Fin.cons_zero] at he ⊢
      obtain ⟨u, hu, v, hv, huv⟩ := he
      by_contra! hcon
      -- the neighbours of `v` in `X₀` have the same colour, so that `X₀` is not maximal
      have hvX₀ := (hX j v hv).2
      have hcol : ∀ w ∈ X₀, G.Adj w v → c₀ w = c₀ u := fun w hw hwv ↦ by
        rw [← hc'₀ w hw, ← hc'₀ u hu]
        exact hcon w hw u hu v hv hwv huv
      have hmem : insert v X₀ ∈ P := by
        refine ⟨insert_subset (hX j v hv).1 hX₀S, connected_induce_insert hX₀c hu huv,
          Function.update c₀ v (!c₀ u), ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab.ne
        · have hba : b ≠ a := fun h ↦ hvX₀ (h ▸ hb)
          rw [Function.update_self, Function.update_of_ne hba, hcol b hb hab.symm]
          simp
        · have hab' : a ≠ b := fun h ↦ hvX₀ (h ▸ ha)
          rw [Function.update_self, Function.update_of_ne hab', hcol a ha hab]
          simp
        · have ha' : a ≠ v := fun h ↦ hvX₀ (h ▸ ha)
          have hb' : b ≠ v := fun h ↦ hvX₀ (h ▸ hb)
          rw [Function.update_of_ne ha', Function.update_of_ne hb']
          exact hc₀ a ha b hb hab
      exact hvX₀ (hmax hmem (subset_insert v X₀) (mem_insert v X₀))

/-- **The partition into connected bipartite pieces**, Lemma 4 of R. Steiner, *Asymptotic
Equivalence of Hadwiger's Conjecture and its Odd Minor-Variant*, arXiv:2109.02302. The vertices of a
finite graph are divided into sets `X i` that induce connected subgraphs, and there is a colouring
`c` with two colours that is proper on each of them. If there is an edge between `X i` and `X j`, `i
< j`, then some vertex of `X j` is adjacent to vertices of `X i` of both colours. -/
theorem exists_bipartite_partition [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (X : Fin n → Set V) (c : V → Bool), (∀ i, (G.induce (X i)).Connected) ∧
      Pairwise (Function.onFun Disjoint X) ∧ ⋃ i, X i = univ ∧
      (∀ i, ∀ u ∈ X i, ∀ v ∈ X i, G.Adj u v → c u ≠ c v) ∧
      ∀ i j, i < j → (∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v) →
        ∃ u₁ ∈ X i, ∃ u₂ ∈ X i, ∃ v ∈ X j, G.Adj u₁ v ∧ G.Adj u₂ v ∧ c u₁ ≠ c u₂ :=
  exists_bipartite_partition_of_set G univ

/-! ### The main theorem -/

/-- Every finite graph `G` has a graph `H` such that a `K_t` minor of `H` gives an odd `K_t` minor
of `G`, and such that the chromatic number of `G` is at most twice the chromatic number of `H`. -/
theorem exists_quotient_graph [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ t, IsMinorOf (⊤ : SimpleGraph (Fin t)) H → HasOddCompleteMinor t G) ∧
      ∀ f, H.Colorable f → G.Colorable (2 * f) := by
  classical
  obtain ⟨n, X, c, hc, hd, hU, hprop, hcross⟩ := exists_bipartite_partition G
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v
      symm := ⟨fun i j ⟨hij, u, hu, v, hv, huv⟩ ↦ ⟨hij.symm, v, hv, u, hu, huv.symm⟩⟩
      loopless := ⟨fun i h ↦ h.1 rfl⟩ }
  -- the graph of the bichromatic edges
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun u v h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ h.2 rfl⟩ }
  -- between adjacent pieces there are edges of both kinds
  have hboth : ∀ i j, H.Adj i j → ∀ b : Bool,
      ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v ∧ xor (c u) (c v) = b := by
    have main : ∀ i j, i < j → H.Adj i j → ∀ b : Bool,
        ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v ∧ xor (c u) (c v) = b := by
      intro i j hij h b
      obtain ⟨u₁, h₁, u₂, h₂, v, hv, h₁v, h₂v, h₁₂⟩ := hcross i j hij h.2
      by_cases hb : xor (c u₁) (c v) = b
      · exact ⟨u₁, h₁, v, hv, h₁v, hb⟩
      · refine ⟨u₂, h₂, v, hv, h₂v, ?_⟩
        revert h₁₂ hb
        cases c u₁ <;> cases c u₂ <;> cases c v <;> cases b <;> simp
    intro i j h b
    rcases lt_or_gt_of_ne h.1 with hij | hij
    · exact main i j hij h b
    · obtain ⟨u, hu, v, hv, huv, hb⟩ := main j i hij h.symm b
      exact ⟨v, hv, u, hu, huv.symm, by rwa [Bool.xor_comm]⟩
  have hF : ∀ i, (F.induce (X i)).Connected := fun i ↦
    (hc i).mono fun u v huv ↦ ⟨huv, hprop i u u.2 v v.2 huv⟩
  refine ⟨n, H, ?_, ?_⟩
  · rintro t ⟨B, hB, hBd, hBe⟩
    refine hasOddCompleteMinor_of_connected c (F := F) (B := fun s ↦ ⋃ i ∈ B s, X i)
      (fun u v h ↦ h.1) (fun u v h ↦ h.2) (fun s ↦ ?_) (fun s s' h ↦ ?_) fun s s' h ↦ ?_
    · refine connected_induce_biUnion (hB s) (fun i _ ↦ hF i) fun i _ j _ hij ↦ ?_
      obtain ⟨u, hu, v, hv, huv, hb⟩ := hboth i j hij true
      refine ⟨u, hu, v, hv, huv, fun h ↦ ?_⟩
      simp [h] at hb
    · refine disjoint_iUnion₂_left.2 fun i hi ↦ disjoint_iUnion₂_right.2 fun j hj ↦ hd ?_
      rintro rfl
      exact disjoint_left.1 (hBd h) hi hj
    · obtain ⟨i, hi, j, hj, hij⟩ := hBe s s' h
      obtain ⟨u, hu, v, hv, huv, hb⟩ := hboth i j hij false
      exact ⟨u, mem_biUnion hi hu, v, mem_biUnion hj hv, huv, by simpa using hb⟩
  · rintro f ⟨C⟩
    have hidx : ∀ v, ∃ i, v ∈ X i := fun v ↦ mem_iUnion.1 (hU ▸ mem_univ v)
    choose idx hidx using hidx
    let D : G.Coloring (Bool × Fin f) := .mk (fun v ↦ (c v, C (idx v))) fun {u v} huv h ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      by_cases hij : idx u = idx v
      · exact hprop _ u (hidx u) v (hij ▸ hidx v) huv h₁
      · exact C.valid (show H.Adj (idx u) (idx v) from ⟨hij, u, hidx u, v, hidx v, huv⟩) h₂
    simpa using D.colorable

/-- **Hadwiger's conjecture and odd minors**, Theorem 2 of R. Steiner, *Asymptotic Equivalence of
Hadwiger's Conjecture and its Odd Minor-Variant*, arXiv:2109.02302. If every finite graph without a
`K_t` minor is `f`-colourable, then every finite graph without an odd `K_t` minor is
`2 f`-colourable. -/
theorem colorable_two_mul_of_not_hasOddCompleteMinor {t f : ℕ}
    (hf : ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      ¬IsMinorOf (⊤ : SimpleGraph (Fin t)) H → H.Colorable f)
    [Finite V] (G : SimpleGraph V) (hG : ¬HasOddCompleteMinor t G) : G.Colorable (2 * f) := by
  obtain ⟨n, H, hminor, hcol⟩ := exists_quotient_graph G
  exact hcol f (hf n H fun h ↦ hG (hminor t h))

end TopComb.OddMinors
