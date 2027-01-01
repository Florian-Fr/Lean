module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TopComb.BoundedIndependence.Chordal

/-!
# Graphs whose blocks are chordal graphs or cycles

A cut vertex of a connected graph is a vertex whose removal disconnects it, and the blocks of a
graph are its maximal connected subgraphs without a cut vertex. The class `𝓑` of
arXiv:2611.41670 consists of the graphs, each of whose blocks is a chordal graph or a cycle.

* `TopComb.TverbergGraphs.HasNoCutVertex`, `TopComb.TverbergGraphs.IsBlock`,
  `TopComb.TverbergGraphs.IsBlockChordalOrCycle`: the definitions.
* `TopComb.TverbergGraphs.OnLongInducedCycle`: a vertex lies on an induced cycle of length at least
  four.
* `TopComb.TverbergGraphs.isBlockChordalOrCycle_iff`: a finite graph is in the class if and only if
  every set of vertices that induces a connected subgraph without a cut vertex induces a chordal
  graph or a cycle.
* `TopComb.TverbergGraphs.IsBlockChordalOrCycle.of_embedding`: induced subgraphs of graphs in the
  class are in the class.
* `TopComb.TverbergGraphs.isBlockChordalOrCycle_of_components`,
  `TopComb.TverbergGraphs.isBlockChordalOrCycle_of_union` and the theorems for chordal graphs,
  complete graphs, cycles and forests: members of the class.

A graph is chordal if it has no induced cycle with at least four vertices
(`TopComb.MonomialIdeals.IsChordal`); equivalently, every cycle of length at least four has a chord
(`TopComb.TverbergGraphs.isChordal_iff_exists_chord`).

## References

* arXiv:2611.41670, Section 1 and Section 3.
* R. Diestel, *Graph Theory*, 5th edition, Springer, 2017, Sections 3.1 and 5.5.
-/

@[expose] public section

open TopComb.MonomialIdeals Relation

namespace TopComb.TverbergGraphs

variable {V V' : Type*}

/-! ### Definitions -/

/-- **Graphs without a cut vertex**: connected graphs that stay connected, or become empty, after
the removal of any vertex. -/
def HasNoCutVertex (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v, (G.induce {v}ᶜ).Preconnected

/-- **Blocks** of a graph `F`: the maximal connected subgraphs without a cut vertex. -/
def IsBlock (F : SimpleGraph V) (B : F.Subgraph) : Prop :=
  Maximal (fun B' : F.Subgraph => HasNoCutVertex B'.coe) B

/-- A graph is a **cycle** if it is isomorphic to the cycle with `n` vertices for some `n ≥ 3`. -/
def IsCycle (G : SimpleGraph V) : Prop :=
  ∃ n, 3 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ≃g G)

/-- **The class `𝓑`** of arXiv:2611.41670: the graphs, each of whose blocks is a chordal graph or a
cycle. -/
def IsBlockChordalOrCycle (F : SimpleGraph V) : Prop :=
  ∀ B : F.Subgraph, IsBlock F B → IsChordal B.coe ∨ IsCycle B.coe

/-- The vertex `w` lies on an induced cycle of length at least four. -/
def OnLongInducedCycle (F : SimpleGraph V) (w : V) : Prop :=
  ∃ n, 4 ≤ n ∧ ∃ e : SimpleGraph.cycleGraph n ↪g F, w ∈ Set.range e

theorem OnLongInducedCycle.map {F' : SimpleGraph V'} {F : SimpleGraph V} {w : V'}
    (h : OnLongInducedCycle F' w) (i : F' ↪g F) : OnLongInducedCycle F (i w) := by
  obtain ⟨n, hn, e, j, rfl⟩ := h
  exact ⟨n, hn, e.trans i, j, rfl⟩

/-- **Chordal graphs in terms of chords.** A graph is chordal if and only if every cycle of length
at least four has a chord, that is, an edge that joins two vertices of the cycle which are not
consecutive on it. -/
theorem isChordal_iff_exists_chord {G : SimpleGraph V} : IsChordal G ↔
    ∀ n, 4 ≤ n → ∀ f : SimpleGraph.cycleGraph n →g G, Function.Injective f →
      ∃ i j, i ≠ j ∧ ¬ (SimpleGraph.cycleGraph n).Adj i j ∧ G.Adj (f i) (f j) := by
  refine ⟨fun h n hn f hf => ?_, fun h n hn => ⟨fun e => ?_⟩⟩
  · by_contra! hc
    refine (h n hn).false ⟨⟨f, hf⟩, fun {i j} => ⟨fun hij => ?_, fun hij => f.map_adj hij⟩⟩
    by_contra hij'
    exact hc i j (fun h => G.loopless.irrefl _ (h ▸ hij)) hij' hij
  · obtain ⟨i, j, -, hij, hij'⟩ := h n hn e.toHom e.injective
    exact hij (e.map_adj_iff.1 hij')

/-- Induced subgraphs of chordal graphs are chordal. -/
theorem isChordal_of_embedding {G' : SimpleGraph V'} {G : SimpleGraph V} (h : IsChordal G)
    (i : G' ↪g G) : IsChordal G' := fun n hn => ⟨fun e => (h n hn).false (e.trans i)⟩

/-! ### Cycles -/

section Cycles

/-- The neighbours of a vertex of a cycle are the next and the previous vertex. -/
theorem cycleGraph_adj_iff {n : ℕ} {u v : Fin (n + 3)} :
    (SimpleGraph.cycleGraph (n + 3)).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  rw [SimpleGraph.cycleGraph_adj (n := n + 1), or_comm, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    eq_sub_iff_add_eq, add_comm 1 u, add_comm 1 v, eq_comm (a := u)]

theorem add_one_ne_sub_one {n : ℕ} (u : Fin (n + 3)) : u + 1 ≠ u - 1 := fun h => by
  have h2 := sub_eq_zero.2 h
  rw [show u + 1 - (u - 1) = 1 + 1 by abel, Fin.ext_iff, Fin.val_add] at h2
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at h2

/-- An induced cycle in a cycle is the whole cycle. -/
theorem surjective_of_cycleGraph_embedding {n m : ℕ} (hn : 3 ≤ n)
    (e : SimpleGraph.cycleGraph n ↪g SimpleGraph.cycleGraph m) : Function.Surjective e := by
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 3 := ⟨m - 3, by omega⟩
  have hstep : ∀ x ∈ Set.range e, x + 1 ∈ Set.range e := by
    rintro _ ⟨i, rfl⟩
    have h1 := cycleGraph_adj_iff.1 (e.map_adj_iff.2 (cycleGraph_adj_iff.2 (.inl rfl)) :
      (SimpleGraph.cycleGraph (b + 3)).Adj (e i) (e (i + 1)))
    have h2 := cycleGraph_adj_iff.1 (e.map_adj_iff.2 (cycleGraph_adj_iff.2 (.inr rfl)) :
      (SimpleGraph.cycleGraph (b + 3)).Adj (e i) (e (i - 1)))
    rcases h1 with h1 | h1
    · exact ⟨_, h1⟩
    rcases h2 with h2 | h2
    · exact ⟨_, h2⟩
    exact absurd (e.injective (h1.trans h2.symm)) (add_one_ne_sub_one i)
  have h : ∀ y : Fin (b + 3), e 0 + y ∈ Set.range e := fun y => by
    induction y using Fin.induction with
    | zero => exact ⟨0, by simp⟩
    | succ y ih =>
      rw [← Fin.coeSucc_eq_succ, ← add_assoc]
      exact hstep _ ih
  intro x
  simpa using h (x - e 0)

/-- An induced cycle of length at least three in a graph that is a cycle is the whole graph. -/
theorem IsCycle.surjective_of_embedding {G : SimpleGraph V} (h : IsCycle G) {n : ℕ} (hn : 3 ≤ n)
    (e : SimpleGraph.cycleGraph n ↪g G) : Function.Surjective e := by
  obtain ⟨m, -, ⟨f⟩⟩ := h
  intro x
  obtain ⟨i, hi⟩ := surjective_of_cycleGraph_embedding hn (e.trans f.symm.toEmbedding) (f.symm x)
  exact ⟨i, f.symm.injective hi⟩

end Cycles

/-! ### Connected sets of vertices -/

section Connected

variable {F : SimpleGraph V}

/-- The adjacency of two vertices of a set `U`. -/
def AdjIn (F : SimpleGraph V) (U : Set V) (x y : V) : Prop := F.Adj x y ∧ x ∈ U ∧ y ∈ U

theorem AdjIn.symm {U : Set V} {x y : V} (h : AdjIn F U x y) : AdjIn F U y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem reflTransGen_adjIn_symm {U : Set V} {x y : V} (h : ReflTransGen (AdjIn F U) x y) :
    ReflTransGen (AdjIn F U) y x := by
  have : Std.Symm (AdjIn F U) := ⟨fun _ _ h => h.symm⟩
  exact Std.Symm.symm x y h

/-- Two vertices of `U` are joined in the subgraph induced on `U` if and only if they are joined by
a walk in `U`. -/
theorem reachable_induce_iff {U : Set V} {x y : U} :
    (F.induce U).Reachable x y ↔ ReflTransGen (AdjIn F U) x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · exact fun h => h.lift Subtype.val fun a b h => (⟨h, a.2, b.2⟩ : AdjIn F U a b)
  · intro h
    have key : ∀ z, ReflTransGen (AdjIn F U) x z →
        ∃ hz : z ∈ U, ReflTransGen (F.induce U).Adj x ⟨z, hz⟩ := fun z hz => by
      induction hz with
      | refl => exact ⟨x.2, .refl⟩
      | tail _ hbc ih => exact ⟨hbc.2.2, ih.2.tail hbc.1⟩
    exact (key y h).2

theorem preconnected_induce_iff {U : Set V} : (F.induce U).Preconnected ↔
    ∀ x ∈ U, ∀ y ∈ U, ReflTransGen (AdjIn F U) x y :=
  ⟨fun h x hx y hy => reachable_induce_iff.1 (h ⟨x, hx⟩ ⟨y, hy⟩),
    fun h x y => reachable_induce_iff.2 (h x x.2 y y.2)⟩

/-- Connected sets of vertices without a cut vertex, in terms of walks in the set. -/
theorem hasNoCutVertex_induce_iff {U : Set V} : HasNoCutVertex (F.induce U) ↔ U.Nonempty ∧
    (∀ x ∈ U, ∀ y ∈ U, ReflTransGen (AdjIn F U) x y) ∧
      ∀ v ∈ U, ∀ x ∈ U \ {v}, ∀ y ∈ U \ {v}, ReflTransGen (AdjIn F (U \ {v})) x y := by
  have h1 : ∀ v : U, ((F.induce U).induce {v}ᶜ).Preconnected ↔ ∀ x ∈ U \ {v.1}, ∀ y ∈ U \ {v.1},
      ReflTransGen (AdjIn F (U \ {v.1})) x y := fun v => by
    rw [preconnected_induce_iff]
    constructor
    · intro h x hx y hy
      refine (h ⟨x, hx.1⟩ (fun h => hx.2 (congrArg Subtype.val h)) ⟨y, hy.1⟩
        fun h => hy.2 (congrArg Subtype.val h)).lift Subtype.val fun a b hab => ?_
      exact ⟨hab.1, ⟨a.2, fun h => hab.2.1 (Subtype.ext h)⟩, b.2, fun h => hab.2.2 (Subtype.ext h)⟩
    · intro h x hx y hy
      have key : ∀ z, ReflTransGen (AdjIn F (U \ {v.1})) x z →
          ∃ hz : z ∈ U, ReflTransGen (AdjIn (F.induce U) {v}ᶜ) x ⟨z, hz⟩ := fun z hz => by
        induction hz with
        | refl => exact ⟨x.2, .refl⟩
        | tail _ hbc ih =>
          exact ⟨hbc.2.2.1, ih.2.tail ⟨hbc.1, fun h => hbc.2.1.2 (congrArg Subtype.val h),
            fun h => hbc.2.2.2 (congrArg Subtype.val h)⟩⟩
      exact (key y (h x ⟨x.2, fun h => hx (Subtype.ext h)⟩ y
        ⟨y.2, fun h => hy (Subtype.ext h)⟩)).2
  rw [HasNoCutVertex, SimpleGraph.connected_iff, preconnected_induce_iff, Set.nonempty_coe_sort]
  simp only [h1, Subtype.forall]
  tauto

end Connected

/-! ### Blocks and sets of vertices -/

section Blocks

variable {F : SimpleGraph V}

theorem HasNoCutVertex.mono {G G' : SimpleGraph V} (h : HasNoCutVertex G) (hle : G ≤ G') :
    HasNoCutVertex G' :=
  ⟨h.1.mono hle, fun v => (h.2 v).mono fun _ _ hab => hle hab⟩

/-- Blocks are induced subgraphs. -/
theorem IsBlock.eq_induce {B : F.Subgraph} (h : IsBlock F B) :
    B = (⊤ : F.Subgraph).induce B.verts := by
  have hle : B ≤ (⊤ : F.Subgraph).induce B.verts := SimpleGraph.Subgraph.le_induce_top_verts
  refine h.eq_of_le ?_ hle
  exact HasNoCutVertex.mono (V := B.verts) (G' := ((⊤ : F.Subgraph).induce B.verts).coe) h.1
    fun a b hab => hle.2 hab

/-- The subgraph induced on the vertices of a block has no cut vertex. -/
theorem IsBlock.hasNoCutVertex_induce {B : F.Subgraph} (h : IsBlock F B) :
    HasNoCutVertex (F.induce B.verts) := by
  have h1 := h.1
  rwa [h.eq_induce, ← SimpleGraph.induce_eq_coe_induce_top] at h1

/-- If every set of vertices that induces a connected subgraph without a cut vertex induces a
chordal graph or a cycle, then the graph is in the class `𝓑`. -/
theorem isBlockChordalOrCycle_of_forall (h : ∀ S : Set V, HasNoCutVertex (F.induce S) →
    IsChordal (F.induce S) ∨ IsCycle (F.induce S)) : IsBlockChordalOrCycle F := by
  intro B hB
  rw [hB.eq_induce, ← SimpleGraph.induce_eq_coe_induce_top]
  exact h _ hB.hasNoCutVertex_induce

/-- **The class `𝓑` in terms of sets of vertices.** A finite graph has only blocks that are chordal
graphs or cycles if and only if every set of vertices that induces a connected subgraph without a
cut vertex induces a chordal graph or a cycle. -/
theorem isBlockChordalOrCycle_iff [Finite V] : IsBlockChordalOrCycle F ↔
    ∀ S : Set V, HasNoCutVertex (F.induce S) → IsChordal (F.induce S) ∨ IsCycle (F.induce S) := by
  refine ⟨fun h S hS => ?_, isBlockChordalOrCycle_of_forall⟩
  obtain ⟨B, hle, hB⟩ := (Set.toFinite {B' : F.Subgraph | HasNoCutVertex B'.coe}).exists_le_maximal
    (show HasNoCutVertex ((⊤ : F.Subgraph).induce S).coe by
      rwa [← SimpleGraph.induce_eq_coe_induce_top])
  have hSB : S ⊆ B.verts := hle.1
  have hBc := h B hB
  rw [IsBlock.eq_induce hB, ← SimpleGraph.induce_eq_coe_induce_top] at hBc
  rcases hBc with hc | hc
  · exact .inl (isChordal_of_embedding hc (SimpleGraph.induceHomOfLE F hSB))
  · refine or_iff_not_imp_left.2 fun hch => ?_
    simp only [IsChordal, not_forall, not_isEmpty_iff] at hch
    obtain ⟨n, hn, ⟨e⟩⟩ := hch
    have h1 := hc.surjective_of_embedding (by omega) (e.trans (SimpleGraph.induceHomOfLE F hSB))
    obtain rfl : S = B.verts := hSB.antisymm fun x hx => by
      obtain ⟨i, hi⟩ := h1 ⟨x, hx⟩
      have h2 : (e i).1 = x := congrArg Subtype.val hi
      exact h2 ▸ (e i).2
    exact hc

end Blocks

/-! ### Members of the class -/

section Members

variable {F : SimpleGraph V}

/-- A graph without a cut vertex that is an induced subgraph of a finite graph in the class `𝓑` is a
chordal graph or a cycle. -/
theorem IsBlockChordalOrCycle.isChordal_or_isCycle [Finite V] {G : SimpleGraph V'}
    (h : IsBlockChordalOrCycle F) (i : G ↪g F) (hG : HasNoCutVertex G) :
    IsChordal G ∨ IsCycle G := by
  let f : G ≃g F.induce (Set.range i) :=
    { toEquiv := Equiv.ofInjective i i.injective
      map_rel_iff' := fun {a b} => i.map_adj_iff }
  have h1 : HasNoCutVertex (F.induce (Set.range i)) := by
    refine ⟨f.connected_iff.1 hG.1, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := f.surjective v
    let g : G.induce {u}ᶜ →g (F.induce (Set.range i)).induce {f u}ᶜ :=
      { toFun := fun x => ⟨f x.1, fun h => x.2 (f.injective h)⟩
        map_rel' := fun {a b} hab => f.map_adj_iff.2 hab }
    refine (hG.2 u).map g fun y => ?_
    obtain ⟨x, hx⟩ := f.surjective y.1
    exact ⟨⟨x, fun h => y.2 (hx ▸ congrArg f h)⟩, Subtype.ext hx⟩
  rcases isBlockChordalOrCycle_iff.1 h _ h1 with hc | ⟨n, hn, ⟨e⟩⟩
  · exact .inl (isChordal_of_embedding hc f.toEmbedding)
  · exact .inr ⟨n, hn, ⟨e.trans f.symm⟩⟩

/-- **Induced subgraphs of graphs in the class `𝓑` are in the class.** -/
theorem IsBlockChordalOrCycle.of_embedding [Finite V] {F' : SimpleGraph V'}
    (h : IsBlockChordalOrCycle F) (i : F' ↪g F) : IsBlockChordalOrCycle F' :=
  isBlockChordalOrCycle_of_forall fun S hS =>
    h.isChordal_or_isCycle ((SimpleGraph.Embedding.induce S).trans i) hS

/-- **Disjoint unions**: a finite graph is in the class `𝓑` if its connected components are. -/
theorem isBlockChordalOrCycle_of_components [Finite V]
    (h : ∀ C : F.ConnectedComponent, IsBlockChordalOrCycle (F.induce C.supp)) :
    IsBlockChordalOrCycle F := by
  refine isBlockChordalOrCycle_of_forall fun S hS => ?_
  obtain ⟨⟨x, hx⟩⟩ := hS.1.nonempty
  have hSC : S ⊆ (F.connectedComponentMk x).supp := fun y hy =>
    SimpleGraph.ConnectedComponent.sound
      ((hS.1.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map (SimpleGraph.Embedding.induce S).toHom)
  exact (h (F.connectedComponentMk x)).isChordal_or_isCycle (SimpleGraph.induceHomOfLE F hSC) hS

/-- **Identification of a vertex**: let a finite graph be the union of its induced subgraphs on two
sets `A` and `B` that have exactly one vertex `s` in common. If both subgraphs are in the class `𝓑`,
then the graph is in the class. -/
theorem isBlockChordalOrCycle_of_union [Finite V] {A B : Set V} {s : V}
    (hA : IsBlockChordalOrCycle (F.induce A)) (hB : IsBlockChordalOrCycle (F.induce B))
    (hAB : A ∩ B = {s}) (hV : A ∪ B = Set.univ)
    (hadj : ∀ x y, F.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) : IsBlockChordalOrCycle F := by
  refine isBlockChordalOrCycle_of_forall fun S hS => ?_
  by_cases hSA : S ⊆ A
  · exact hA.isChordal_or_isCycle (SimpleGraph.induceHomOfLE F hSA) hS
  by_cases hSB : S ⊆ B
  · exact hB.isChordal_or_isCycle (SimpleGraph.induceHomOfLE F hSB) hS
  exfalso
  obtain ⟨x, hxS, hxA⟩ := Set.not_subset.1 hSA
  obtain ⟨y, hyS, hyB⟩ := Set.not_subset.1 hSB
  have hs : s ∈ A ∩ B := hAB ▸ Set.mem_singleton s
  have hxs : x ≠ s := fun h => hxA (h ▸ hs.1)
  have hys : y ≠ s := fun h => hyB (h ▸ hs.2)
  have hxB : x ∈ B := (hV ▸ Set.mem_univ x : x ∈ A ∪ B).resolve_left hxA
  obtain ⟨-, h1, h2⟩ := hasNoCutVertex_induce_iff.1 hS
  have hxy : ReflTransGen (AdjIn F (S \ {s})) x y := by
    by_cases hsS : s ∈ S
    · exact h2 s hsS x ⟨hxS, hxs⟩ y ⟨hyS, hys⟩
    · rw [Set.sdiff_singleton_eq_self hsS]
      exact h1 x hxS y hyS
  have key : ∀ z, ReflTransGen (AdjIn F (S \ {s})) x z → z ∈ B := fun z hz => by
    induction hz with
    | refl => exact hxB
    | tail _ hbc ih =>
      refine (hadj _ _ hbc.1).elim (fun h => absurd ?_ hbc.2.1.2) And.right
      exact hAB ▸ (⟨h.1, ih⟩ : _ ∈ A ∩ B)
  exact hyB (key y hxy)

/-- Chordal graphs are in the class `𝓑`. -/
theorem isBlockChordalOrCycle_of_isChordal (h : IsChordal F) : IsBlockChordalOrCycle F :=
  isBlockChordalOrCycle_of_forall fun S _ =>
    .inl (isChordal_of_embedding h (SimpleGraph.Embedding.induce S))

/-- Cycles are in the class `𝓑`. -/
theorem isBlockChordalOrCycle_of_isCycle (h : IsCycle F) : IsBlockChordalOrCycle F := by
  refine isBlockChordalOrCycle_of_forall fun S _ => or_iff_not_imp_left.2 fun hch => ?_
  simp only [IsChordal, not_forall, not_isEmpty_iff] at hch
  obtain ⟨n, hn, ⟨e⟩⟩ := hch
  have h1 := h.surjective_of_embedding (by omega) (e.trans (SimpleGraph.Embedding.induce S))
  have h2 : Function.Surjective e := fun x => by
    obtain ⟨i, hi⟩ := h1 x.1
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨n, by omega, ⟨RelIso.ofSurjective e h2⟩⟩

theorem isChordal_of_isAcyclic (h : F.IsAcyclic) : IsChordal F := fun n hn =>
  ⟨fun e => SimpleGraph.isAcyclic_iff_free_cycleGraph.1 h n (by omega)
    ⟨e.toHom.toCopy e.injective⟩⟩

/-- Forests are in the class `𝓑`. -/
theorem isBlockChordalOrCycle_of_isAcyclic (h : F.IsAcyclic) : IsBlockChordalOrCycle F :=
  isBlockChordalOrCycle_of_isChordal (isChordal_of_isAcyclic h)

/-- Chordal graphs have no induced cycles of length at least four. -/
theorem not_onLongInducedCycle_of_isChordal (h : IsChordal F) (w : V) :
    ¬ OnLongInducedCycle F w := fun ⟨n, hn, e, _⟩ => (h n hn).false e

/-- Forests have no induced cycles. -/
theorem not_onLongInducedCycle_of_isAcyclic (h : F.IsAcyclic) (w : V) :
    ¬ OnLongInducedCycle F w := not_onLongInducedCycle_of_isChordal (isChordal_of_isAcyclic h) w

/-- Complete graphs are chordal. -/
theorem isChordal_top : IsChordal (⊤ : SimpleGraph V) := fun n hn => ⟨fun e => by
  have h : SimpleGraph.cycleGraph n = ⊤ := by
    ext a b
    rw [← e.map_adj_iff, SimpleGraph.top_adj, SimpleGraph.top_adj, e.injective.ne_iff]
  have := SimpleGraph.cycleGraph_eq_top_iff.1 h
  omega⟩

/-- Complete graphs are in the class `𝓑`. -/
theorem isBlockChordalOrCycle_top : IsBlockChordalOrCycle (⊤ : SimpleGraph V) :=
  isBlockChordalOrCycle_of_isChordal isChordal_top

end Members

end TopComb.TverbergGraphs
