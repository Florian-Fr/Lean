module

public import RainbowTrees.Cacti
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The star graph of a triangular cactus

* `starGraph G`: the edges of every triangle of `G` are replaced by edges from a center, the
  triangle itself, to its three vertices.
* `isTree_starGraph`: if `G` is connected without cycles of length at least four, then `starGraph
  G` is a tree. It is connected, and it has at most as many edges as `G`; for a spanning tree `S`
  of `G` every edge outside `S` is the only such edge of a triangle, so that `G` has at most `|V|
  - 1 + q` edges, where `q` is the number of triangles.

This is the first part of the proof of Lemma 7.3 of arXiv:2609.38628.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {G : SimpleGraph V}

/-- The triangles of a graph. -/
abbrev Triangles (G : SimpleGraph V) : Type _ := {t : Finset V // G.IsNClique 3 t}

/-- **The vertices of the star graph** of `G`: the vertices and the triangles of `G`. -/
inductive StarVertex (G : SimpleGraph V) : Type _
  /-- A vertex of `G`. -/
  | inl (x : V) : StarVertex G
  /-- The center of a triangle of `G`. -/
  | inr (t : Triangles G) : StarVertex G

/-- The vertices of the star graph are the disjoint union of the vertices and the triangles. -/
def starVertexEquiv (G : SimpleGraph V) : V ⊕ Triangles G ≃ StarVertex G where
  toFun := Sum.elim .inl .inr
  invFun
    | .inl x => .inl x
    | .inr t => .inr t
  left_inv a := by rcases a with x | t <;> rfl
  right_inv a := by rcases a with x | t <;> rfl

instance [Fintype V] : Fintype (StarVertex G) := Fintype.ofEquiv _ (starVertexEquiv G)

theorem StarVertex.inl_injective : Function.Injective (StarVertex.inl (G := G)) :=
  fun _ _ h => StarVertex.inl.inj h

/-- Two vertices of a common triangle. -/
def InTriangle (G : SimpleGraph V) (x y : V) : Prop := ∃ t : Triangles G, x ∈ t.1 ∧ y ∈ t.1

/-- **The star graph** (proof of Lemma 7.3 of arXiv:2609.38628): the vertices are the vertices and
the triangles of `G`. Two vertices of `G` are adjacent if they are adjacent in `G` and do not
belong to a common triangle, and a triangle is adjacent to its three vertices. -/
def starGraph (G : SimpleGraph V) : SimpleGraph (StarVertex G) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ ¬ InTriangle G x y
    | .inl x, .inr t => x ∈ t.1
    | .inr t, .inl x => x ∈ t.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | s) (y | t) h
    exacts [⟨h.1.symm, fun ⟨t, h1, h2⟩ => h.2 ⟨t, h2, h1⟩⟩, h, h, h]⟩
  loopless := ⟨by
    rintro (x | s) h
    exacts [h.1.ne rfl, h]⟩

theorem starGraph_inl_inl {x y : V} :
    (starGraph G).Adj (.inl x) (.inl y) ↔ G.Adj x y ∧ ¬ InTriangle G x y := Iff.rfl

theorem starGraph_inl_inr {x : V} {t : Triangles G} :
    (starGraph G).Adj (.inl x) (.inr t) ↔ x ∈ t.1 := Iff.rfl

theorem starGraph_inr_inl {x : V} {t : Triangles G} :
    (starGraph G).Adj (.inr t) (.inl x) ↔ x ∈ t.1 := Iff.rfl

/-- The vertices of a triangle with two given vertices. -/
theorem Triangles.exists_third (t : Triangles G) {x y : V} (hx : x ∈ t.1) (hy : y ∈ t.1)
    (hxy : x ≠ y) : ∃ z ∈ t.1, z ≠ x ∧ z ≠ y ∧ G.Adj x z ∧ G.Adj z y ∧ t.1 = {x, y, z} := by
  have h1 : #((t.1.erase x).erase y) = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, t.2.card_eq]
  obtain ⟨z, hz⟩ := card_eq_one.1 h1
  have hzm : z ∈ (t.1.erase x).erase y := hz ▸ mem_singleton_self z
  obtain ⟨hzy, hzx, hzt⟩ : z ≠ y ∧ z ≠ x ∧ z ∈ t.1 := by simpa using hzm
  refine ⟨z, hzt, hzx, hzy, t.2.isClique hx hzt hzx.symm, t.2.isClique hzt hy hzy, ?_⟩
  rw [← insert_erase hx, ← insert_erase (mem_erase.2 ⟨hxy.symm, hy⟩ : y ∈ t.1.erase x), hz]

/-- Without cycles of length four, different triangles have at most one common vertex. -/
theorem Triangles.eq_of_mem (h : ¬ HasLongCycle G) {s t : Triangles G} {x y : V} (hxy : x ≠ y)
    (hxs : x ∈ s.1) (hys : y ∈ s.1) (hxt : x ∈ t.1) (hyt : y ∈ t.1) : s = t := by
  obtain ⟨z, -, -, -, h1, h2, hs⟩ := s.exists_third hxs hys hxy
  obtain ⟨w, -, -, -, h3, h4, ht⟩ := t.exists_third hxt hyt hxy
  have hzw : z = w := by
    by_contra hne
    exact h (hasLongCycle_of_square h1 h2 h4.symm h3.symm hxy hne)
  exact Subtype.ext (by rw [hs, ht, hzw])

/-- The star graph of a connected graph is connected. -/
theorem connected_starGraph (hG : G.Connected) : (starGraph G).Connected := by
  obtain ⟨r⟩ := hG.nonempty
  have hV : ∀ x, (starGraph G).Reachable (.inl r) (.inl x) := fun x => by
    have h := (reachable_iff_reflTransGen _ _).1 (hG.preconnected r x)
    induction h with
    | refl => exact .rfl
    | @tail x y _ hxy ih =>
      refine ih.trans ?_
      by_cases h : InTriangle G x y
      · obtain ⟨t, hx, hy⟩ := h
        exact (Adj.reachable (starGraph_inl_inr.2 hx)).trans
          (Adj.reachable (starGraph_inr_inl.2 hy))
      · exact Adj.reachable (starGraph_inl_inl.2 ⟨hxy, h⟩)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl r, ?_⟩
  rintro (x | t)
  · exact hV x
  · obtain ⟨x, hx⟩ := card_pos.1 (by rw [t.2.card_eq]; omega : 0 < #t.1)
    exact (hV x).trans (Adj.reachable (starGraph_inl_inr.2 hx))

variable [Fintype V]

/-- The star graph has at most as many edges as the graph: the edge from a triangle to its vertex
`x` corresponds to the edge of the triangle opposite to `x`. -/
theorem card_edges_starGraph_le (h : ¬ HasLongCycle G) :
    #(starGraph G).edgeFinset ≤ #G.edgeFinset := by
  let R : Sym2 (StarVertex G) → Sym2 V → Prop := fun f e => ∃ x y, e = s(x, y) ∧ G.Adj x y ∧
    ((¬ InTriangle G x y ∧ f = s(.inl x, .inl y)) ∨
      ∃ (t : Triangles G) (z : V), x ∈ t.1 ∧ y ∈ t.1 ∧ z ∈ t.1 ∧ z ≠ x ∧ z ≠ y ∧
        f = s(.inr t, .inl z))
  refine card_le_card_of_forall_subsingleton R (fun f hf => ?_) fun e _ => ?_
  · have key : ∀ (t : Triangles G) (z : V), z ∈ t.1 →
        ∃ e ∈ G.edgeFinset, R s(.inr t, .inl z) e := fun t z hz => by
      obtain ⟨x, hx, hxz⟩ := exists_mem_ne (by rw [t.2.card_eq]; omega : 1 < #t.1) z
      obtain ⟨y, hy, h1, h2, h3, -⟩ := t.exists_third hz hx hxz.symm
      have h4 : G.Adj x y := t.2.isClique hx hy h2.symm
      exact ⟨s(x, y), by simpa using h4, x, y, rfl, h4, .inr ⟨t, z, hx, hy, hz, hxz.symm,
        h1.symm, rfl⟩⟩
    induction f using Sym2.ind with
    | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at hf
    rcases a with x | t <;> rcases b with y | t'
    · obtain ⟨h1, h2⟩ := starGraph_inl_inl.1 hf
      exact ⟨s(x, y), by simpa using h1, x, y, rfl, h1, .inl ⟨h2, rfl⟩⟩
    · rw [Sym2.eq_swap]
      exact key t' x (starGraph_inl_inr.1 hf)
    · exact key t y (starGraph_inr_inl.1 hf)
    · exact hf.elim
  · rintro f ⟨-, x, y, rfl, hxy, hf⟩ f' ⟨-, x', y', he, -, hf'⟩
    -- the two orders of the ends of the edge
    have hT : ∀ {x y}, InTriangle G x y → InTriangle G y x := fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩
    have hcase : (¬ InTriangle G x y ∧ f' = s(.inl x, .inl y)) ∨
        ∃ (t : Triangles G) (z : V), x ∈ t.1 ∧ y ∈ t.1 ∧ z ∈ t.1 ∧ z ≠ x ∧ z ≠ y ∧
          f' = s(.inr t, .inl z) := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf'
      · rcases hf' with ⟨h1, h2⟩ | ⟨t, z, h1, h2, h3, h4, h5, h6⟩
        · exact .inl ⟨fun h => h1 (hT h), h2.trans Sym2.eq_swap⟩
        · exact .inr ⟨t, z, h2, h1, h3, h5, h4, h6⟩
    rcases hf with ⟨h1, rfl⟩ | ⟨t, z, h1, h2, h3, h4, h5, rfl⟩ <;>
      rcases hcase with ⟨h1', rfl⟩ | ⟨t', z', h1', h2', h3', h4', h5', rfl⟩
    · rfl
    · exact absurd ⟨t', h1', h2'⟩ h1
    · exact absurd ⟨t, h1, h2⟩ h1'
    · obtain rfl := Triangles.eq_of_mem h hxy.ne h1 h2 h1' h2'
      obtain ⟨w, -, -, -, -, -, ht⟩ := t.exists_third h1 h2 hxy.ne
      have hz : z = w := by rw [ht] at h3; simpa [h4, h5] using h3
      have hz' : z' = w := by rw [ht] at h3'; simpa [h4', h5'] using h3'
      rw [hz, hz']

/-- A connected graph with `q` triangles and without cycles of length at least four has at most
`|V| - 1 + q` edges. -/
theorem card_edges_le (hG : G.Connected) (h : ¬ HasLongCycle G) :
    #G.edgeFinset + 1 ≤ Fintype.card V + Fintype.card (Triangles G) := by
  obtain ⟨S, hSG, hS⟩ := hG.exists_isTree_le
  have h1 := hS.card_edgeFinset
  have h2 : #(G.edgeFinset \ S.edgeFinset) ≤ #(univ : Finset (Triangles G)) := by
    let R : Sym2 V → Triangles G → Prop := fun e t => ∃ x y z, e = s(x, y) ∧ t.1 = {x, y, z} ∧
      ¬ S.Adj x y ∧ S.Adj x z ∧ S.Adj z y
    refine card_le_card_of_forall_subsingleton R (fun e he => ?_) fun t _ => ?_
    · induction e using Sym2.ind with
      | _ x y =>
      rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet] at he
      obtain ⟨z, h3, h4⟩ := exists_middle h hS hSG he.1 he.2
      exact ⟨⟨{x, y, z}, is3Clique_triple_iff.2 ⟨he.1, hSG h3, hSG h4.symm⟩⟩, mem_univ _,
        x, y, z, rfl, rfl, he.2, h3, h4⟩
    · rintro e ⟨-, x, y, z, rfl, ht, h3, h4, h5⟩ e' ⟨-, x', y', z', rfl, ht', h3', h4', h5'⟩
      have hset : ∀ v, v ∈ ({x, y, z} : Finset V) ↔ v ∈ ({x', y', z'} : Finset V) := fun v => by
        rw [← ht, ht']
      have hx' : x' = x ∨ x' = y ∨ x' = z := by simpa using (hset x').2 (by simp)
      have hy' : y' = x ∨ y' = y ∨ y' = z := by simpa using (hset y').2 (by simp)
      have hne : x' ≠ y' := fun h' => by
        have := card_le_card (show t.1 ⊆ {x', z'} by rw [ht', h']; simp)
        rw [t.2.card_eq] at this
        exact absurd (this.trans card_le_two) (by omega)
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      all_goals first
        | rfl
        | exact Sym2.eq_swap
        | exact absurd rfl hne
        | exact absurd h4 h3'
        | exact absurd h5 h3'
        | exact absurd h4.symm h3'
        | exact absurd h5.symm h3'
  have h3 := card_sdiff_add_card_eq_card (edgeFinset_subset_edgeFinset.2 hSG)
  rw [card_univ] at h2
  omega

/-- **The star graph of a triangular cactus is a tree** (proof of Lemma 7.3 of arXiv:2609.38628). -/
theorem isTree_starGraph (hG : G.Connected) (h : ¬ HasLongCycle G) : (starGraph G).IsTree := by
  have hconn := connected_starGraph hG
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← Fintype.card_congr (starVertexEquiv G), Fintype.card_sum]
  have h1 := card_edges_starGraph_le h
  have h2 := card_edges_le hG h
  omega

end RainbowTrees
