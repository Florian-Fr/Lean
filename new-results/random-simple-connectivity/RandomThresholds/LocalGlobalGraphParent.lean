import RandomThresholds.LocalGlobalRootedTree

/-! Select a breadth-first parent in any connected finite simple graph.
For a graph which is already a tree, every edge is then a parent edge:
the chosen parent graph is connected and a subgraph, and minimal connectedness
of trees forces equality. -/

namespace RandomThresholds.LocalGlobal
namespace GraphParent
variable {V : Type*} {G : SimpleGraph V}

theorem exists_parent (hG : G.Connected) (root v : V) (hne : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist w root + 1 = G.dist v root := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons v w root h q =>
    have h₁ := G.dist_le q
    have h₂ := hG.dist_triangle (u:=v) (v:=w) (w:=root)
    rw [G.dist_eq_one_iff_adj.mpr h] at h₂
    rw [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,h,by omega⟩

noncomputable def parent (hG : G.Connected) (root v : V) : V := by
  classical exact if h : v = root then root else (exists_parent hG root v h).choose

@[simp] theorem parent_root (hG : G.Connected) (root : V) : parent hG root root = root := by
  classical simp [parent]

theorem parent_spec (hG : G.Connected) (root v : V) (hne : v ≠ root) :
    G.Adj v (parent hG root v) ∧ G.dist (parent hG root v) root + 1 = G.dist v root := by
  classical
  simpa [parent,hne] using (exists_parent hG root v hne).choose_spec

/-- Graph of all selected parent edges. -/
noncomputable def parentGraph (hG : G.Connected) (root : V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (parent hG root v = w ∨ parent hG root w = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem parentGraph_le (hG : G.Connected) (root : V) : parentGraph hG root ≤ G := by
  intro v w h
  change v ≠ w ∧ (parent hG root v = w ∨ parent hG root w = v) at h
  rcases h with ⟨hne,he | he⟩
  · have hv : v ≠ root := by
      intro hr; subst v; simp at he; exact hne he
    simpa [he] using (parent_spec hG root v hv).1
  · have hw : w ≠ root := by
      intro hr; subst w; simp at he; exact hne he.symm
    exact (he ▸ (parent_spec hG root w hw).1).symm

theorem parentGraph_reachable_root (hG : G.Connected) (root v : V) :
    (parentGraph hG root).Reachable v root := by
  classical
  induction n : G.dist v root using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases he : v = root
    · subst v; exact SimpleGraph.Reachable.refl root
    · have hspec := parent_spec hG root v he
      have hne : v ≠ parent hG root v := hspec.1.ne
      have htail := ih (G.dist (parent hG root v) root) (by omega) (parent hG root v) rfl
      have hAdj : (parentGraph hG root).Adj v (parent hG root v) := ⟨hne,Or.inl rfl⟩
      exact hAdj.reachable.trans htail

theorem parentGraph_connected (hG : G.Connected) (root : V) : (parentGraph hG root).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun v w => (parentGraph_reachable_root hG root v).trans
    (parentGraph_reachable_root hG root w).symm, ⟨root⟩⟩

theorem parentGraph_eq_of_isTree (hG : G.IsTree) (root : V) : parentGraph hG.connected root = G := by
  apply le_antisymm (parentGraph_le hG.connected root)
  exact (SimpleGraph.isTree_iff_minimal_connected.mp hG).2
    (parentGraph_connected hG.connected root) (parentGraph_le hG.connected root)

theorem adj_is_parent_of_tree (hG : G.IsTree) (root : V) {v w : V} (hadj : G.Adj v w) :
    parent hG.connected root v = w ∨ parent hG.connected root w = v := by
  have he := parentGraph_eq_of_isTree hG root
  rw [← he] at hadj
  exact hadj.2

end GraphParent
end RandomThresholds.LocalGlobal
