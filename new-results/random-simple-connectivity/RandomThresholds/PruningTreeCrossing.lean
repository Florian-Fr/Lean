import RandomThresholds.PruningTreeContraction

/-! Contracting connected clusters of a genuine tree does not identify
distinct crossing edges. This strengthens the simple quotient tree
theorem to a no-parallel-lifts statement. -/
namespace RandomThresholds.Pruning

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} (π : V → W)

/-- An internal same-cluster path avoids any crossing edge. -/
theorem internal_path_avoids_cross {u v x y : V} (hne : π u ≠ π v)
    (h : ∃ p : G.Walk x y, ∀ z ∈ p.support, π z = π x) :
    (G.deleteEdges {s(u,v)}).Reachable x y := by
  obtain ⟨p,hp⟩ := h
  refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p,?_⟩
  intro he
  have hu := hp u (p.fst_mem_support_of_mem_edges he)
  have hv := hp v (p.snd_mem_support_of_mem_edges he)
  exact hne (hu.trans hv.symm)

/-- Two actual oriented edges over the same oriented pair of distinct
quotient labels coincide. Otherwise the second edge and the two fiber
paths would bypass the first tree bridge. -/
theorem tree_quotient_crossing_unique (hG : G.IsTree)
    (hfiber : ∀ x y : V, π x = π y →
      ∃ p : G.Walk x y, ∀ z ∈ p.support, π z = π x)
    {u v a b : V} (huv : G.Adj u v) (hab : G.Adj a b)
    (hne : π u ≠ π v) (hua : π u = π a) (hvb : π v = π b) :
    u = a ∧ v = b := by
  by_contra hc
  have he : s(a,b) ≠ s(u,v) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hc ⟨rfl,rfl⟩
    · exact hne hua
  have h1 := internal_path_avoids_cross π hne (hfiber u a hua)
  have h2 := internal_path_avoids_cross π hne (hfiber b v hvb.symm)
  have h3 : (G.deleteEdges {s(u,v)}).Adj a b :=
    deleteEdges_adj.mpr ⟨hab,fun h => he (Set.mem_singleton_iff.mp h)⟩
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic huv
  exact (isBridge_iff.mp hb) (h1.trans (h3.reachable.trans h2))

#print axioms internal_path_avoids_cross
#print axioms tree_quotient_crossing_unique

end RandomThresholds.Pruning
