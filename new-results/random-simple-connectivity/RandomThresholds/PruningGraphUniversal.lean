import RandomThresholds.PruningGraphInternal
import RandomThresholds.PruningTreeOfSpaces

/-! The actual assembled free-product voltage cover is connected and
simply connected, using its genuine incidence tree and unique connectors.
No group-of-spaces presentation theorem is assumed. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

theorem graph_dart_internal_iff (d : Dart (GAEdge (J := J) V E F X a A)) :
    (graphAssemblyCover V E F X a p A src dst P).Internal
      (graphComponent V E F X a) d ↔ IsInternalDart V E F X a A d := by
  rcases d with ⟨⟨g,k⟩,b⟩
  have h := graphComponent_connector_iff V E F X a p A src dst P g k
  unfold Internal IsInternalDart
  cases b
  · change (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) false) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) true)) ↔ _
    rcases k with e | k
    · exact ⟨fun _ => ⟨e,rfl⟩,fun _ => by
        by_contra hn
        obtain ⟨k,hk⟩ := h.mp hn
        cases hk⟩
    · exact ⟨fun he => False.elim ((h.mpr ⟨k,rfl⟩) he),
        fun ⟨e,he⟩ => by cases he⟩
  · change (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) true) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).endpoint (g,k) false)) ↔ _
    rcases k with e | k
    · exact ⟨fun _ => ⟨e,rfl⟩,fun _ => by
        by_contra hn
        obtain ⟨k,hk⟩ := h.mp (fun he => hn he.symm)
        cases hk⟩
    · exact ⟨fun he => False.elim ((h.mpr ⟨k,rfl⟩) he.symm),
        fun ⟨e,he⟩ => by cases he⟩

theorem graph_external_represent (d : Dart (GAEdge (J := J) V E F X a A))
    (hd : ¬ (graphAssemblyCover V E F X a p A src dst P).Internal (graphComponent V E F X a) d) :
    ∃ k b, d = connectorDart V E F X a A k b := by
  have hn := mt (graph_dart_internal_iff V E F X a p A src dst P d).mpr hd
  rcases d with ⟨⟨g,k⟩,b⟩
  rcases k with e|k
  · exact False.elim (hn ⟨e,rfl⟩)
  · exact ⟨(g,k),b,rfl⟩

theorem graph_external_projects (d : Dart (GAEdge (J := J) V E F X a A))
    (hd : ¬ (graphAssemblyCover V E F X a p A src dst P).Internal (graphComponent V E F X a) d) :
    (incidenceDevelopment (J := J) (blockGroup V E F X a) A src dst).Adj
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start d))
      (graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish d)) := by
  obtain ⟨⟨g,k⟩,b,rfl⟩ := graph_external_represent V E F X a p A src dst P d hd
  rcases k with k|j
  · cases b
    · exact graphComponent_tree_edge V E F X a p A src dst P g k
    · exact (graphComponent_tree_edge V E F X a p A src dst P g k).symm
  · cases b
    · exact graphComponent_chord_edge V E F X a p A src dst P g j
    · exact (graphComponent_chord_edge V E F X a p A src dst P g j).symm

theorem graph_external_unique (hA : A.IsTree) (d e : Dart (GAEdge (J := J) V E F X a A))
    (hd : ¬ (graphAssemblyCover V E F X a p A src dst P).Internal (graphComponent V E F X a) d)
    (hs : graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start d) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start e))
    (ht : graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish d) =
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish e)) : d = e := by
  have he : ¬ (graphAssemblyCover V E F X a p A src dst P).Internal (graphComponent V E F X a) e := by
    intro hi
    apply hd
    unfold Internal at hi ⊢
    exact hs.trans (hi.trans ht.symm)
  obtain ⟨k,b,rfl⟩ := graph_external_represent V E F X a p A src dst P d hd
  obtain ⟨l,c,rfl⟩ := graph_external_represent V E F X a p A src dst P e he
  obtain ⟨rfl,rfl⟩ := graph_connector_unique V E F X a p A src dst P hA k l b c hs ht
  rfl

/-- Every actual closed lifted path in the full graph-of-spaces
assembly contracts, including arbitrary visits to infinitely many
available coset unlike finite subspace arguments. -/
theorem graphAssemblyCover_null (hA : A.IsTree)
    {b : GAVertex (J := J) V E F X a}
    {w : List (Dart (GAEdge (J := J) V E F X a A))}
    (hw : (graphAssemblyCover V E F X a p A src dst P).Walk b b w) :
    (graphAssemblyCover V E F X a p A src dst P).PathRel b b w [] := by
  apply treeOfSpaces_null _ (graphComponent V E F X a)
    (incidenceDevelopment _ A src dst) (incidenceDevelopment_isTree _ A src dst hA)
    (graph_external_projects V E F X a p A src dst P)
    (graph_external_unique V E F X a p A src dst P hA) _ hw
  intro b w hw hi
  exact graph_internal_null V E F X a p A src dst P hw
    (fun d hd => (graph_dart_internal_iff V E F X a p A src dst P d).mp (hi d hd))

/-- Genuine walks between any two actual lifted vertices, by walking
the incidence tree and connecting to each specified port in its coset. -/
theorem graphAssemblyCover_connected (hA : A.IsTree)
    (b c : GAVertex (J := J) V E F X a) :
    ∃ w, (graphAssemblyCover V E F X a p A src dst P).Walk b c w := by
  obtain ⟨q⟩ := (incidenceDevelopment_isTree _ A src dst hA).connected
    (graphComponent V E F X a b) (graphComponent V E F X a c)
  have aux {s t : VertexCoset (J := J) (blockGroup V E F X a)}
      (q : (incidenceDevelopment _ A src dst).Walk s t) :
      ∀ b c : GAVertex (J := J) V E F X a,
      graphComponent V E F X a b = s → graphComponent V E F X a c = t →
      ∃ w, (graphAssemblyCover V E F X a p A src dst P).Walk b c w := by
    induction q with
    | nil =>
      intro b c hb hc
      exact graph_fiber_connected V E F X a p A src dst P (hb.trans hc.symm)
    | cons h q ih =>
      intro b c hb hc
      obtain ⟨k,d,hs,ht⟩ := graph_incidence_edge_lifts V E F X a p A src dst P hA h
      obtain ⟨u,hu⟩ := graph_fiber_connected V E F X a p A src dst P (hb.trans hs.symm)
      obtain ⟨v,hv⟩ := ih _ c ht hc
      exact ⟨_,hu.append ((Walk.single (connectorDart V E F X a A k d)).append hv)⟩
  exact aux q b c rfl rfl

#print axioms graphAssemblyCover_null
#print axioms graphAssemblyCover_connected

end RandomThresholds.Pruning
