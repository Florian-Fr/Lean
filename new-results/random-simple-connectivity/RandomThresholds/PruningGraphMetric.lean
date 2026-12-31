import RandomThresholds.PruningGraphFiberCard

/-! The actual graph-of-spaces universal word cover has an actual
spanning tree with uniformly short intervals on each original edge,
and hence the inverse-shortcut hyperbolicity estimate. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

/-- Actual simple 1-skeleton, with adjacency witnessed by a genuine dart. -/
def dartGraph : SimpleGraph V where
  Adj u v := ∃ d : Dart E, X.start d = u ∧ X.finish d = v
  symm := ⟨fun {_u _v} h => by
    obtain ⟨d,hd,hf⟩ := h
    exact ⟨d.rev,by rwa [X.start_rev],by rwa [X.finish_rev]⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨d,hd,hf⟩ := h
    exact X.start_ne_finish d (hd.trans hf.symm)⟩

theorem dart_adj (d : Dart E) : X.dartGraph.Adj (X.start d) (X.finish d) := ⟨d,rfl,rfl⟩

theorem walk_reachable {u v : V} {w : List (Dart E)} (hw : X.Walk u v w) :
    X.dartGraph.Reachable u v := by
  induction hw with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons d h ih => exact (X.dart_adj d).reachable.trans ih

/-- Internal actual walks induce walks in the graph induced on a fiber. -/
theorem internal_walk_reachable {C : Type*} (π : V → C) {u v : V} {w : List (Dart E)}
    (hw : X.Walk u v w) (hi : ∀ d ∈ w, X.Internal π d)
    (c : C) (hu : π u = c) (hv : π v = c) :
    (X.dartGraph.induce {b | π b = c}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction hw with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons d h ih =>
    have he : π (X.finish d) = c := (hi d (by simp)).symm.trans hu
    have hj : (X.dartGraph.induce {b | π b = c}).Adj ⟨X.start d,hu⟩ ⟨X.finish d,he⟩ := X.dart_adj d
    exact hj.reachable.trans (ih (fun d hd => hi d (List.mem_cons_of_mem _ hd)) he hv)

end RandomThresholds.TriComplex
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

theorem graph_fiber_connected_actual (c : VertexCoset (J := J) (blockGroup V E F X a)) :
    ((graphAssemblyCover V E F X a p A src dst P).dartGraph.induce
      {b | graphComponent V E F X a b = c}).Connected := by
  have hi : Nonempty (DevelopedFiber V E F X a c) :=
    ⟨_, (graphComponent_surj V E F X a c).choose_spec⟩
  let : Nonempty (DevelopedFiber V E F X a c) := hi
  refine ⟨?_⟩
  rintro ⟨⟨g,j,b⟩,hb⟩ ⟨⟨k,l,d⟩,hd⟩
  have hbc := hb.trans hd.symm
  have hj : j = l := congrArg Sigma.fst hbc
  subst l
  obtain ⟨w,hw⟩ := block_component_walk V E F X a p j hbc
  have hwalk := includeBlock_walk V E F X a p A src dst P j hw
  apply internal_walk_reachable _ (graphComponent V E F X a) hwalk _ c hb hd
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  apply (graph_dart_internal_iff V E F X a p A src dst P _).mpr
  exact ⟨⟨j,f.1.2⟩,rfl⟩

theorem graph_cover_simple_connected (hA : A.IsTree) :
    (graphAssemblyCover V E F X a p A src dst P).dartGraph.Connected := by
  let : Nonempty I := hA.connected.nonempty
  let : Nonempty (Sigma V) := ⟨⟨Classical.choice inferInstance,a (Classical.choice inferInstance)⟩⟩
  refine ⟨?_⟩
  intro b c
  obtain ⟨w,hw⟩ := graphAssemblyCover_connected V E F X a p A src dst P hA b c
  exact walk_reachable _ hw

theorem graph_cover_cross {b c : GAVertex (J := J) V E F X a}
    (hb : (graphAssemblyCover V E F X a p A src dst P).dartGraph.Adj b c)
    (hn : graphComponent V E F X a b ≠ graphComponent V E F X a c) :
    (incidenceDevelopment (J := J) (blockGroup V E F X a) A src dst).Adj
      (graphComponent V E F X a b) (graphComponent V E F X a c) := by
  obtain ⟨d,rfl,rfl⟩ := hb
  exact graph_external_projects V E F X a p A src dst P d hn

theorem graph_cover_cross_unique (hA : A.IsTree)
    {b c d e : GAVertex (J := J) V E F X a}
    (hb : (graphAssemblyCover V E F X a p A src dst P).dartGraph.Adj b c)
    (hd : (graphAssemblyCover V E F X a p A src dst P).dartGraph.Adj d e)
    (hn : graphComponent V E F X a b ≠ graphComponent V E F X a c)
    (hs : graphComponent V E F X a b = graphComponent V E F X a d)
    (ht : graphComponent V E F X a c = graphComponent V E F X a e) : b = d ∧ c = e := by
  obtain ⟨d₁,rfl,rfl⟩ := hb
  obtain ⟨d₂,rfl,rfl⟩ := hd
  have h := graph_external_unique V E F X a p A src dst P hA d₁ d₂ hn hs ht
  subst d₂
  exact ⟨rfl,rfl⟩

/-- Actual spanning tree interval coverage for the terminal cover;
each local group has finite cardinality and each base space is finite.
The bound is linear in the maximum number of vertices in an actual
lifted coset, not number of all cosets. -/
theorem graph_cover_interval_coverage [∀ i, Finite (V i)]
    [∀ i, Finite (blockGroup V E F X a i)] (hA : A.IsTree) (K : ℕ)
    (hK : ∀ i, Nat.card (blockGroup V E F X a i) * Nat.card (V i) ≤ K+1) :
    ∃ S : SimpleGraph (GAVertex (J := J) V E F X a), ∃ hS : S.IsTree,
      S ≤ (graphAssemblyCover V E F X a p A src dst P).dartGraph ∧
      CoversIntervals hS id id (graphAssemblyCover V E F X a p A src dst P).dartGraph K := by
  let (c : VertexCoset (J := J) (blockGroup V E F X a)) : Finite (Fiber (graphComponent V E F X a) c) :=
    developedFiber_finite V E F X a c
  apply spanning_tree_coverage_from_fibers (graphComponent V E F X a)
    (incidenceDevelopment_isTree _ A src dst hA)
    (graph_cover_simple_connected V E F X a p A src dst P hA)
    (graph_fiber_connected_actual V E F X a p A src dst P)
    (fun {_ _} hb hn => graph_cover_cross V E F X a p A src dst P hb hn)
    (fun {_ _ _ _} hb hd hn hs ht => graph_cover_cross_unique V E F X a p A src dst P hA hb hd hn hs ht) K
  intro c
  change Nat.card (DevelopedFiber V E F X a c) ≤ K+1
  rw [developedFiber_card]
  exact hK c.1

#print axioms graph_fiber_connected_actual
#print axioms graph_cover_interval_coverage

end RandomThresholds.Pruning
